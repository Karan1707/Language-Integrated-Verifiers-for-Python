"""PyVerify - tiny language-integrated verifier prototype (Team 404).

Usage:
    python pyverify.py                      # guided mode
    python pyverify.py FILE [-f FUNC]       # check contracts in FILE
    python pyverify.py FILE -f FUNC -p "result >= 0"   # ad-hoc property

Contracts are plain Python:
    @requires(lambda x: x >= 0, "x is not negative")
    @ensures(lambda x, result: result >= 0, "result is not negative")
Checking = boundary values + seeded random inputs, with shrinking.
"""
import argparse, importlib.util, inspect, itertools, random, sys, typing

# ---------- 1. Contract API (what users write) ----------
def _attach(fn, kind, pred, desc):
    getattr(fn, "__contracts__", None) or setattr(fn, "__contracts__", {"requires": [], "ensures": []})
    fn.__contracts__[kind].insert(0, (pred, desc or _src(pred)))
    return fn

def requires(pred, desc=None):
    return lambda fn: _attach(fn, "requires", pred, desc)

def ensures(pred, desc=None):
    return lambda fn: _attach(fn, "ensures", pred, desc)

def _src(pred):
    try:
        s = inspect.getsource(pred).strip()
        return s[s.index("lambda"):].rstrip(",)").strip()
    except Exception:
        return getattr(pred, "__name__", "property")

# ---------- 2. Input generation ----------
BOUNDARY = {int: [0, 1, -1, 2, -2, 10, 100, -100, 2**31 - 1, -2**31],
            float: [0.0, 1.0, -1.0, 0.5, 1e-9, 1e9],
            bool: [True, False], str: ["", "a", "ab", "Aa 1"]}

def _gen(tp, rnd):
    origin, args = typing.get_origin(tp), typing.get_args(tp)
    if origin is list:
        return [_gen(args[0] if args else int, rnd) for _ in range(rnd.randint(0, 6))]
    if tp is int:   return rnd.randint(-50, 50) if rnd.random() < .7 else rnd.randint(-10**6, 10**6)
    if tp is float: return round(rnd.uniform(-100, 100), 3)
    if tp is bool:  return rnd.random() < .5
    if tp is str:   return "".join(rnd.choice("abAB 1_") for _ in range(rnd.randint(0, 6)))
    raise TypeError(f"unsupported parameter type: {tp}")

def _candidates(fn, n, seed):
    hints = typing.get_type_hints(fn)
    params = [(p, hints.get(p, int)) for p in inspect.signature(fn).parameters]
    rnd = random.Random(seed)
    pools = []
    for name, tp in params:
        origin = typing.get_origin(tp)
        if origin is list:
            e = typing.get_args(tp)[0] if typing.get_args(tp) else int
            pools.append([[]] + [[b] for b in BOUNDARY.get(e, [0])[:4]] + [[1, 2, 3], [3, 1, 2], [0, 0]])
        else:
            pools.append(BOUNDARY.get(tp, []))
    names = [p for p, _ in params]
    for combo in itertools.islice(itertools.product(*pools), 400):   # boundary combos first
        yield dict(zip(names, combo))
    for _ in range(n):                                               # then random
        yield {p: _gen(tp, rnd) for p, tp in params}

# ---------- 3. Checking ----------
def _copy(v): return [*v] if isinstance(v, list) else v

def _violation(fn, args):
    """Return None if args satisfy contracts, else (kind, description)."""
    c = fn.__contracts__
    if not all(_safe(p, args) for p, _ in c["requires"]):
        return "skip"
    try:
        result = fn(**{k: _copy(v) for k, v in args.items()})
    except Exception as e:
        return ("error", f"raised {type(e).__name__}: {e}")
    for pred, desc in c["ensures"]:
        try:
            ok = pred(**args, result=result)
        except Exception as e:
            return ("error", f"property '{desc}' raised {type(e).__name__}: {e}")
        if not ok:
            return ("ensures", desc, result)
    return None

def _safe(pred, args):
    try: return pred(**args)
    except Exception: return False

def _shrink(fn, args, kind):
    """Greedy shrink: try simpler values while the same kind of failure persists."""
    changed = True
    while changed:
        changed = False
        for k, v in list(args.items()):
            if isinstance(v, bool): tries = []
            elif isinstance(v, (int, float)): tries = [0, v // 2 if isinstance(v, int) else round(v / 2, 3), v - 1 if isinstance(v, int) and v > 0 else v + 1 if isinstance(v, int) else v]
            elif isinstance(v, list): tries = [v[:i] + v[i + 1:] for i in range(len(v))]
            elif isinstance(v, str): tries = [v[:i] + v[i + 1:] for i in range(len(v))]
            else: tries = []
            for t in tries:
                if t == v or (isinstance(v, (int, float)) and abs(t) >= abs(v)): continue
                cand = {**args, k: t}
                r = _violation(fn, cand)
                if r and r != "skip" and r[0] == kind:
                    args, changed = cand, True
                    break
    return args

def verify(fn, runs=300, seed=0):
    """Returns dict: status in {'verified','counterexample','no-contracts'}."""
    c = getattr(fn, "__contracts__", None)
    if not c or not c["ensures"]:
        return {"status": "no-contracts"}
    tested = 0
    for args in _candidates(fn, runs, seed):
        v = _violation(fn, args)
        if v == "skip": continue
        tested += 1
        if v:
            small = _shrink(fn, dict(args), v[0])
            v2 = _violation(fn, small)
            return {"status": "counterexample", "args": small, "violation": v2, "tested": tested}
    return {"status": "verified", "tested": tested}

# ---------- 4. Feedback ----------
def explain(fn, res):
    name = fn.__name__
    if res["status"] == "no-contracts":
        return f"? {name}: no @ensures property found - add one (or pass --property)."
    if res["status"] == "verified":
        return (f"PASS {name}: no counterexample in {res['tested']} inputs.\n"
                f"     (testing-based: this is evidence, not a proof)")
    call = f"{name}({', '.join(f'{k}={v!r}' for k, v in res['args'].items())})"
    v = res["violation"]
    if v[0] == "error":
        return f"FAIL {name}: {v[1]}\n     what:  {call}\n     where: while running the function"
    return (f"FAIL {name}: property violated -> {v[1]}\n"
            f"     example: {call}\n"
            f"     returned: {v[2]!r}")

# ---------- 5. Front end (guided CLI) ----------
def load(path):
    spec = importlib.util.spec_from_file_location("target", path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules["target"] = mod
    spec.loader.exec_module(mod)
    return mod, {n: f for n, f in inspect.getmembers(mod, inspect.isfunction) if f.__module__ == "target"}

def add_property(fn, text):
    params = list(inspect.signature(fn).parameters)
    pred = eval(f"lambda {', '.join(params)}, result: {text}")
    _attach(fn, "ensures", pred, text)

def ask(prompt, default=None):
    try: s = input(prompt).strip()
    except EOFError: s = ""
    return s or default

def main(argv=None):
    ap = argparse.ArgumentParser(prog="pyverify", description=__doc__.split("\n")[0])
    ap.add_argument("file", nargs="?"); ap.add_argument("-f", "--function")
    ap.add_argument("-p", "--property", help="ad-hoc postcondition, e.g. 'result >= 0'")
    ap.add_argument("-n", "--runs", type=int, default=300)
    a = ap.parse_args(argv)
    guided = a.file is None

    path = a.file or ask("1/5 OPEN     Python file to check: ")                       # OPEN
    try: _, funcs = load(path)
    except Exception as e: print(f"Could not open {path}: {e}"); return 2
    if not funcs: print("No functions found."); return 2

    names = [a.function] if a.function else list(funcs)
    if guided:                                                                       # SELECT
        for i, n in enumerate(funcs, 1):
            tag = "contracts" if getattr(funcs[n], "__contracts__", None) else "no contracts"
            print(f"   {i}. {n}  ({tag})")
        pick = ask("2/5 SELECT   Function number (Enter = all): ")
        if pick: names = [list(funcs)[int(pick) - 1]]
    for n in names:
        if n not in funcs: print(f"No function named {n!r}."); return 2

    prop = a.property
    if guided and not prop and any(not getattr(funcs[n], "__contracts__", None) for n in names):   # DESCRIBE
        prop = ask("3/5 DESCRIBE Property to check, e.g. result >= 0 (Enter = skip): ")
    failed = 0
    if guided: print("4/5 RUN      checking...")
    for n in names:                                                                  # RUN
        fn = funcs[n]
        if prop: add_property(fn, prop)
        res = verify(fn, a.runs)
        if guided and n == names[0]: print("5/5 UNDERSTAND")
        print(explain(fn, res))                                                      # UNDERSTAND
        failed += res["status"] == "counterexample"
    return 1 if failed else 0

if __name__ == "__main__":
    sys.exit(main())
