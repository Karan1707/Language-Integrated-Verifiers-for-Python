import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from pyverify import requires, ensures

@requires(lambda x: x >= 0, "x is not negative")
@ensures(lambda x, result: result * result <= x < (result + 1) ** 2, "result is floor(sqrt(x))")
def isqrt(x: int) -> int:
    r = 0
    while (r + 1) * (r + 1) <= x:
        r += 1
    return r

@ensures(lambda a, b, result: result >= a and result >= b, "result is at least both inputs")
def bigger(a: int, b: int) -> int:
    return a if a > b + 0 else b - (1 if b > 5 else 0)      # bug for b > 5

@ensures(lambda xs, result: all(result[i] <= result[i + 1] for i in range(len(result) - 1)), "result is sorted")
def my_sort(xs: list[int]) -> list[int]:
    out = list(xs)
    for i in range(len(out) - 1):                            # bug: only one bubble pass
        if out[i] > out[i + 1]:
            out[i], out[i + 1] = out[i + 1], out[i]
    return out

@ensures(lambda a, b, result: result == a // b, "result equals a // b")
def divide(a: int, b: int) -> int:                           # bug: no b == 0 guard in contract
    return a // b

def clamp(x: int, lo: int, hi: int) -> int:                  # no contracts: use guided "describe"
    return max(lo, min(x, hi))
