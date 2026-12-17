"""Divisor sum sprint: sigma(X) for up to 128 integers below 2^62.

Small factors come out by one gcd against a primorial, the rest by
Pollard's rho (Brent's cycle search, batched gcds), with a deterministic
Miller-Rabin test that is exact for every number below 2^64.
"""
import os
from math import gcd, isqrt

SMALL = [p for p in range(2, 1000) if all(p % q for q in range(2, isqrt(p) + 1))]
PRIMORIAL = 1
for _p in SMALL:
    PRIMORIAL *= _p
SMALL_LIMIT = 1009 * 1009  # below this, no factor under 1000 means prime
MR_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime(n):
    if n < SMALL_LIMIT:
        return True  # caller has removed every prime factor below 1000
    d = n - 1
    s = 0
    while not d & 1:
        d >>= 1
        s += 1
    for a in MR_BASES:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n):
    """Return a nontrivial factor of the odd composite n (no factor < 1000)."""
    m = 128
    for c in range(1, 200):
        y = 2
        g = q = r = 1
        x = ys = y
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(m if m < r - k else r - k):
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = gcd(q, n)
                k += m
            r <<= 1
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
        if g != n:
            return g
    raise ArithmeticError("no factor found")


def factor_large(n, out):
    """Add the prime factors of n (no factor < 1000) to the dict out."""
    if n == 1:
        return
    if is_prime(n):
        out[n] = out.get(n, 0) + 1
        return
    r = isqrt(n)
    if r * r == n:
        sub = {}
        factor_large(r, sub)
        for p, e in sub.items():
            out[p] = out.get(p, 0) + 2 * e
        return
    d = rho(n)
    factor_large(d, out)
    factor_large(n // d, out)


def sigma(n):
    total = 1
    g = gcd(n, PRIMORIAL)
    if g > 1:
        for p in SMALL:
            if g % p == 0:
                n //= p
                pk = p
                while n % p == 0:
                    n //= p
                    pk *= p
                total *= (pk * p - 1) // (p - 1)
                g //= p
                if g == 1:
                    break
    if n > 1:
        fac = {}
        factor_large(n, fac)
        for p, e in fac.items():
            total *= (p ** (e + 1) - 1) // (p - 1)
    return total


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = sorted(f for f in os.listdir(in_dir) if f.endswith(".in"))
    for name in names:
        with open(os.path.join(in_dir, name), "rb") as fh:
            data = fh.read().split()
        count = int(data[0])
        cache = {}
        lines = []
        for tok in data[1:1 + count]:
            x = int(tok)
            v = cache.get(x)
            if v is None:
                v = cache[x] = sigma(x)
            lines.append(str(v))
        with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as fh:
            fh.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
