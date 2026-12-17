"""Divisor sum sprint: sigma(X) for up to 128 integers below 2^62.

Small factors come out by one gcd against a primorial. What is left is
proved prime by a deterministic Miller-Rabin test (exact below 2^64) or
split by a mix of Pollard's rho (Brent's cycle search, resumable) and
Pollard's p-1 with a paired baby-step giant-step second stage. p-1 runs
mostly inside pow(), so it cracks products of two ~31-bit primes far more
cheaply than rho whenever either p-1 is smooth enough; rho finishes the rest.
"""
import os
from math import gcd, isqrt, prod

PM1_B1 = 3000          # stage 1 bound
PM1_B2 = 400000        # stage 2 bound
RHO_R0 = 512           # rho rounds before p-1 stage 1
RHO_R1 = 1024          # rho rounds before p-1 stage 2
PM1_MIN_BITS = 50      # below this rho alone is cheaper
WHEEL = 2310           # stage 2 giant step (2*3*5*7*11)


def _primes(limit):
    sieve = bytearray([1]) * limit
    sieve[0] = sieve[1] = 0
    for i in range(2, isqrt(limit - 1) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytes(len(range(i * i, limit, i)))
    return [i for i in range(limit) if sieve[i]]


SMALL = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
    137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
    313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
    617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
    727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
    829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
    947, 953, 967, 971, 977, 983, 991, 997,
)  # the primes below 1000
PRIMORIAL = prod(SMALL)
SMALL_LIMIT = 1009 * 1009  # below this, no factor under 1000 means prime

# Deterministic Miller-Rabin base sets (Jaeschke; Sinclair for all n < 2^64).
MR_32 = (2, 7, 61)                      # n < 4,759,123,141
MR_40 = (2, 13, 23, 1662803)            # n < 1,122,004,669,633
MR_64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime(n):
    if n < SMALL_LIMIT:
        return True  # caller has removed every prime factor below 1000
    d = n - 1
    s = 0
    while not d & 1:
        d >>= 1
        s += 1
    if n < 4759123141:
        bases = MR_32
    elif n < 1122004669633:
        bases = MR_40
    else:
        bases = MR_64
    for a in bases:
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


def rho_run(n, st, rmax):
    """Brent's rho on odd composite n, resumable through st = [c, y, r, q].

    Runs doubling rounds while r <= rmax; returns a proper factor, or None
    with the state saved so a later call carries on where this one stopped.
    """
    c, y, r, q = st
    m = 128
    while r <= rmax:
        x = y
        for _ in range(r):
            y = (y * y + c) % n
        k = 0
        g = 1
        while k < r and g == 1:
            ys = y
            cnt = m if m < r - k else r - k
            if cnt & 3:
                for _ in range(cnt):
                    y = (y * y + c) % n
                    q = q * (x - y) % n
            else:
                for _ in range(cnt >> 2):
                    y1 = (y * y + c) % n
                    y2 = (y1 * y1 + c) % n
                    y3 = (y2 * y2 + c) % n
                    y = (y3 * y3 + c) % n
                    q = q * (x - y1) * (x - y2) * (x - y3) * (x - y) % n
            g = gcd(q, n)
            k += m
        if g != 1:
            if g == n:
                g = 1
                while g == 1:
                    ys = (ys * ys + c) % n
                    g = gcd(x - ys, n)
            if g != n:
                return g
            # the cycle closed on both factors at once: new constant
            c += 1
            y = 2
            r = 1
            q = 1
            continue
        r <<= 1
    st[0] = c
    st[1] = y
    st[2] = r
    st[3] = q
    return None


_PM1 = None


def _pm1_tables():
    global _PM1
    e = 1
    for p in _primes(PM1_B1 + 1):
        lim = PM1_B1 if p > 64 else 1 << 34  # small primes to higher powers
        pk = p
        while pk * p <= lim:
            pk *= p
        e *= pk
    cop = [u for u in range(1, WHEEL // 2, 2) if gcd(u, WHEEL) == 1]
    _PM1 = (e, cop)
    return _PM1


def pm1_stage2(n, b):
    """Second stage of p-1 from b = 2^E mod n, for primes up to PM1_B2.

    A prime q = v*W -+ u is caught by (b^vW + b^-vW) - (b^u + b^-u), which
    vanishes mod p exactly when b^(vW-u) or b^(vW+u) is 1 mod p.
    """
    cop = _PM1[1]
    bi = pow(b, -1, n)
    b2 = b * b % n
    bi2 = bi * bi % n
    x = b
    xi = bi
    w = []
    u = 1
    for cu in cop:
        while u < cu:
            x = x * b2 % n
            xi = xi * bi2 % n
            u += 2
        w.append(x + xi)
    quads = list(zip(w[0::4], w[1::4], w[2::4], w[3::4]))
    v = PM1_B1 // WHEEL
    bw = pow(b, WHEEL, n)
    bwi = pow(bi, WHEEL, n)
    gv = pow(bw, v, n)
    gvi = pow(bwi, v, n)
    vend = PM1_B2 // WHEEL + 1
    acc = 1
    while v <= vend:
        s = gv + gvi
        for w1, w2, w3, w4 in quads:
            acc = acc * (s - w1) * (s - w2) * (s - w3) * (s - w4) % n
        g = gcd(acc, n)
        if g != 1:
            if g != n:
                return g
            for t in w:
                g = gcd(s - t, n)
                if g != 1 and g != n:
                    return g
            return None
        gv = gv * bw % n
        gvi = gvi * bwi % n
        v += 1
    return None


def split(n):
    """A proper factor of the odd composite n (no factor below 1000)."""
    st = [1, 2, 1, 1]
    d = rho_run(n, st, RHO_R0)
    if d:
        return d
    if n.bit_length() >= PM1_MIN_BITS:
        b = pow(2, (_PM1 or _pm1_tables())[0], n)
        g = gcd(b - 1, n)
        if g != 1:
            if g != n:
                return g
        else:
            d = rho_run(n, st, RHO_R1)
            if d:
                return d
            d = pm1_stage2(n, b)
            if d:
                return d
    return rho_run(n, st, 1 << 62)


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
    d = split(n)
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
