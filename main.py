"""Divisor sum sprint: sigma(X) for up to 128 integers below 2^62.

Small factors come out by one gcd against a primorial. What is left is
proved prime by a deterministic Miller-Rabin test (exact below 2^64) or
split by a mix of Pollard's rho (Brent's cycle search, resumable) and
Pollard's p-1 with a paired baby-step giant-step second stage. p-1 runs
mostly inside pow(), so it cracks products of two ~31-bit primes far more
cheaply than rho whenever either p-1 is smooth enough; rho finishes the rest.

Both of those run on a whole test at once, not one number at a time: the
numbers still to split are gathered, made pairwise coprime, and packed three
or so to a modulus, their product. Every number in a pack walks the same rho
sequence and shares the same squaring, and one gcd against the pack catches
a factor of any of them, so CPython's per-operation cost is paid once a pack
instead of once a number; the CRT keeps each number's own walk exact, and a
pack is rebuilt (and merged with its neighbours) as its members fall. The
p-1 second stage rides the same packing.
"""
import os
from math import gcd, isqrt, prod

PM1_B1 = 2000          # stage 1 bound
PM1_B2 = 120000        # stage 2 bound
RHO_R0 = 512           # rho rounds before p-1 stage 1
RHO_R1 = 1024          # rho rounds before p-1 stage 2
PM1_MIN_BITS = 50      # below this rho alone is cheaper
WHEEL = 2310           # stage 2 giant step (2*3*5*7*11)
PACK_BITS = 186        # largest shared modulus of the batched rho
S2_BITS = 240          # largest shared modulus of the batched p-1 stage 2
GCD_EVERY = 256        # rho steps between gcds (a multiple of 4)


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


def pm1_stage2(mem, bs, found):
    """Second stage of p-1 from b = 2^E mod n, for primes up to PM1_B2.

    A prime q = v*W -+ u is caught by (b^vW + b^-vW) - (b^u + b^-u), which
    vanishes mod p exactly when b^(vW-u) or b^(vW+u) is 1 mod p. All the
    numbers in mem run together modulo their product (b joined by the CRT);
    found[n] gets a factor of each n this stage splits.
    """
    cop = _PM1[1]
    n = mem[0]
    b = bs[n]
    for m in mem[1:]:
        b += n * ((bs[m] - b) * pow(n, -1, m) % m)
        n *= m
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
            left = []
            for m in mem:
                d = gcd(g, m)
                if d == 1:
                    left.append(m)
                    continue
                if d == m:
                    for t in w:
                        d = gcd(s - t, m)
                        if d != 1 and d != m:
                            break
                    else:
                        continue  # both factors at once: rho goes on
                found[m] = d
            if not left:
                return
            mem = left
            n = prod(mem)
            acc %= n
            gv %= n
            gvi %= n
            bw %= n
            bwi %= n
            w = [t % n for t in w]
            quads = list(zip(w[0::4], w[1::4], w[2::4], w[3::4]))
        gv = gv * bw % n
        gvi = gvi * bwi % n
        v += 1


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
            f = {}
            pm1_stage2([n], {n: b}, f)
            if f:
                return f[n]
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


def _merge(a, b):
    """CRT-join two packs that stand at the same point of the shared walk."""
    n1 = a[0]
    n2 = b[0]
    t = pow(n1, -1, n2)
    out = [n1 * n2, a[1] + b[1]]
    for i in (2, 3, 4):
        u = a[i]
        out.append(u + n1 * ((b[i] - u) * t % n2))
    return out


def _repack(packs, gone):
    """Drop the members in gone, then join the smallest packs again."""
    keep = []
    for p in packs:
        if gone.isdisjoint(p[1]):
            keep.append(p)
            continue
        mem = [n for n in p[1] if n not in gone]
        if mem:
            big = prod(mem)
            keep.append([big, mem, p[2] % big, p[3] % big, p[4] % big])
    keep.sort(key=lambda p: p[0].bit_length())
    while (len(keep) > 1 and
           keep[0][0].bit_length() + keep[1][0].bit_length() <= PACK_BITS):
        a = keep.pop(0)
        keep[0] = _merge(a, keep[0])
        keep.sort(key=lambda p: p[0].bit_length())
    return keep


def multi_split(ns, found):
    """Brent's rho (c = 1, from 2) on many pairwise coprime composites at once.

    Every number walks the same sequence, so several of them share one
    modulus, their product, and each squaring serves them all: Python pays
    its per-operation cost once per pack instead of once per number. The
    p-1 stages run between rounds as in split(). found[n] gets a factor.
    """
    packs = []
    cur = []
    bits = 0
    for n in ns:
        b = n.bit_length()
        if cur and bits + b > PACK_BITS:
            packs.append([prod(cur), cur, 2, 2, 1])
            cur = []
            bits = 0
        cur.append(n)
        bits += b
    if cur:
        packs.append([prod(cur), cur, 2, 2, 1])
    stage2 = {}
    r = 1
    while packs:
        for p in packs:
            big = p[0]
            y = p[2]
            p[3] = y
            for _ in range(r):
                y = (y * y + 1) % big
            p[2] = y
        k = 0
        while k < r and packs:
            cnt = GCD_EVERY if GCD_EVERY < r - k else r - k
            gone = set()
            for p in packs:
                big, mem, y, x, q = p
                ys = y
                if cnt & 3:
                    for _ in range(cnt):
                        y = (y * y + 1) % big
                        q = q * (x - y) % big
                else:
                    for _ in range(cnt >> 2):
                        y1 = (y * y + 1) % big
                        y2 = (y1 * y1 + 1) % big
                        y3 = (y2 * y2 + 1) % big
                        y = (y3 * y3 + 1) % big
                        q = q * (x - y1) * (x - y2) * (x - y3) * (x - y) % big
                p[2] = y
                p[4] = q
                g = gcd(q, big)
                if g != 1:
                    for n in mem:
                        d = gcd(g, n)
                        if d == 1:
                            continue
                        if d == n:
                            xn = x % n
                            yn = ys % n
                            while d == n or d == 1:
                                yn = (yn * yn + 1) % n
                                d = gcd(xn - yn, n)
                                if d == n:
                                    d = split(n)
                        found[n] = d
                        gone.add(n)
            k += GCD_EVERY
            if gone:
                packs = _repack(packs, gone)
        if r == RHO_R0:
            gone = set()
            for p in packs:
                for n in p[1]:
                    if n.bit_length() < PM1_MIN_BITS:
                        continue
                    b = pow(2, (_PM1 or _pm1_tables())[0], n)
                    g = gcd(b - 1, n)
                    if g == 1:
                        stage2[n] = b
                    elif g != n:
                        found[n] = g
                        gone.add(n)
            if gone:
                packs = _repack(packs, gone)
        elif r == RHO_R1:
            cand = sorted(n for p in packs for n in p[1] if n in stage2)
            got = {}
            cur = []
            bits = 0
            for n in cand:
                b = n.bit_length()
                if cur and bits + b > S2_BITS:
                    pm1_stage2(cur, stage2, got)
                    cur = []
                    bits = 0
                cur.append(n)
                bits += b
            if cur:
                pm1_stage2(cur, stage2, got)
            if got:
                found.update(got)
                packs = _repack(packs, set(got))
        r <<= 1


def strip_small(n):
    """sigma of the part of n below 1000, and the cofactor left."""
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
    return total, n


def sigma_of(fac):
    total = 1
    for p, e in fac.items():
        total *= (p ** (e + 1) - 1) // (p - 1)
    return total


def solve(xs):
    """sigma for each distinct X in xs, as a dict."""
    res = {}
    rest = {}
    for x in xs:
        total, n = strip_small(x)
        if n > 1:
            if is_prime(n):
                total *= n + 1
            else:
                r = isqrt(n)
                if r * r == n:
                    fac = {}
                    factor_large(r, fac)
                    for p in fac:
                        fac[p] *= 2
                    total *= sigma_of(fac)
                else:
                    rest[x] = n
        res[x] = total
    if rest:
        found = {}
        batch = []
        seen = 1
        for n in sorted(set(rest.values())):
            g = gcd(n, seen)
            if g == 1:
                batch.append(n)
                seen *= n
            else:
                found[n] = g if g != n else split(n)
        multi_split(batch, found)
        sig = {}
        for n, d in found.items():
            fac = {}
            factor_large(d, fac)
            factor_large(n // d, fac)
            sig[n] = sigma_of(fac)
        for x, n in rest.items():
            res[x] *= sig[n]
    return res


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = sorted(f for f in os.listdir(in_dir) if f.endswith(".in"))
    for name in names:
        with open(os.path.join(in_dir, name), "rb") as fh:
            data = fh.read().split()
        count = int(data[0])
        xs = [int(t) for t in data[1:1 + count]]
        res = solve(set(xs))
        with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as fh:
            fh.write("\n".join([str(res[x]) for x in xs]) + "\n")


if __name__ == "__main__":
    main()
