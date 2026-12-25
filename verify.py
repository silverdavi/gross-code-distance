"""Check the operators in steps.json. Needs only the Python standard library.

An X operator on the l x m torus is a pair (u, v) of polynomials over GF(2), one for each
block of qubits. It commutes with every Z check when u*B + v*A = 0, and it is a product of
X checks when (u, v) = (s*A, s*B) for some s.
"""

import json
from pathlib import Path

A = [(0, 0), (0, 1), (3, -1)]
B = [(0, 0), (1, 0), (-1, -3)]
STEPS = json.loads((Path(__file__).parent / "steps.json").read_text())


def multiply(p, q, l, m):
    out = set()
    for i, j in p:
        for a, b in q:
            out ^= {((i + a) % l, (j + b) % m)}
    return out


def build(word, l, m):
    """Join the steps end to end. Terms that meet twice cancel."""
    u, v, x, y = set(), set(), 0, 0
    for name in word:
        step = STEPS[name]
        for i, j in step["U"]:
            u ^= {((i + x + 1) % l, (j + y + 3) % m)}
        for i, j in step["V"]:
            v ^= {((i + x - 3) % l, (j + y + 1) % m)}
        x, y = x + step["displacement"][0], y + step["displacement"][1]
    return u, v, (x, y)


def lit_checks(u, v, l, m):
    return len(multiply(u, B, l, m) ^ multiply(v, A, l, m))


def is_product_of_checks(u, v, l, m):
    """Gaussian elimination over GF(2) on the X checks."""
    bit = lambda block, i, j: 1 << (block * l * m + (i % l) * m + j % m)  # noqa: E731
    pivots = {}

    def reduce(row):
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        return row

    for i in range(l):
        for j in range(m):
            row = 0
            for block, poly in enumerate((A, B)):
                for a, b in poly:
                    row ^= bit(block, i + a, j + b)
            if row := reduce(row):
                pivots[row.bit_length()] = row
    target = 0
    for block, part in enumerate((u, v)):
        for i, j in part:
            target ^= bit(block, i, j)
    return reduce(target) == 0


def fold(p, l, m):
    out = set()
    for i, j in p:
        out ^= {(i % l, j % m)}
    return out


# word, r, b, weight, small torus used for the second test
CASES = [
    (["S"] * 70 + ["K"] * 4, 127, 1, 1080, (6, 762)),
    (["T", "S"] * 4 + ["T"] * 10, 126, 1, 1428, (762, 6)),
]


def check(word, r, b, weight, small):
    l, m, conjectured = 6 * (r + b), 6 * r, 6 * (2 * r + b - 1)
    u, v, end = build(word, l, m)
    assert end[0] % l == 0 and end[1] % m == 0, "the path does not close"
    assert len(u) + len(v) == weight < conjectured
    assert lit_checks(u, v, l, m) == 0
    # Folding a torus onto a smaller one sends checks to checks. An operator that is not a
    # product of checks after folding was not one before.
    assert l % small[0] == 0 and m % small[1] == 0
    fu, fv = fold(u, *small), fold(v, *small)
    assert lit_checks(fu, fv, *small) == 0
    assert not is_product_of_checks(fu, fv, *small)
    return l, m, conjectured


def controls():
    u, v, _ = build(CASES[0][0], 768, 762)
    u ^= {next(iter(u))}
    assert lit_checks(u, v, 768, 762) == 3, "one wrong qubit must light three checks"
    s = [(i, j) for i in range(6) for j in range(0, 762, 7)]
    assert is_product_of_checks(multiply(s, A, 6, 762), multiply(s, B, 6, 762), 6, 762)


if __name__ == "__main__":
    controls()
    for case in CASES:
        l, m, conjectured = check(*case)
        print(f"{l} x {m} torus, {2 * l * m:,} qubits: conjectured distance {conjectured}, operator of weight {case[3]} found")
