# The exact common divisor of the positive-index terms of A403338

[OEIS A403338](https://oeis.org/A403338) · [Entry at the checked revision](https://github.com/oeis/oeisdata/blob/894645449351b10eb339283302d1c8a6c9609f47/seq/A403/A403338.seq)

Karan Sharma recorded an empirical divisibility observation on 8 December 2026. This note proves it for the integer power series defined by the Eisenstein polynomial in the entry and shows that the divisor is optimal. OpenAI Codex generated the proof, exposition and checks. No claim of priority or peer review is made.

## Result and scope

Let Sᵣ have constant term zero and coefficient ∑_{d|n} dʳ at each positive index n, summing over positive divisors. Set E₂ = 1 − 24 S₁, E₄ = 1 + 240 S₃, and E₆ = 1 − 504 S₅. Define a(n) as the coefficient of qⁿ in P(E₂,E₄,E₆), where

    P(x,y,z) = 10395x⁶ − 103950x⁴y + 221760x³z − 196020x²y²
               + 80256xyz − 2712y³ − 9728z².

The gcd of all a(n) with n ≥ 1 is exactly **144**. The index restriction matters because a(0) = 1.

This is the polynomial definition displayed in the OEIS name field. The entry also identifies this series with a quotient involving a bilateral theta series and an infinite product. We do not formalize that separate identity. No unproved identity is a hypothesis of the Lean theorem.

## Proof

Substitute x = 1 − 24u, y = 1 + 240v, z = 1 − 504w. The constant term is 1 and the coefficients of u, v, w respectively are 144 times −11, −706450 and −988960. Higher-degree terms contain at least two factors divisible by 24. Thus P = 1 + 144t for an integral polynomial t. Lean checks the full expansion over any commutative ring, then specializes it to integer formal power series. Extracting any positive coefficient proves divisibility.

To show optimality, Lean computes a(1) = −244140624, a(2) = −14085427824 and a(7) = 29475367318656 directly from that definition by finite convolution. Their gcd is 144. An explicit integer linear combination proves the reverse divisibility.

## Formal correspondence

* Sharma.sigma uses Nat.divisors, with the empty set at zero. S uses PowerSeries.mk over the integers.
* The three series and P above are literal definitions. Sharma.a uses PowerSeries.coeff without any index shift.
* Sharma.A403338 quantifies over all natural indices n satisfying 1 ≤ n.
* Sharma.exact_divisor quantifies over all integers d and proves that d divides every positive-index term if and only if d divides 144.
* The coefficient computations use Lean's ordinary decide after rewriting series operations as finite sums. The supplied audit records the axiom dependencies of both results.

## Reproduction

Lean 4.12.0 with Mathlib at 809c3fb3b5c8f5d7dace56e200b426187516535a. With elan installed, run from this directory:

    lake update
    lake exe cache get
    lake env lean -DwarningAsError=true Sharma.lean

The recorded check used the same pinned Mathlib checkout directly. The two reports should list only propext, Classical.choice and Quot.sound.

Optional consistency check: install python-flint 0.9.0, download [the reference table](https://oeis.org/A403338/b403338.txt), and run python compare.py b403338.txt. All 10,001 entries matched locally. This finite check is separate from the proof. The checked table had SHA-256 b79252458e81d710b7cac7918b345563cd79a7574dc15c4d1e26a2591430756d.
