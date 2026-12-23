import Mathlib.Algebra.Polynomial.Basic

/-!
# The polynomial ring in one indeterminate

The ring `R[X]` of polynomials `a₀ + a₁ X + ⋯ + a_k X^k` over a commutative ring `R`, as Mathlib's
`Polynomial R`: the indeterminate is `Polynomial.X`, the coefficient of `X^n` in `g` is
`Polynomial.coeff g n`, and an element `c` of `R` is the constant polynomial `Polynomial.C c`.
-/

/-- The polynomial ring `R[X]` over a commutative ring `R` (with unity): Mathlib's `Polynomial R`,
whose elements are the polynomials `a₀ + a₁ X + ⋯ + a_k X^k` with coefficients in `R`, added
coefficient by coefficient and multiplied by expanding and collecting the powers of `X`. The
elements of `R` are the constant polynomials, through the ring homomorphism `Polynomial.C`.

See more: shoup-computational-intro p.194
See more: shoup-computational-intro p.195
See more: shoup-computational-intro p.194 -/
abbrev PolynomialRing (R : Type*) [CommRing R] : Type _ :=
  Polynomial R
