import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Cyclotomic expansions of power series

A cyclotomic expansion writes a power series at `q = 1` as a sum of Laurent polynomials in `q`
times the products `(q - 1) (q² - 1) ⋯ (qⁿ - 1)`, which are divisible by growing powers of the
variable.
-/

open scoped LaurentPolynomial

namespace Export

/-- The sequence `c` of integer Laurent polynomials is a cyclotomic expansion of the power series
`s` at `q`, a unit power series with constant coefficient `1`: the series `s` is the sum over all
`n` of `cₙ(q) (q - 1) (q² - 1) ⋯ (qⁿ - 1)`. The `n`-th term is a multiple of `Xⁿ`, so the sum
converges; it is read as: for every `N`, the sum of the terms with `n < N` agrees with `s` modulo
`X ^ N`.

See more: ohtsuki-problems-invariants p.119
Convention: the source has rational coefficients and the variable `q - 1`, which is the case `q = 1 + X`; here `R` is any commutative ring and `q` any series with constant coefficient `1`, as `q = exp X` for the variable `h` with `q = exp h`. -/
def IsCyclotomicExpansion {R : Type*} [CommRing R] (q : (PowerSeries R)ˣ) (s : PowerSeries R)
    (c : ℕ → ℤ[T;T⁻¹]) : Prop :=
  PowerSeries.constantCoeff (q : PowerSeries R) = 1 ∧
    ∀ N : ℕ, PowerSeries.X ^ N ∣ s - ∑ n ∈ Finset.range N,
      LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries R)) q (c n) *
        ∏ i ∈ Finset.range n, ((q : PowerSeries R) ^ (i + 1) - 1)

end Export
