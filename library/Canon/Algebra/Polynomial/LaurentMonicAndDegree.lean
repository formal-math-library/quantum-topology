/-
Monic Laurent polynomials and the degree of a Laurent polynomial as the span of its exponents.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# Monic Laurent polynomials and their degree

A nonzero Laurent polynomial `f = ∑ aᵢ Tⁱ` over a commutative semiring `R` has a highest exponent
`s` and a lowest exponent `r`.  It is monic when its top coefficient `a_s` is a unit of `R`, and
its degree is the span `s - r` of its exponents; the zero polynomial has degree `-∞`.  Both are
unchanged when `f` is multiplied by a unit `u Tᵏ` of `R[T;T⁻¹]`, so they make sense for
polynomials known only up to such units, like Alexander polynomials.

## Main definitions

* `LaurentPolynomial.highestExponent f`, `LaurentPolynomial.lowestExponent f`: the exponents `s`
  and `r`.
* `LaurentPolynomial.monicAndDegree f`: the pair made of the statement that `f` is monic and of
  the degree of `f`.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {R : Type*} [CommSemiring R]

/-- The highest exponent `s` of a Laurent polynomial `f`: the largest integer `i` whose
coefficient in `f` is not zero.  The zero polynomial has no such integer; the supremum of the
empty set of integers is `0`. -/
noncomputable def highestExponent (f : R[T;T⁻¹]) : ℤ :=
  sSup {i : ℤ | f.coeff i ≠ 0}

/-- The lowest exponent `r` of a Laurent polynomial `f`: the smallest integer `i` whose
coefficient in `f` is not zero.  For the zero polynomial the value is `0`. -/
noncomputable def lowestExponent (f : R[T;T⁻¹]) : ℤ :=
  sInf {i : ℤ | f.coeff i ≠ 0}

open Classical in
/-- **Monic Laurent polynomials and the degree of a Laurent polynomial**, over a commutative
semiring `R`.  For a nonzero `f = ∑ aᵢ Tⁱ` let `s` be its highest and `r` its lowest exponent.

The first component is the statement that `f` is *monic*: `f` is not zero and its top
coefficient `a_s` is a unit of `R`.  The second component is the *degree* of `f`, the span of
its exponents: the natural number `s - r` when `f` is not zero, and `⊥`, which stands for `-∞`,
when `f = 0`.

Over `ℤ` the polynomial `T² - T + 1` is monic of degree `2`, and `2 T² - 3 T + 2` has degree `2`
and is not monic.

See more: friedl-vidussi-survey-twisted-alexander p.19
See more: friedl-vidussi-twisted-alexander-fibered p.1
Convention: the pair is (monic, degree); the degree takes values in `WithBot ℕ` with `⊥` for `-∞`; the zero polynomial is not monic. -/
noncomputable def monicAndDegree (f : R[T;T⁻¹]) : Prop × WithBot ℕ :=
  (f ≠ 0 ∧ IsUnit (f.coeff (highestExponent f)),
    if f = 0 then ⊥ else (((highestExponent f - lowestExponent f).toNat : ℕ) : WithBot ℕ))

end LaurentPolynomial
