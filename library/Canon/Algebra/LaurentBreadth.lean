import Mathlib.Algebra.Polynomial.Laurent

/-!
# Monic Laurent polynomials and the breadth of a Laurent polynomial

For a Laurent polynomial `f = ∑_{i=r}^{s} aᵢ Tⁱ` with `a_r ≠ 0` and `a_s ≠ 0`, the coefficient `a_s`
is its top coefficient and `s - r` is its breadth (the "degree" of Friedl and Vidussi, elsewhere
called the span). Both are unchanged when `f` is multiplied by a unit `u * T ^ k` of `R[T;T⁻¹]`
(up to the unit `u` for the top coefficient), which is why they make sense for polynomials that
are only defined up to units, such as Alexander polynomials.

## Main definitions

* `LaurentPolynomial.IsMonic f`: the top coefficient of `f` is a unit.
* `LaurentPolynomial.breadth f`: the highest exponent of `f` minus its lowest exponent.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {R : Type*} [Semiring R]

/-- A Laurent polynomial `f` is *monic* if its top coefficient is a unit of `R`: there is an
integer `n` which is the largest exponent occurring in `f` (so `f ≠ 0`) and whose coefficient is a
unit. Over `ℤ` this says that the top coefficient is `1` or `-1`. The zero polynomial is not
monic.

See more: friedl-vidussi-twisted-alexander-fibered p.11 -/
def IsMonic (f : R[T;T⁻¹]) : Prop :=
  ∃ n : ℤ, f.degree = n ∧ IsUnit (f.coeff n)

/-- The *breadth* of a Laurent polynomial `f`: for `f ≠ 0` with highest exponent `s` and lowest
exponent `r` it is the natural number `s - r`; for `f = 0` it is `⊥`, which stands for `-∞`.
Friedl and Vidussi write `deg f` for it.

See more: friedl-vidussi-twisted-alexander-fibered p.11 -/
def breadth (f : R[T;T⁻¹]) : WithBot ℕ :=
  if h : f.coeff.support.Nonempty then
    ((f.coeff.support.max' h - f.coeff.support.min' h).toNat : ℕ)
  else ⊥

end LaurentPolynomial
