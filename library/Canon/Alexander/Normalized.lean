import Mathlib.Algebra.Polynomial.Laurent

/-!
# The normalisation of Alexander polynomials

An Alexander polynomial of a knot is only defined up to multiplication by a unit `± T ^ k` of
`ℤ[T;T⁻¹]`. For a knot in an integral homology sphere there is exactly one representative that
is invariant under `T ↦ T⁻¹` and takes the value `1` at `T = 1`; the sources call it the
normalised, symmetrised or Conway-normalised Alexander polynomial. This file defines the
normalisation condition as a predicate on integral Laurent polynomials.

## Main definitions

* `Alexander.IsConwayNormalized`: `Δ (T⁻¹) = Δ (T)` and `Δ (1) = 1`.

That every class of associated Laurent polynomials holds at most one normalised member is proved
in `Canon.Lemmas.Alexander.ConwayNormalized`.
-/

open scoped LaurentPolynomial

namespace Alexander

/-- An integral Laurent polynomial `Δ` is Conway-normalised when it is unchanged by the
substitution `T ↦ T⁻¹` and its value at `T = 1` is `1`. In terms of coefficients: the
coefficients of `T ^ i` and `T ^ (-i)` agree for every `i`, and all coefficients add up to `1`.
Two Alexander polynomials of one knot differ by a unit `± T ^ k`, and two associated Laurent
polynomials that are both normalised are equal.

See more: turaev-surgery-formula-torsions-sw p.27
See more: cdm-vassiliev-book p.343 -/
def IsConwayNormalized (Δ : ℤ[T;T⁻¹]) : Prop :=
  LaurentPolynomial.invert Δ = Δ ∧ LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1

end Alexander
