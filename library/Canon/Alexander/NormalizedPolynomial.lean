import Canon.Alexander.Module

/-!
# The normalised Alexander polynomial

An Alexander polynomial of a knot is only defined up to multiplication by a unit `± T ^ k` of
`ℤ[T;T⁻¹]`. For a knot in an integral homology sphere exactly one of its Alexander polynomials
is invariant under `T ↦ T⁻¹` and takes the value `1` at `T = 1`; the sources call it the
normalised, symmetrised or Conway-normalised Alexander polynomial of the knot.

## Main definitions

* `Alexander.IsNormalizedAlexanderPolynomial`: `Δ` is the normalised Alexander polynomial of a
  space, an Alexander polynomial `Δ` of the space with `Δ (T⁻¹) = Δ (T)` and `Δ (1) = 1`; for
  the complement of a knot this is the normalised Alexander polynomial of the knot.

The two normalising conditions by themselves, as a predicate on integral Laurent polynomials,
are `Alexander.IsConwayNormalized` of `Canon.Alexander.Normalized`.
-/

open scoped LaurentPolynomial

namespace Alexander

/-- The Laurent polynomial `Δ` is the normalised Alexander polynomial of the space `C`: it is an
Alexander polynomial of `C`, it is unchanged by the substitution `T ↦ T⁻¹`, and its value at
`T = 1` is `1`. For the complement `C` of a knot in an integral homology `3`-sphere this is the
Alexander polynomial of the knot, normalised (and symmetrised) so that `Δ (T⁻¹) = Δ (T)` and
`Δ (1) = 1`. A space has at most one normalised Alexander polynomial.

See more: turaev-surgery-formula-torsions-sw p.27
See more: cdm-vassiliev-book p.343
Convention: a knot enters through its complement, and the Alexander polynomials of a space are those of `Alexander.IsAlexanderPolynomial`, defined for every path connected space with infinite cyclic first homology; a space without Alexander polynomials has no normalised one. -/
def IsNormalizedAlexanderPolynomial (C : Type*) [TopologicalSpace C] (Δ : ℤ[T;T⁻¹]) : Prop :=
  IsAlexanderPolynomial C Δ ∧ LaurentPolynomial.invert Δ = Δ ∧
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1

end Alexander
