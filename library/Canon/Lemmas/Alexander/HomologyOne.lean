/-
The first integral homology of a space that has an Alexander polynomial.
-/
import Canon.Alexander.Module
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The first homology of a space with an Alexander polynomial

A space that has an Alexander polynomial is path connected and its fundamental group maps onto
the infinite cyclic group with the commutator subgroup as kernel.  By the Hurewicz theorem in
degree one its first singular homology group with integer coefficients is infinite cyclic.

## Main results

* `Alexander.IsAlexanderPolynomial.nonempty_abelianization_mulEquiv`: the abelianised fundamental
  group is infinite cyclic.
* `Alexander.IsAlexanderPolynomial.nonempty_singularHomology_one_addEquiv_int`: the first
  singular homology group, for Mathlib's singular homology functor, is infinite cyclic.
-/

open AlgebraicTopology LaurentPolynomial

namespace Alexander

/-- The abelianised fundamental group of a space that has an Alexander polynomial is infinite
cyclic, at the base point of the definition and hence at every base point. -/
theorem IsAlexanderPolynomial.nonempty_abelianization_mulEquiv {C : Type*} [TopologicalSpace C]
    {Δ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial C Δ) :
    ∃ x : C, Nonempty (Abelianization (FundamentalGroup C x) ≃* Multiplicative ℤ) := by
  obtain ⟨-, x, φ, hφ, hker, -⟩ := h
  exact ⟨x, ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ)⟩⟩

/-- The first singular homology group with integer coefficients of a space that has an
Alexander polynomial is infinite cyclic. -/
theorem IsAlexanderPolynomial.nonempty_singularHomology_one_addEquiv_int {C : Type}
    [TopologicalSpace C] {Δ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial C Δ) :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of C)) ≃+ ℤ) := by
  have : PathConnectedSpace C := h.1
  obtain ⟨x, ⟨e⟩⟩ := h.nonempty_abelianization_mulEquiv
  exact ⟨((Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x).symm.trans
    (MulEquiv.toAdditive e)).trans (AddEquiv.additiveMultiplicative ℤ)⟩

end Alexander
