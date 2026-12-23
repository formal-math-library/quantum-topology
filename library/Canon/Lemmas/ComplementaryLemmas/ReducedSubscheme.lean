import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Morphisms from a reduced scheme into a closed subset
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ComplementaryLemmas.ReducedSubscheme

/-- A morphism from a reduced scheme into a closed subset kills its vanishing ideal. -/
theorem vanishingIdeal_le_ker {S T : Scheme.{u}} [IsReduced T] (f : T ⟶ S) (Z : Closeds S)
    (h : Set.range f ⊆ Z) : Scheme.IdealSheafData.vanishingIdeal Z ≤ Scheme.Hom.ker f := by
  refine Scheme.IdealSheafData.gci.gc.le_u fun U a ha => ?_
  rw [RingHom.mem_ker]
  refine eq_zero_of_basicOpen_eq_bot _ (eq_bot_iff.2 fun t ht => ?_)
  rw [← Scheme.preimage_basicOpen] at ht
  obtain ⟨p, hp⟩ : f t ∈ Set.range U.2.fromSpec := U.2.range_fromSpec ▸ S.basicOpen_le a ht
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at ha
  have hpa := (PrimeSpectrum.mem_vanishingIdeal _ _).1 ha p
    (show IsAffineOpen.fromSpec U.2 p ∈ (Z : Set S) from hp ▸ h ⟨t, rfl⟩)
  have hb : p ∈ U.2.fromSpec ⁻¹ᵁ S.basicOpen a := by
    change U.2.fromSpec p ∈ S.basicOpen a
    rwa [hp]
  rw [U.2.fromSpec_preimage_basicOpen] at hb
  exact (hb hpa).elim

end ComplementaryLemmas.ReducedSubscheme
