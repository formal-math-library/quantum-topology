/-
Scalars among the 3-morphisms of finite tensor categories, with free ends.
-/
import Canon.HigherFusion.GappedBoundary.Scalars.Sanity
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Scalars with free ends

In a presentation of the 3-category of finite tensor categories the 3-morphisms that two numbers
label are different when the numbers are. With free ends, as objects of the category of arrows,
they are isomorphic as soon as both numbers are invertible or both are zero: only zero is told
apart from the others.
-/

open CategoryTheory HigherCat TensorCat HigherFusion HigherFusion.ScalarsTests

namespace Checks

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- The 3-morphism that a number labels is invertible exactly when the number is. -/
theorem isIso_vectScalar_iff (z : ℂ) : IsIso (C := hoCat _) (vectScalar P z) ↔ z ≠ 0 := by
  constructor
  · rintro ⟨g, hg, -⟩ rfl
    obtain ⟨w, rfl⟩ := vectScalar_surjective P g
    rw [vectScalar_comp, ← vectScalar_one P] at hg
    exact one_ne_zero ((vectScalar_injective P hg).symm.trans (zero_mul w))
  · intro hz
    exact ⟨vectScalar P z⁻¹, by rw [vectScalar_comp, mul_inv_cancel₀ hz, vectScalar_one],
      by rw [vectScalar_comp, inv_mul_cancel₀ hz, vectScalar_one]⟩

/-- With free ends the scalars of two numbers are isomorphic exactly when both numbers are zero or
neither is; so each invertible one is identified with the identity. -/
theorem nonempty_arrow_vectScalar_iso_iff (z w : ℂ) :
    Nonempty (Arrow.mk (vectScalar P z) ≅ Arrow.mk (vectScalar P w)) ↔ (z = 0 ↔ w = 0) := by
  constructor
  · rintro ⟨e⟩
    have h := (MorphismProperty.isomorphisms _).arrow_mk_iso_iff e
    rw [MorphismProperty.isomorphisms.iff, MorphismProperty.isomorphisms.iff,
      isIso_vectScalar_iff, isIso_vectScalar_iff] at h
    exact not_iff_not.1 h
  · intro h
    by_cases hz : z = 0
    · obtain rfl := hz
      obtain rfl := h.1 rfl
      exact ⟨Iso.refl _⟩
    · have := (isIso_vectScalar_iff P z).2 hz
      have := (isIso_vectScalar_iff P w).2 fun hw => hz (h.2 hw)
      exact ⟨Arrow.isoMk (asIso (vectScalar P z) ≪≫ (asIso (vectScalar P w)).symm) (Iso.refl _)
        (by simp)⟩

end Checks
