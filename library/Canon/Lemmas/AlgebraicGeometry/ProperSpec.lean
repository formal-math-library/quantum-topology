import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Proper maps of affine schemes

## Main results

* `AlgebraicGeometry.isProper_SpecMap_iff`: they are the finite ones.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A map of affine schemes is proper exactly if the map of rings is finite. -/
theorem isProper_SpecMap_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    IsProper (Spec.map φ) ↔ φ.hom.Finite := by
  rw [← IsFinite.SpecMap_iff, IsFinite.iff_isProper_and_isAffineHom]
  exact ⟨fun h => ⟨h, inferInstance⟩, fun h => h.1⟩

end AlgebraicGeometry
