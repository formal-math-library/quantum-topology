/-
Positive dimensions across the two parts of the library.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Lemmas.TensorCat.PositiveTwistFPdim

/-!
# Positive dimensions of the ribbon categories of the other part of the library

A modular category of the other part of the library with positive dimensions has, with its twist, positive
dimensions in the sense of this library.

## Main results

* `TensorCat.isPositiveTwist_otherTwist`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [Canon.IsModularCategory ℂ C]

/-- The twist of a modular category of the other part of the library with positive dimensions is positive. -/
theorem isPositiveTwist_otherTwist (h : Canon.HasPositiveDimensions C) :
    IsPositiveTwist (RingHom.id ℂ) (otherTwist C) := by
  have hmod := isModular_of_otherModular ℂ (C := C)
  refine ⟨hmod.1, fun a => ?_⟩
  obtain ⟨r, hr, he⟩ := h a.out inferInstance
  refine ⟨r, hr, ?_⟩
  have hd := catDim_toOtherRibbonCategory (otherTwist C) (isRibbon_otherTwist C) a.out
  rw [toOtherRibbonCategory_otherTwist] at hd
  have := hmod.1.1
  have := simple_unit_of_isSemisimple ℂ (C := C)
  rw [RingHom.id_apply, ribbonScalarDim, ← hd, he]
  exact endScalar_smul_id ℂ (id_nonzero (𝟙_ C)) _

end TensorCat
