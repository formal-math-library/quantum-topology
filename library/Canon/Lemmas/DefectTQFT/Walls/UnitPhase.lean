/-
The unit as a phase algebra and the local modules over it as a ribbon category.
-/
import Canon.Lemmas.TensorCat.CondensationDim.LocalTwist
import Canon.Lemmas.TensorCat.DomainWallModels
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels
import Canon.Lemmas.TensorCat.UnitLocalModules
import Canon.TensorCat.Condensable
import Canon.TensorCat.Modular
import Canon.TensorCat.SymmetricFrobenius
import Canon.TensorCat.TwistPivotal

/-!
# The transparent phase

In a ribbon category the unit is Δ-separable symmetric, and the category is ribbon equivalent to
the local modules over the unit.
-/

noncomputable section

namespace DefectTQFT.Walls

open CategoryTheory MonoidalCategory MonObj ComonObj Limits TensorCat

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The unit is symmetric for every twist. -/
theorem unit_isSymmetricAlgebra (hθ : IsRibbon θ) :
    letI := DomainWallModels.unitFrobenius C
    IsSymmetricAlgebra (𝟙_ C) θ ε[𝟙_ C] := by
  let _ := DomainWallModels.unitFrobenius C
  rw [SymmetricFrobeniusModels.isSymmetricAlgebra_iff_pairing]
  simp [MonObj.mul_def, unitors_equal, unitors_inv_equal, hθ.1.app_unit]

/-- The unit is Δ-separable symmetric for the pivotal structure of every ribbon structure. -/
theorem unit_isDeltaSeparableSymmetric (hθ : IsRibbon θ) :
    letI := DomainWallModels.unitFrobenius C
    letI := twistPivotal θ hθ.1
    IsDeltaSeparableSymmetric (𝟙_ C) := by
  let _ := DomainWallModels.unitFrobenius C
  let _ := twistPivotal θ hθ.1
  have e : pairingMapPivotal (𝟙_ C) ε[𝟙_ C] = pairingMapLeft (𝟙_ C) θ ε[𝟙_ C] := by
    simp only [pairingMapPivotal, pairingMapLeft, coevaluationPivotal,
      SymmetricFrobeniusModels.coevaluation_twistPivotal hθ (𝟙_ C)]
  exact ⟨(λ_ (𝟙_ C)).inv_hom_id, (unit_isSymmetricAlgebra hθ).trans e.symm⟩

/-- A ribbon category is ribbon equivalent to the local modules over its unit. -/
theorem isRibbonEquivalent_unit {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] [IsFusion k C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (hθ : IsRibbon θ)
    (hc : IsCondensable k (𝟙_ C)) :
    letI := UnitLocalModules.rightRigid (C := C)
    IsRibbonEquivalent k θ (LocalMod.twistIso (A := 𝟙_ C) hθ.1 hθ.1.app_unit) := by
  let _ := UnitLocalModules.rightRigid (C := C)
  have h1 : (UnitLocalModules.functor C).Additive := ⟨fun {_ _ _ _} => Subtype.ext rfl⟩
  have h2 : (UnitLocalModules.functor C).Linear k := ⟨fun _ _ => Subtype.ext rfl⟩
  exact ⟨hθ, LocalMod.isRibbon_twistIso hc hθ hθ.1.app_unit, UnitLocalModules.functor C,
    inferInstance, ⟨h1, h2, inferInstance, inferInstance, inferInstance⟩, inferInstance,
    fun _ => Subtype.ext rfl⟩

end DefectTQFT.Walls

end
