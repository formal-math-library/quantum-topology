/-
The actions present the unit constraints of the composition of bimodule categories.
-/
import Canon.BraidedDualizability.BimoduleAdjunction
import Canon.Lemmas.PrTensor.Bimodule

/-!
# Unit constraints of the composition of bimodule categories

* `BraidedDualizability.isLeftUnitBimodComposite_ofLeftAction`,
  `BraidedDualizability.isRightUnitBimodComposite_ofRightAction`: the presentations by the
  two actions are unit constraints, with identity comparisons.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : TensCat k}

/-- The left action presents the left unit constraint, with identity comparisons. -/
theorem isLeftUnitBimodComposite_ofLeftAction (M : BimodCatB A B) :
    IsLeftUnitBimodComposite (BimodCatB.Composite.ofLeftAction M) := by
  refine ⟨fun a m => Iso.refl _, fun f g => ?_, fun a a' m => ?_, fun a' a m => ?_, fun a m b => ?_⟩
  · change (f ⊵ₗ _) ≫ (_ ⊴ₗ g) ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊙ₗₘ g)
    rw [Category.comp_id, Category.id_comp, MonoidalLeftAction.actionHom_def]
  · change (αₗ a a' m).hom ≫ 𝟙 _ = 𝟙 _ ≫ (αₗ a a' m).hom
    simp
  · change (αₗ a' a m).hom ≫ (a' ⊴ₗ 𝟙 (a ⊙ₗ m)) = 𝟙 _ ≫ (αₗ a' a m).hom
    simp
  · change (TensorCat.BimoduleCategory.middleAssocIso a m b).inv ≫ (𝟙 (a ⊙ₗ m) ⊵ᵣ b) =
      𝟙 _ ≫ (TensorCat.BimoduleCategory.middleAssocIso a m b).inv
    simp

/-- The right action presents the right unit constraint, with identity comparisons. -/
theorem isRightUnitBimodComposite_ofRightAction (M : BimodCatB A B) :
    IsRightUnitBimodComposite (BimodCatB.Composite.ofRightAction M) := by
  refine ⟨fun m b => Iso.refl _, fun f g => ?_, fun m b b' => ?_, fun a m b => ?_, fun m b b' => ?_⟩
  · change (f ⊵ᵣ _) ≫ (_ ⊴ᵣ g) ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊙ᵣₘ g)
    rw [Category.comp_id, Category.id_comp, MonoidalRightAction.actionHom_def]
  · change (αᵣ m b b').inv ≫ 𝟙 _ = 𝟙 _ ≫ (αᵣ m b b').inv
    simp
  · change (TensorCat.BimoduleCategory.middleAssocIso a m b).hom ≫ (a ⊴ₗ 𝟙 (m ⊙ᵣ b)) =
      𝟙 _ ≫ (TensorCat.BimoduleCategory.middleAssocIso a m b).hom
    simp
  · change (αᵣ m b b').hom ≫ (𝟙 (m ⊙ᵣ b) ⊵ᵣ b') = 𝟙 _ ≫ (αᵣ m b b').hom
    simp

end BraidedDualizability
