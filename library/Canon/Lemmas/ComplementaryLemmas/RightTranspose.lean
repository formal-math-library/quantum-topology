import Canon.CategoryTheory.Monoidal.Ribbon.Balanced

/-!
# Transposes along a right dual, and the twists of a point of a tensor product

## Main results

* `ComplementaryLemmas.tensorRightHomEquiv_symm_comp_whiskerRight`,
  `ComplementaryLemmas.tensorRightHomEquiv_symm_comp_whiskerLeft_rightAdjointMate`: the transpose of
  `ψ : A ⟶ Z ⊗ W∨` to `A ⊗ W ⟶ Z` is natural in `Z` and in `W`.
* `ComplementaryLemmas.comp_doubleBraiding_inv`, `ComplementaryLemmas.comp_twist_comp_doubleBraiding`: on the
  morphisms `𝟙 ⟶ A ⊗ Y` the double braiding of `A` and `Y` is the inverse twist of both.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The transpose of `ψ ≫ h ▷ W∨` is the transpose of `ψ` followed by `h`. -/
theorem tensorRightHomEquiv_symm_comp_whiskerRight {A Z Z' W W' : C} [ExactPairing W W']
    (ψ : A ⟶ Z ⊗ W') (h : Z ⟶ Z') : (tensorRightHomEquiv A W W' Z').symm (ψ ≫ h ▷ W') =
      (tensorRightHomEquiv A W W' Z).symm ψ ≫ h := by
  rw [Equiv.symm_apply_eq, tensorRightHomEquiv_naturality, Equiv.apply_symm_apply]

/-- The transpose of `ψ ≫ Z ◁ g∨` is `A ◁ g` followed by the transpose of `ψ`. -/
theorem tensorRightHomEquiv_symm_comp_whiskerLeft_rightAdjointMate {A Z W : C} [HasRightDual W]
    (ψ : A ⟶ Z ⊗ Wᘁ) (g : W ⟶ W) :
    (tensorRightHomEquiv A W Wᘁ Z).symm (ψ ≫ Z ◁ gᘁ) =
      A ◁ g ≫ (tensorRightHomEquiv A W Wᘁ Z).symm ψ := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    rightAdjointMate_comp_evaluation, whiskerLeft_comp_assoc, ← associator_naturality_right_assoc,
    whisker_exchange_assoc]

/-- On the morphisms `𝟙 ⟶ A ⊗ Y` the inverse double braiding of `A` and `Y` is the twist of
both. -/
theorem comp_doubleBraiding_inv [BraidedCategory C] [BalancedCategory C] {A Y : C}
    (v : 𝟙_ C ⟶ A ⊗ Y) : v ≫ (β_ Y A).inv ≫ (β_ A Y).inv =
      v ≫ ((BalancedCategory.twist A).hom ⊗ₘ (BalancedCategory.twist Y).hom) := by
  have h := BalancedCategory.twist_naturality v
  rw [BalancedCategory.twist_unit, Category.id_comp, BalancedCategory.twist_tensor,
    ← BraidedCategory.braiding_naturality, ← BraidedCategory.braiding_naturality_assoc] at h
  rw [← Category.assoc, Iso.comp_inv_eq, Iso.comp_inv_eq, Category.assoc, Category.assoc, h]

/-- On the morphisms `𝟙 ⟶ A ⊗ Y` the double braiding of `A` and `Y` with the twist of `Y` is the
inverse twist of `A`. -/
theorem comp_twist_comp_doubleBraiding [BraidedCategory C] [BalancedCategory C] {A Y : C}
    (v : 𝟙_ C ⟶ A ⊗ Y) : v ≫ A ◁ (BalancedCategory.twist Y).hom ≫ (β_ A Y).hom ≫ (β_ Y A).hom =
      v ≫ (BalancedCategory.twist A).inv ▷ Y := by
  have h := comp_doubleBraiding_inv (v ≫ A ◁ (BalancedCategory.twist Y).hom ≫ (β_ A Y).hom ≫
    (β_ Y A).hom)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h
  rw [← cancel_mono ((BalancedCategory.twist A).hom ⊗ₘ (BalancedCategory.twist Y).hom),
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← h,
    MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

end ComplementaryLemmas
