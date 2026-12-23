import Canon.CategoryTheory.Monoidal.Ribbon.Coend

universe v u

namespace CategoryTheory.RibbonCoendFurtherChecks

open MonoidalCategory RibbonCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The twist of the unit is the identity, `θ_𝟙 = 𝟙`. -/
theorem twist_tensorUnit [BalancedCategory C] : (BalancedCategory.twist (𝟙_ C)).hom = 𝟙 _ := by
  have key : (BalancedCategory.twist (𝟙_ C)).hom ≫ (BalancedCategory.twist (𝟙_ C)).hom =
      (BalancedCategory.twist (𝟙_ C)).hom := by
    have h1 := BalancedCategory.twist_naturality (λ_ (𝟙_ C)).hom
    rw [BalancedCategory.twist_tensor, braiding_tensorUnit_left] at h1
    simp only [MonoidalCategory.tensorHom_def, id_whiskerLeft, whiskerRight_id, unitors_equal,
      unitors_inv_equal, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.cancel_iso_hom_left] at h1
    exact h1.symm
  rw [← cancel_epi (BalancedCategory.twist (𝟙_ C)).hom, Category.comp_id]
  exact key

/-- In a ribbon category `ev_X ∘ c_{X,Xᘁ} ∘ (θ_X² ⊗ Xᘁ) = ev_X ∘ c_{Xᘁ,X}⁻¹`: the twist is
natural at `ev_X`, `θ_𝟙 = 𝟙`, the balance equation at `Xᘁ ⊗ X` and `θ_{Xᘁ} = (θ_X)ᘁ`. -/
theorem twist_sq_braiding_evaluation [RightRigidCategory C] [RibbonCategory C] (X : C) :
    ((BalancedCategory.twist X).hom ≫ (BalancedCategory.twist X).hom) ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫
      ε_ X Xᘁ = (β_ Xᘁ X).inv ≫ ε_ X Xᘁ := by
  have h1 := BalancedCategory.twist_naturality (ε_ X Xᘁ)
  rw [twist_tensorUnit, Category.comp_id, BalancedCategory.twist_tensor,
    RibbonCategory.twist_rightDual, tensorHom_def', Category.assoc, Category.assoc,
    Category.assoc, rightAdjointMate_comp_evaluation] at h1
  conv_rhs => rw [h1]
  rw [Iso.inv_hom_id_assoc, comp_whiskerRight, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_left_assoc]

/-- The body of `leftDrinfeld` is its drawing: `coev_{X∨}` right of `X`, the crossing
`c_{X∨∨,X}⁻¹`, then `ev_X`, with `X∨ = ᘁX`.
See more: lyubashenko-invariants-mcg, §1.2, unnumbered.
Catalogue: qt-con-functorial-isomorphisms-u-between-x-and-its-iterated-duals-a. -/
theorem leftDrinfeld_eq_drawing [LeftRigidCategory C] (X : C) :
    leftDrinfeld X = (ρ_ X).inv ≫ X ◁ η_ (ᘁ(ᘁX)) (ᘁX) ≫ (α_ X (ᘁ(ᘁX)) (ᘁX)).inv ≫
      (β_ (ᘁ(ᘁX)) X).inv ▷ (ᘁX) ≫ (α_ (ᘁ(ᘁX)) X (ᘁX)).hom ≫ (ᘁ(ᘁX)) ◁ ε_ (ᘁX) X ≫
        (ρ_ (ᘁ(ᘁX))).hom := by
  have h : (α_ X (ᘁ(ᘁX)) (ᘁX)).inv ≫ (β_ (ᘁ(ᘁX)) X).inv ▷ (ᘁX) ≫ (α_ (ᘁ(ᘁX)) X (ᘁX)).hom =
      (β_ ((ᘁ(ᘁX)) ⊗ (ᘁX)) X).inv ≫ (α_ (ᘁ(ᘁX)) (ᘁX) X).hom ≫ (ᘁ(ᘁX)) ◁ (β_ (ᘁX) X).hom := by
    rw [BraidedCategory.braiding_tensor_left_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [reassoc_of% h, BraidedCategory.braiding_inv_naturality_right_assoc,
    braiding_inv_tensorUnit_left]
  simp only [leftDrinfeld, Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.RibbonCoendFurtherChecks
