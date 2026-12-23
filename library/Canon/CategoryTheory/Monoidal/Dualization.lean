import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Dualization in a symmetric monoidal category

The dualizable objects of a symmetric monoidal category form a symmetric monoidal subcategory.
Taking duals is a symmetric monoidal functor from its opposite to itself, and applying it twice gives
the identity up to natural isomorphism.

## Main definitions

* `CategoryTheory.MonoidalCategory.dualization C`: the functor `X ↦ Xᘁ`.
* `CategoryTheory.MonoidalCategory.dualization_braided`: it is symmetric monoidal.
* `CategoryTheory.MonoidalCategory.dualizationInvolutionIso`: it is an involution.
-/

universe v₁ u₁

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory

/-- The unit is dualizable, and so is the tensor product of two dualizable objects, its dual being
`Yᘁ ⊗ Xᘁ`.  So the dualizable objects form a monoidal subcategory. -/
instance MonoidalCategory.dualizableObjects_isMonoidal (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] : (dualizableObjects C).IsMonoidal where
  prop_unit := ⟨inferInstance⟩
  prop_tensor X Y hX hY := ⟨@hasRightDualTensor _ _ _ X Y hX.some hY.some⟩

/-- Dualization in a symmetric monoidal category: the functor that sends a dualizable object to its
dual and a morphism to its transpose.  The dual is dualizable again, by the symmetry. -/
noncomputable def MonoidalCategory.dualization (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] [SymmetricCategory C] :
    (dualizableObjects C).FullSubcategoryᵒᵖ ⥤ (dualizableObjects C).FullSubcategory :=
  letI (X : (dualizableObjects C).FullSubcategory) : HasRightDual X.obj := X.property.some
  { obj X := ⟨X.unop.objᘁ,
      ⟨{ rightDual := X.unop.obj, exact := BraidedCategory.exactPairing_swap _ _ }⟩⟩
    map f := ObjectProperty.homMk (rightAdjointMate f.unop.hom)
    map_id X := by ext; exact rightAdjointMate_id
    map_comp f g := by ext; exact comp_rightAdjointMate }

section DualizationMonoidal

open MonoidalOpposite Opposite

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Maps into a right dual are determined by their evaluations. -/
private lemma dualization_eval_ext {X Y A : C} [ExactPairing X Y] {f g : A ⟶ Y}
    (h : f ▷ X ≫ ε_ X Y = g ▷ X ≫ ε_ X Y) : f = g := by
  have key : ∀ f : A ⟶ Y, f = (ρ_ A).inv ≫ A ◁ η_ X Y ≫ (α_ A X Y).inv ≫
      (f ▷ X ≫ ε_ X Y) ▷ Y ≫ (λ_ Y).hom := by
    intro f
    calc f = f ⊗≫ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ 𝟙 _ := by
          rw [ExactPairing.coevaluation_evaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ η_ X Y ≫ f ▷ (X ⊗ Y)) ⊗≫ ε_ X Y ▷ Y ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by monoidal
  rw [key f, key g, h]

/-- The isomorphism between two right duals of one object is compatible with the evaluations. -/
private lemma dualization_rightDualIso_eval {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom ▷ X ≫ @ExactPairing.evaluation _ _ _ X Y₂ p₂ =
      @ExactPairing.evaluation _ _ _ X Y₁ p₁ := by
  have := @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
  exact this

/-- The comparison `yᘁ ⊗ xᘁ ⟶ (x ⊗ y)ᘁ` of the tensor product of the duals with the dual of the
tensor product. -/
private noncomputable abbrev dualTensorHom (x y : C) [HasRightDual x] [HasRightDual y]
    [HasRightDual (x ⊗ y)] :
    yᘁ ⊗ xᘁ ⟶ (x ⊗ y)ᘁ :=
  (rightDualIso ExactPairing.tensor HasRightDual.exact).hom

/-- The comparison is compatible with the evaluations. -/
private lemma dualTensorHom_eval (x y : C) [HasRightDual x] [HasRightDual y]
    [HasRightDual (x ⊗ y)] :
    dualTensorHom x y ▷ (x ⊗ y) ≫ ε_ (x ⊗ y) (x ⊗ y)ᘁ =
      𝟙 _ ⊗≫ (yᘁ : C) ◁ (ε_ x xᘁ ▷ y) ⊗≫ ε_ y yᘁ :=
  dualization_rightDualIso_eval _ _

/-- The comparison is natural in the first variable. -/
private lemma dualTensorHom_natural_left {x y z : C} [HasRightDual x] [HasRightDual y]
    [HasRightDual z]
    [HasRightDual (x ⊗ z)] [HasRightDual (y ⊗ z)] (g : y ⟶ x) :
    (zᘁ : C) ◁ gᘁ ≫ dualTensorHom y z = dualTensorHom x z ≫ (g ▷ z)ᘁ := by
  apply dualization_eval_ext (X := y ⊗ z)
  calc (zᘁ ◁ gᘁ ≫ dualTensorHom y z) ▷ (y ⊗ z) ≫ ε_ (y ⊗ z) (y ⊗ z)ᘁ
      = (zᘁ ◁ gᘁ) ▷ (y ⊗ z) ≫ (𝟙 _ ⊗≫ (zᘁ : C) ◁ (ε_ y yᘁ ▷ z) ⊗≫ ε_ z zᘁ) := by
        rw [comp_whiskerRight, Category.assoc, dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ (zᘁ : C) ◁ ((gᘁ ▷ y ≫ ε_ y yᘁ) ▷ z) ⊗≫ ε_ z zᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ (zᘁ : C) ◁ ((xᘁ ◁ g ≫ ε_ x xᘁ) ▷ z) ⊗≫ ε_ z zᘁ := by
        rw [rightAdjointMate_comp_evaluation]
    _ = ((zᘁ : C) ⊗ xᘁ) ◁ (g ▷ z) ≫ (𝟙 _ ⊗≫ (zᘁ : C) ◁ (ε_ x xᘁ ▷ z) ⊗≫ ε_ z zᘁ) := by monoidal
    _ = (dualTensorHom x z ≫ (g ▷ z)ᘁ) ▷ (y ⊗ z) ≫ ε_ (y ⊗ z) (y ⊗ z)ᘁ := by
        rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
          ← whisker_exchange_assoc, dualTensorHom_eval]

/-- The comparison is natural in the second variable. -/
private lemma dualTensorHom_natural_right {x a b : C} [HasRightDual x] [HasRightDual a]
    [HasRightDual b]
    [HasRightDual (x ⊗ a)] [HasRightDual (x ⊗ b)] (g : b ⟶ a) :
    gᘁ ▷ xᘁ ≫ dualTensorHom x b = dualTensorHom x a ≫ (x ◁ g)ᘁ := by
  apply dualization_eval_ext (X := x ⊗ b)
  calc (gᘁ ▷ xᘁ ≫ dualTensorHom x b) ▷ (x ⊗ b) ≫ ε_ (x ⊗ b) (x ⊗ b)ᘁ
      = (gᘁ ▷ xᘁ) ▷ (x ⊗ b) ≫ (𝟙 _ ⊗≫ (bᘁ : C) ◁ (ε_ x xᘁ ▷ b) ⊗≫ ε_ b bᘁ) := by
        rw [comp_whiskerRight, Category.assoc, dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ (gᘁ ▷ (((xᘁ : C) ⊗ x) ⊗ b) ≫ (bᘁ : C) ◁ (ε_ x xᘁ ▷ b)) ⊗≫ ε_ b bᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ ((aᘁ : C) ◁ (ε_ x xᘁ ▷ b) ≫ gᘁ ▷ (𝟙_ C ⊗ b)) ⊗≫ ε_ b bᘁ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (aᘁ : C) ◁ (ε_ x xᘁ ▷ b) ⊗≫ (gᘁ ▷ b ≫ ε_ b bᘁ) := by monoidal
    _ = 𝟙 _ ⊗≫ (aᘁ : C) ◁ (ε_ x xᘁ ▷ b) ⊗≫ (aᘁ ◁ g ≫ ε_ a aᘁ) := by
        rw [rightAdjointMate_comp_evaluation]
    _ = 𝟙 _ ⊗≫ (aᘁ : C) ◁ (ε_ x xᘁ ▷ b ≫ 𝟙_ C ◁ g) ⊗≫ ε_ a aᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ (aᘁ : C) ◁ (((xᘁ : C) ⊗ x) ◁ g ≫ ε_ x xᘁ ▷ a) ⊗≫ ε_ a aᘁ := by
        rw [whisker_exchange]
    _ = ((aᘁ : C) ⊗ xᘁ) ◁ (x ◁ g) ≫ (𝟙 _ ⊗≫ (aᘁ : C) ◁ (ε_ x xᘁ ▷ a) ⊗≫ ε_ a aᘁ) := by monoidal
    _ = (dualTensorHom x a ≫ (x ◁ g)ᘁ) ▷ (x ⊗ b) ≫ ε_ (x ⊗ b) (x ⊗ b)ᘁ := by
        rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
          ← whisker_exchange_assoc, dualTensorHom_eval]

/-- The comparison is associative. -/
private lemma dualTensorHom_assoc {x y z : C} [HasRightDual x] [HasRightDual y] [HasRightDual z]
    [HasRightDual (x ⊗ y)] [HasRightDual (y ⊗ z)] [HasRightDual ((x ⊗ y) ⊗ z)]
    [HasRightDual (x ⊗ (y ⊗ z))] :
    (zᘁ : C) ◁ dualTensorHom x y ≫ dualTensorHom (x ⊗ y) z ≫ ((α_ x y z).inv)ᘁ =
      (α_ zᘁ yᘁ xᘁ).inv ≫ dualTensorHom y z ▷ xᘁ ≫ dualTensorHom x (y ⊗ z) := by
  apply dualization_eval_ext (X := x ⊗ (y ⊗ z))
  calc (zᘁ ◁ dualTensorHom x y ≫ dualTensorHom (x ⊗ y) z ≫ ((α_ x y z).inv)ᘁ) ▷ (x ⊗ (y ⊗ z)) ≫
        ε_ (x ⊗ (y ⊗ z)) (x ⊗ (y ⊗ z))ᘁ
      = (zᘁ ◁ dualTensorHom x y) ▷ (x ⊗ (y ⊗ z)) ≫ ((zᘁ : C) ⊗ (x ⊗ y)ᘁ) ◁ (α_ x y z).inv ≫
          (𝟙 _ ⊗≫ (zᘁ : C) ◁ (ε_ (x ⊗ y) (x ⊗ y)ᘁ ▷ z) ⊗≫ ε_ z zᘁ) := by
        rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
          rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ (zᘁ : C) ◁ ((dualTensorHom x y ▷ (x ⊗ y) ≫ ε_ (x ⊗ y) (x ⊗ y)ᘁ) ▷ z) ⊗≫ ε_ z zᘁ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (zᘁ : C) ◁ ((𝟙 _ ⊗≫ (yᘁ : C) ◁ (ε_ x xᘁ ▷ y) ⊗≫ ε_ y yᘁ) ▷ z) ⊗≫ ε_ z zᘁ := by
        rw [dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ ((zᘁ : C) ⊗ yᘁ) ◁ ε_ x xᘁ ▷ (y ⊗ z) ⊗≫
          (𝟙 (((zᘁ : C) ⊗ yᘁ) ⊗ (y ⊗ z)) ⊗≫ (zᘁ : C) ◁ (ε_ y yᘁ ▷ z) ⊗≫ ε_ z zᘁ) := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((zᘁ : C) ⊗ yᘁ) ◁ ε_ x xᘁ ▷ (y ⊗ z) ⊗≫
          (dualTensorHom y z ▷ (y ⊗ z) ≫ ε_ (y ⊗ z) (y ⊗ z)ᘁ) := by rw [dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ (((zᘁ : C) ⊗ yᘁ) ◁ ε_ x xᘁ ≫ dualTensorHom y z ▷ 𝟙_ C) ▷ (y ⊗ z) ⊗≫
          ε_ (y ⊗ z) (y ⊗ z)ᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ (dualTensorHom y z ▷ ((xᘁ : C) ⊗ x) ≫ ((y ⊗ z)ᘁ : C) ◁ ε_ x xᘁ) ▷ (y ⊗ z) ⊗≫
          ε_ (y ⊗ z) (y ⊗ z)ᘁ := by rw [whisker_exchange]
    _ = ((α_ zᘁ yᘁ xᘁ).inv ≫ dualTensorHom y z ▷ xᘁ) ▷ (x ⊗ (y ⊗ z)) ≫
          (dualTensorHom x (y ⊗ z) ▷ (x ⊗ (y ⊗ z)) ≫ ε_ (x ⊗ (y ⊗ z)) (x ⊗ (y ⊗ z))ᘁ) := by
        rw [dualTensorHom_eval]; monoidal
    _ = _ := by simp only [comp_whiskerRight, Category.assoc]

/-- The comparison is compatible with the left unitor. -/
private lemma dualTensorHom_left_unitality {x : C} [HasRightDual x] [HasRightDual (𝟙_ C)]
    [HasRightDual (𝟙_ C ⊗ x)] :
    (ρ_ xᘁ).hom = (xᘁ : C) ◁ (rightDualIso exactPairingUnit HasRightDual.exact).hom ≫
      dualTensorHom (𝟙_ C) x ≫ ((λ_ x).inv)ᘁ := by
  apply dualization_eval_ext (X := x)
  symm
  calc (xᘁ ◁ (rightDualIso exactPairingUnit HasRightDual.exact).hom ≫ dualTensorHom (𝟙_ C) x ≫
        ((λ_ x).inv)ᘁ) ▷ x ≫ ε_ x xᘁ
      = (xᘁ ◁ (rightDualIso exactPairingUnit HasRightDual.exact).hom) ▷ x ≫
          ((xᘁ : C) ⊗ (𝟙_ C)ᘁ) ◁ (λ_ x).inv ≫
          (𝟙 _ ⊗≫ (xᘁ : C) ◁ (ε_ (𝟙_ C) (𝟙_ C)ᘁ ▷ x) ⊗≫ ε_ x xᘁ) := by
        rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
          rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ (xᘁ : C) ◁ (((rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ 𝟙_ C ≫
          ε_ (𝟙_ C) (𝟙_ C)ᘁ) ▷ x) ⊗≫ ε_ x xᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ (xᘁ : C) ◁ ((ρ_ (𝟙_ C)).hom ▷ x) ⊗≫ ε_ x xᘁ := by
        rw [dualization_rightDualIso_eval]; rfl
    _ = _ := by monoidal

/-- The comparison is compatible with the right unitor. -/
private lemma dualTensorHom_right_unitality {x : C} [HasRightDual x] [HasRightDual (𝟙_ C)]
    [HasRightDual (x ⊗ 𝟙_ C)] :
    (λ_ xᘁ).hom = (rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ xᘁ ≫
      dualTensorHom x (𝟙_ C) ≫ ((ρ_ x).inv)ᘁ := by
  apply dualization_eval_ext (X := x)
  symm
  calc ((rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ xᘁ ≫ dualTensorHom x (𝟙_ C) ≫
        ((ρ_ x).inv)ᘁ) ▷ x ≫ ε_ x xᘁ
      = ((rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ xᘁ) ▷ x ≫
          (((𝟙_ C)ᘁ : C) ⊗ xᘁ) ◁ (ρ_ x).inv ≫
          (𝟙 _ ⊗≫ ((𝟙_ C)ᘁ : C) ◁ (ε_ x xᘁ ▷ 𝟙_ C) ⊗≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ) := by
        rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
          rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ ((rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ ((xᘁ : C) ⊗ x) ≫
          ((𝟙_ C)ᘁ : C) ◁ ε_ x xᘁ) ⊗≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ε_ x xᘁ ≫
          (rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ 𝟙_ C) ⊗≫
          ε_ (𝟙_ C) (𝟙_ C)ᘁ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ε_ x xᘁ ⊗≫ ((rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ 𝟙_ C ≫
          ε_ (𝟙_ C) (𝟙_ C)ᘁ) := by monoidal
    _ = 𝟙 _ ⊗≫ ε_ x xᘁ ⊗≫ (ρ_ (𝟙_ C)).hom := by
        rw [dualization_rightDualIso_eval]; rfl
    _ = _ := by monoidal

end

/-- The isomorphism `xᘁᘁ ≅ x` of a braided category is natural. -/
private lemma dualization_dual_dual_natural {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C]
    {x y : C} [HasRightDual x] [HasRightDual y] [HasRightDual xᘁ] [HasRightDual yᘁ]
    (f : x ⟶ y) :
    (fᘁ)ᘁ ≫ (rightDualIso HasRightDual.exact (BraidedCategory.exactPairing_swap y yᘁ)).hom =
      (rightDualIso HasRightDual.exact (BraidedCategory.exactPairing_swap x xᘁ)).hom ≫ f := by
  apply @dualization_eval_ext _ _ _ _ _ _ (BraidedCategory.exactPairing_swap y yᘁ)
  rw [comp_whiskerRight, Category.assoc, dualization_rightDualIso_eval,
    rightAdjointMate_comp_evaluation]
  change _ = ((rightDualIso HasRightDual.exact (BraidedCategory.exactPairing_swap x xᘁ)).hom ≫ f) ▷
    yᘁ ≫ (β_ y yᘁ).hom ≫ ε_ y yᘁ
  rw [comp_whiskerRight, Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
    ← rightAdjointMate_comp_evaluation f, ← BraidedCategory.braiding_naturality_right_assoc,
    ← whisker_exchange_assoc]
  congr 1
  exact (dualization_rightDualIso_eval _ (BraidedCategory.exactPairing_swap x xᘁ)).symm

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A pairing of the left factor, moved past the braiding of a pair. -/
private lemma dualization_braiding_pairing_left {A a b : C} (e : A ⊗ a ⟶ 𝟙_ C) :
    A ◁ (β_ b a).hom ≫ (α_ A a b).inv ≫ e ▷ b = (α_ A b a).inv ≫ (β_ A b).hom ▷ a ≫
      (α_ b A a).hom ≫ b ◁ e ≫ (ρ_ b).hom ≫ (λ_ b).inv := by
  rw [← cancel_mono (β_ (𝟙_ C) b).hom, Category.assoc, Category.assoc,
    BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    braiding_tensorUnit_left, Iso.hom_inv_id, Category.comp_id]

/-- A pairing of the right factor, moved past the braiding of a pair. -/
private lemma dualization_braiding_pairing_right {A B b : C} (f : B ⊗ b ⟶ 𝟙_ C) :
    (β_ B A).hom ▷ b ≫ (α_ A B b).hom ≫ A ◁ f = (α_ B A b).hom ≫ B ◁ (β_ A b).hom ≫
      (α_ B b A).inv ≫ f ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv := by
  rw [← cancel_mono (β_ A (𝟙_ C)).hom, Category.assoc, Category.assoc,
    BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, braiding_tensorUnit_right,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The nested pairing of `(B ⊗ A) ⊗ (a ⊗ b)` after the braiding of `b` and `a` is that of
`(A ⊗ B) ⊗ (b ⊗ a)` after the braiding of `B` and `A`. -/
private lemma dualization_braiding_nested_pairing {A a B b : C} (e : A ⊗ a ⟶ 𝟙_ C)
    (f : B ⊗ b ⟶ 𝟙_ C) :
    (B ⊗ A) ◁ (β_ b a).hom ≫ (𝟙 _ ⊗≫ B ◁ (e ▷ b) ⊗≫ f) =
      (β_ B A).hom ▷ (b ⊗ a) ≫ (𝟙 _ ⊗≫ A ◁ (f ▷ a) ⊗≫ e) := by
  calc (B ⊗ A) ◁ (β_ b a).hom ≫ (𝟙 _ ⊗≫ B ◁ (e ▷ b) ⊗≫ f)
      = 𝟙 _ ⊗≫ B ◁ (A ◁ (β_ b a).hom ≫ (α_ A a b).inv ≫ e ▷ b) ⊗≫ f := by monoidal
    _ = 𝟙 _ ⊗≫ B ◁ ((β_ A b).hom ▷ a) ⊗≫ ((B ⊗ b) ◁ e ≫ f ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [dualization_braiding_pairing_left]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ ((β_ A b).hom ▷ a) ⊗≫ (f ▷ (A ⊗ a) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((β_ B A).hom ▷ b ≫ (α_ A B b).hom ≫ A ◁ f) ▷ a ⊗≫ e := by
        rw [dualization_braiding_pairing_right]; monoidal
    _ = _ := by monoidal

/-- The comparison commutes with the braidings. -/
private lemma dualTensorHom_braiding (x y : C) [HasRightDual x] [HasRightDual y]
    [HasRightDual (x ⊗ y)] [HasRightDual (y ⊗ x)] :
    dualTensorHom x y ≫ ((β_ y x).hom)ᘁ = (β_ yᘁ xᘁ).hom ≫ dualTensorHom y x := by
  apply dualization_eval_ext (X := y ⊗ x)
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, dualTensorHom_eval, comp_whiskerRight, Category.assoc,
    dualTensorHom_eval]
  exact dualization_braiding_nested_pairing _ _

end

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Without a use of the braiding, dualization reverses the order of the factors: it is monoidal as
a functor to the dualizable objects with the reversed tensor product. -/
noncomputable def MonoidalCategory.dualizationMopCoreMonoidal :
    (dualization C ⋙ mopFunctor (dualizableObjects C).FullSubcategory).CoreMonoidal where
  εIso := (ObjectProperty.isoMk _ (rightDualIso exactPairingUnit
    (𝟙_ (dualizableObjects C).FullSubcategory).property.some.exact)).mop
  μIso X Y := (ObjectProperty.isoMk _ (rightDualIso
    (@ExactPairing.tensor _ _ _ _ _ _ _ X.unop.property.some.exact Y.unop.property.some.exact)
    (X.unop ⊗ Y.unop).property.some.exact)).mop
  μIso_hom_natural_left {X Y} f Z := by
    exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
    (@dualTensorHom_natural_left C _ _ X.unop.obj Y.unop.obj Z.unop.obj X.unop.property.some
      Y.unop.property.some Z.unop.property.some (X.unop ⊗ Z.unop).property.some
      (Y.unop ⊗ Z.unop).property.some f.unop.hom))
  μIso_hom_natural_right {X Y} Z f := by
    exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
    (@dualTensorHom_natural_right C _ _ Z.unop.obj X.unop.obj Y.unop.obj Z.unop.property.some
      X.unop.property.some Y.unop.property.some (Z.unop ⊗ X.unop).property.some
      (Z.unop ⊗ Y.unop).property.some f.unop.hom))
  associativity X Y Z := by
    exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
    (@dualTensorHom_assoc C _ _ X.unop.obj Y.unop.obj Z.unop.obj X.unop.property.some
      Y.unop.property.some Z.unop.property.some (X.unop ⊗ Y.unop).property.some
      (Y.unop ⊗ Z.unop).property.some ((X.unop ⊗ Y.unop) ⊗ Z.unop).property.some
      (X.unop ⊗ (Y.unop ⊗ Z.unop)).property.some))
  left_unitality X := by
    exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
    (@dualTensorHom_left_unitality C _ _ X.unop.obj X.unop.property.some
      (𝟙_ (dualizableObjects C).FullSubcategory).property.some
      (𝟙_ (dualizableObjects C).FullSubcategory ⊗ X.unop).property.some))
  right_unitality X := by
    exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
    (@dualTensorHom_right_unitality C _ _ X.unop.obj X.unop.property.some
      (𝟙_ (dualizableObjects C).FullSubcategory).property.some
      (X.unop ⊗ 𝟙_ (dualizableObjects C).FullSubcategory).property.some))

/-- The monoidal structure of dualization with values in the reversed tensor product.  This is no
instance, since the composite of `dualization_monoidal` with the monoidal functor `mopFunctor` is
another structure on the same functor. -/
@[instance_reducible]
noncomputable def MonoidalCategory.dualizationMop_monoidal :
    (dualization C ⋙ mopFunctor (dualizableObjects C).FullSubcategory).Monoidal :=
  (MonoidalCategory.dualizationMopCoreMonoidal C).toMonoidal

/-- Dualization is monoidal: the dual of `x ⊗ y` is `yᘁ ⊗ xᘁ`, which is `xᘁ ⊗ yᘁ` by the
braiding. -/
noncomputable instance MonoidalCategory.dualization_monoidal : (dualization C).Monoidal :=
  letI := MonoidalCategory.dualizationMop_monoidal C
  inferInstanceAs ((dualization C ⋙ mopFunctor (dualizableObjects C).FullSubcategory) ⋙
    unmopFunctor _).Monoidal

/-- **Dualization is a symmetric monoidal functor.** -/
noncomputable instance MonoidalCategory.dualization_braided : (dualization C).Braided :=
  letI : (dualization C ⋙ mopFunctor (dualizableObjects C).FullSubcategory).Braided :=
    { MonoidalCategory.dualizationMop_monoidal C with
      braided X Y := MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
        (@dualTensorHom_braiding C _ _ _ X.unop.obj Y.unop.obj X.unop.property.some
          Y.unop.property.some (X.unop ⊗ Y.unop).property.some
          (Y.unop ⊗ X.unop).property.some)) }
  inferInstanceAs ((dualization C ⋙ mopFunctor (dualizableObjects C).FullSubcategory) ⋙
    unmopFunctor _).Braided

/-- **Dualization is an involution**: every dualizable object is naturally isomorphic to its double
dual. -/
noncomputable def MonoidalCategory.dualizationInvolutionIso :
    (dualization C).rightOp ⋙ dualization C ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ (@rightDualIso _ _ _ ((dualization C).obj (op X)).obj _ _
      ((dualization C).obj (op X)).property.some.exact
      (@BraidedCategory.exactPairing_swap _ _ _ _ X.obj ((dualization C).obj (op X)).obj
        X.property.some.exact)))
    (fun {X Y} f => by
      apply ObjectProperty.hom_ext
      exact @dualization_dual_dual_natural C _ _ _ X.obj Y.obj X.property.some Y.property.some
        ((dualization C).obj (op X)).property.some ((dualization C).obj (op Y)).property.some
        f.hom)

end DualizationMonoidal

end CategoryTheory
