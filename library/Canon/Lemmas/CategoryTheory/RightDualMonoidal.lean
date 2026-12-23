/-
The right dual functor of a right rigid monoidal category is monoidal.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor

/-!
# The monoidal structure of the right dual functor

In a right rigid monoidal category `C` the right dual functor `X ↦ Xᘁ` is a functor from `C`
to `(Cᵒᵖ)ᴹᵒᵖ`: it reverses morphisms and the order of tensor products. This file makes it a
monoidal functor, with tensorator the isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` of Mathlib
(`CategoryTheory.rightDualTensorIso`) and unit the isomorphism between the chosen right dual
of the unit object and the unit object. It is the mirror of
`CategoryTheory.leftDualMonoidal`.

## Main definitions

* `CategoryTheory.rightDualUnitIso`: the isomorphism `𝟙ᘁ ≅ 𝟙`.
* `CategoryTheory.rightDualMonoidal`: the monoidal structure of `rightDualFunctor C`.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (C) in
/-- The isomorphism between the chosen right dual of the unit object and the unit object. -/
def rightDualUnitIso :
    @HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual _) ≅ 𝟙_ C :=
  rightDualIso (@HasRightDual.exact C _ _ _ (RightRigidCategory.rightDual _)) exactPairingUnit

/-- The isomorphism `𝟙ᘁ ≅ 𝟙` is the inverse of the comparison of the unit object with its
chosen right dual. -/
theorem rightDualUnitIso_inv : (rightDualUnitIso C).inv = (unitIsoRightDual (C := C)).hom :=
  rfl

/-- The isomorphism `(X ⊗ Z)ᘁ ≅ Zᘁ ⊗ Xᘁ` is natural in `X`. -/
theorem rightDualTensorIso_hom_natural_left {X Y : C} (f : X ⟶ Y) (Z : C) :
    (rightDualTensorIso Y Z).hom ≫ (Zᘁ : C) ◁ fᘁ = (f ▷ Z)ᘁ ≫ (rightDualTensorIso X Z).hom := by
  rw [← Iso.comp_inv_eq, Category.assoc,
    whiskerLeft_rightAdjointMate_comp_rightDualTensorIso_inv, Iso.hom_inv_id_assoc]

/-- The isomorphism `(Z ⊗ X)ᘁ ≅ Xᘁ ⊗ Zᘁ` is natural in `X`. -/
theorem rightDualTensorIso_hom_natural_right (Z : C) {X Y : C} (f : X ⟶ Y) :
    (rightDualTensorIso Z Y).hom ≫ fᘁ ▷ (Zᘁ : C) = (Z ◁ f)ᘁ ≫ (rightDualTensorIso Z X).hom := by
  rw [← Iso.comp_inv_eq, Category.assoc,
    rightAdjointMate_whiskerRight_comp_rightDualTensorIso_inv, Iso.hom_inv_id_assoc]

/-- The isomorphisms `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` are compatible with the associators. -/
theorem rightDualTensorIso_hom_associativity (X Y Z : C) :
    ((α_ X Y Z).hom)ᘁ ≫ (rightDualTensorIso (X ⊗ Y) Z).hom ≫
        (Zᘁ : C) ◁ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X (Y ⊗ Z)).hom ≫ (rightDualTensorIso Y Z).hom ▷ (Xᘁ : C) ≫
        (α_ (Zᘁ : C) (Yᘁ) (Xᘁ)).hom := by
  have h := rightDualTensorIso_inv_associativity X Y Z
  have hA : (((α_ X Y Z).hom)ᘁ ≫ (rightDualTensorIso (X ⊗ Y) Z).hom ≫
      (Zᘁ : C) ◁ (rightDualTensorIso X Y).hom) ≫
      ((Zᘁ : C) ◁ (rightDualTensorIso X Y).inv ≫ (rightDualTensorIso (X ⊗ Y) Z).inv ≫
        ((α_ X Y Z).inv)ᘁ) = 𝟙 _ := by
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc,
      ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  have hB : ((α_ (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)).inv ≫ (rightDualTensorIso Y Z).inv ▷ (Xᘁ : C) ≫
      (rightDualTensorIso X (Y ⊗ Z)).inv) ≫
      ((rightDualTensorIso X (Y ⊗ Z)).hom ≫ (rightDualTensorIso Y Z).hom ▷ (Xᘁ : C) ≫
        (α_ (Zᘁ : C) (Yᘁ) (Xᘁ)).hom) = 𝟙 _ := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id]
  rw [← Category.comp_id (((α_ X Y Z).hom)ᘁ ≫ _), ← hB, ← h, ← Category.assoc, hA,
    Category.id_comp]

/-- The isomorphisms `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` and `𝟙ᘁ ≅ 𝟙` are compatible with the left
unitor. -/
theorem rightDualTensorIso_hom_left_unitality (X : C) :
    letI : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual _
    (ρ_ (Xᘁ : C)).inv = ((λ_ X).hom)ᘁ ≫ (rightDualTensorIso (𝟙_ C) X).hom ≫
      (Xᘁ : C) ◁ (rightDualUnitIso C).hom := by
  have h := rightDualTensorIso_inv_left_unitality X
  rw [← rightDualUnitIso_inv] at h
  rw [← cancel_mono (ρ_ (Xᘁ : C)).hom, Iso.inv_hom_id, h]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc,
    ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]

/-- The isomorphisms `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` and `𝟙ᘁ ≅ 𝟙` are compatible with the right
unitor. -/
theorem rightDualTensorIso_hom_right_unitality (X : C) :
    letI : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual _
    (λ_ (Xᘁ : C)).inv = ((ρ_ X).hom)ᘁ ≫ (rightDualTensorIso X (𝟙_ C)).hom ≫
      (rightDualUnitIso C).hom ▷ (Xᘁ : C) := by
  have h := rightDualTensorIso_inv_right_unitality X
  rw [← rightDualUnitIso_inv] at h
  rw [← cancel_mono (λ_ (Xᘁ : C)).hom, Iso.inv_hom_id, h]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc,
    ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]

variable (C) in
/-- The right dual functor `C ⥤ (Cᵒᵖ)ᴹᵒᵖ` of a right rigid monoidal category is monoidal: its
tensorator is `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` and its unit is `𝟙ᘁ ≅ 𝟙`. -/
@[instance_reducible]
def rightDualMonoidal : (rightDualFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := (rightDualUnitIso C).op.mop
    μIso X Y := (rightDualTensorIso X Y).op.mop
    μIso_hom_natural_left f Z := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
      (rightDualTensorIso_hom_natural_left f Z))
    μIso_hom_natural_right Z f := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
      (rightDualTensorIso_hom_natural_right Z f))
    associativity X Y Z := by
      apply Quiver.Hom.unmop_inj; apply Quiver.Hom.unop_inj
      simpa only [rightDualFunctor, unmop_tensorObj, unop_tensorObj, op_tensorObj,
        Functor.mapIso_hom, Iso.op_hom, mopFunctor_map, unmop_comp, unmop_whiskerRight,
        Quiver.Hom.unmop_mop, unop_comp, Quiver.Hom.unop_op, unop_whiskerLeft, Category.assoc,
        unmop_hom_associator, unmop_whiskerLeft, unop_whiskerRight, unop_inv_associator] using
        rightDualTensorIso_hom_associativity X Y Z
    left_unitality X := by
      apply Quiver.Hom.unmop_inj; apply Quiver.Hom.unop_inj
      simpa only [rightDualFunctor, unmop_tensorObj, unmop_tensorUnit, unop_tensorObj,
        unop_tensorUnit, unmop_hom_leftUnitor, unop_hom_rightUnitor, op_tensorUnit,
        Functor.mapIso_hom, Iso.op_hom, mopFunctor_map, op_tensorObj, unmop_comp,
        unmop_whiskerRight, Quiver.Hom.unmop_mop, unop_comp, Quiver.Hom.unop_op, unop_whiskerLeft,
        Category.assoc] using rightDualTensorIso_hom_left_unitality X
    right_unitality X := by
      apply Quiver.Hom.unmop_inj; apply Quiver.Hom.unop_inj
      simpa only [rightDualFunctor, unmop_tensorObj, unmop_tensorUnit, unop_tensorObj,
        unop_tensorUnit, unmop_hom_rightUnitor, unop_hom_leftUnitor, op_tensorUnit,
        Functor.mapIso_hom, Iso.op_hom, mopFunctor_map, op_tensorObj, unmop_comp,
        unmop_whiskerLeft, Quiver.Hom.unmop_mop, unop_comp, Quiver.Hom.unop_op, unop_whiskerRight,
        Category.assoc] using rightDualTensorIso_hom_right_unitality X }

end CategoryTheory
