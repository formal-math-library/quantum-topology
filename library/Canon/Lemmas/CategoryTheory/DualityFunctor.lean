import Canon.Lemmas.Pivotal.RigidDuals
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# The duality functor of a rigid monoidal category is a monoidal equivalence

For a right rigid monoidal category `C`, taking duals is a functor
`CategoryTheory.rightDualOpFunctor C : Cᵒᵖ ⥤ Cᴹᵒᵖ` from the opposite category to the category
with the reversed tensor product: `X ↦ Xᘁ`, `f ↦ fᘁ`.  This file shows that

* it is monoidal, with tensorator the inverse of Mathlib's comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` and
  unit the comparison of `𝟙_ C` with its chosen dual (`rightDualOpFunctorMonoidal`);
* it is fully faithful (`rightAdjointMate_injective`, `rightAdjointMate_surjective`), and an
  equivalence when `C` is braided (`rightDualOpFunctor_isEquivalence`);
* followed by the identity functor `Cᴹᵒᵖ ⥤ C` it is additive and `k`-linear when the tensor
  product of `C` is, for the linear structure `Linear.opLinear k C` of the opposite category
  (`rightDualOpFunctor_comp_unmopFunctor_linear`).

For a braided category the identity functor `Cᴹᵒᵖ ⥤ C` is monoidal through the braiding, so the
composite is a monoidal equivalence `Cᵒᵖ ⥤ C`.

All the coherence laws are equations between morphisms into a dual object `Zᘁ`.  Such a
morphism is determined by its composite with the evaluation `Zᘁ ⊗ Z ⟶ 𝟙_ C`, and the composites
are computed from two facts: the dual of a morphism slides through the evaluation, and the
tensorator turns the evaluation of `X ⊗ Y` into the nested evaluations of `X` and `Y`
(`rightDualTensorIso_inv_whiskerRight_evaluation`).
-/

namespace CategoryTheory

open Category MonoidalCategory MonoidalOpposite Opposite ExactPairing

universe w v u

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The comparison `Yᘁ ⊗ Xᘁ ⟶ (X ⊗ Y)ᘁ` turns the evaluation of `X ⊗ Y` into the nested
evaluations: first `X` against `Xᘁ` in the middle, then `Y` against `Yᘁ`. -/
theorem rightDualTensorIso_inv_whiskerRight_evaluation (X Y : C) :
    (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (X ⊗ Y)ᘁ =
      𝟙 _ ⊗≫ (Yᘁ : C) ◁ (ε_ X (Xᘁ : C) ▷ Y) ⊗≫ ε_ Y (Yᘁ : C) :=
  Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation
    (ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := Xᘁ) (Y₂ := Yᘁ)) HasRightDual.exact

/-- The comparison `Yᘁ ⊗ Xᘁ ⟶ (X ⊗ Y)ᘁ` is natural in `X`. -/
theorem whiskerLeft_rightAdjointMate_comp_rightDualTensorIso_inv {X X' : C} (f : X' ⟶ X)
    (Y : C) :
    (Yᘁ : C) ◁ fᘁ ≫ (rightDualTensorIso X' Y).inv = (rightDualTensorIso X Y).inv ≫ (f ▷ Y)ᘁ := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := X' ⊗ Y)
  rw [comp_whiskerRight, assoc, rightDualTensorIso_inv_whiskerRight_evaluation,
    comp_whiskerRight, assoc, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    rightDualTensorIso_inv_whiskerRight_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ ((fᘁ ▷ X' ≫ ε_ X' (X'ᘁ : C)) ▷ Y) ⊗≫ ε_ Y (Yᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ (((Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C)) ▷ Y) ⊗≫ ε_ Y (Yᘁ : C) := by
      rw [rightAdjointMate_comp_evaluation]
    _ = _ := by monoidal

/-- The comparison `Xᘁ ⊗ Yᘁ ⟶ (Y ⊗ X)ᘁ` is natural in `X`. -/
theorem rightAdjointMate_whiskerRight_comp_rightDualTensorIso_inv {X X' : C} (f : X' ⟶ X)
    (Y : C) :
    fᘁ ▷ (Yᘁ : C) ≫ (rightDualTensorIso Y X').inv = (rightDualTensorIso Y X).inv ≫ (Y ◁ f)ᘁ := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := Y ⊗ X')
  rw [comp_whiskerRight, assoc, rightDualTensorIso_inv_whiskerRight_evaluation,
    comp_whiskerRight, assoc, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    rightDualTensorIso_inv_whiskerRight_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (fᘁ ▷ (((Yᘁ : C) ⊗ Y) ⊗ X') ≫ (X'ᘁ : C) ◁ (ε_ Y (Yᘁ : C) ▷ X')) ⊗≫
        ε_ X' (X'ᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ◁ (ε_ Y (Yᘁ : C) ▷ X') ≫ fᘁ ▷ (𝟙_ C ⊗ X')) ⊗≫ ε_ X' (X'ᘁ : C) := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (ε_ Y (Yᘁ : C) ▷ X') ⊗≫ (fᘁ ▷ X' ≫ ε_ X' (X'ᘁ : C)) := by monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (ε_ Y (Yᘁ : C) ▷ X') ⊗≫ ((Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C)) := by
      rw [rightAdjointMate_comp_evaluation]
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (ε_ Y (Yᘁ : C) ▷ X' ≫ 𝟙_ C ◁ f) ⊗≫ ε_ X (Xᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (((Yᘁ : C) ⊗ Y) ◁ f ≫ ε_ Y (Yᘁ : C) ▷ X) ⊗≫ ε_ X (Xᘁ : C) := by
      rw [whisker_exchange]
    _ = _ := by monoidal

/-- The comparisons `Yᘁ ⊗ Xᘁ ⟶ (X ⊗ Y)ᘁ` are compatible with the associators: the hexagon of a
monoidal functor, read in `C`. -/
theorem rightDualTensorIso_inv_associativity (X Y Z : C) :
    (Zᘁ : C) ◁ (rightDualTensorIso X Y).inv ≫ (rightDualTensorIso (X ⊗ Y) Z).inv ≫
        ((α_ X Y Z).inv)ᘁ =
      (α_ (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)).inv ≫ (rightDualTensorIso Y Z).inv ▷ (Xᘁ : C) ≫
        (rightDualTensorIso X (Y ⊗ Z)).inv := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := X ⊗ (Y ⊗ Z))
  have hL : ((Zᘁ : C) ◁ (rightDualTensorIso X Y).inv ≫ (rightDualTensorIso (X ⊗ Y) Z).inv ≫
        ((α_ X Y Z).inv)ᘁ) ▷ (X ⊗ (Y ⊗ Z)) ≫ ε_ (X ⊗ (Y ⊗ Z)) (X ⊗ (Y ⊗ Z))ᘁ =
      ((Zᘁ : C) ⊗ ((Yᘁ : C) ⊗ (Xᘁ : C))) ◁ (α_ X Y Z).inv ≫ 𝟙 _ ⊗≫
        (Zᘁ : C) ◁ ((𝟙 (((Yᘁ : C) ⊗ (Xᘁ : C)) ⊗ (X ⊗ Y)) ⊗≫
          (Yᘁ : C) ◁ (ε_ X (Xᘁ : C) ▷ Y) ⊗≫ ε_ Y (Yᘁ : C)) ▷ Z) ⊗≫ ε_ Z (Zᘁ : C) := by
    rw [comp_whiskerRight, comp_whiskerRight, assoc, assoc, rightAdjointMate_comp_evaluation,
      ← whisker_exchange_assoc, rightDualTensorIso_inv_whiskerRight_evaluation,
      ← whisker_exchange_assoc, ← rightDualTensorIso_inv_whiskerRight_evaluation X Y]
    monoidal
  have hR : ((α_ (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)).inv ≫ (rightDualTensorIso Y Z).inv ▷ (Xᘁ : C) ≫
        (rightDualTensorIso X (Y ⊗ Z)).inv) ▷ (X ⊗ (Y ⊗ Z)) ≫
        ε_ (X ⊗ (Y ⊗ Z)) (X ⊗ (Y ⊗ Z))ᘁ =
      (α_ (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)).inv ▷ (X ⊗ (Y ⊗ Z)) ≫ 𝟙 _ ⊗≫
        ((Zᘁ : C) ⊗ (Yᘁ : C)) ◁ (ε_ X (Xᘁ : C) ▷ (Y ⊗ Z)) ⊗≫
        (𝟙 (((Zᘁ : C) ⊗ (Yᘁ : C)) ⊗ (Y ⊗ Z)) ⊗≫ (Zᘁ : C) ◁ (ε_ Y (Yᘁ : C) ▷ Z) ⊗≫
          ε_ Z (Zᘁ : C)) := by
    rw [comp_whiskerRight, comp_whiskerRight, assoc, assoc,
      rightDualTensorIso_inv_whiskerRight_evaluation,
      ← rightDualTensorIso_inv_whiskerRight_evaluation Y Z]
    congr 1
    calc
      _ = 𝟙 _ ⊗≫ ((rightDualTensorIso Y Z).inv ▷ (((Xᘁ : C) ⊗ X) ⊗ (Y ⊗ Z)) ≫
          ((Y ⊗ Z)ᘁ : C) ◁ (ε_ X (Xᘁ : C) ▷ (Y ⊗ Z))) ⊗≫ ε_ (Y ⊗ Z) ((Y ⊗ Z)ᘁ : C) := by
        monoidal
      _ = 𝟙 _ ⊗≫ (((Zᘁ : C) ⊗ (Yᘁ : C)) ◁ (ε_ X (Xᘁ : C) ▷ (Y ⊗ Z)) ≫
          (rightDualTensorIso Y Z).inv ▷ (𝟙_ C ⊗ (Y ⊗ Z))) ⊗≫
          ε_ (Y ⊗ Z) ((Y ⊗ Z)ᘁ : C) := by
        rw [whisker_exchange]
      _ = _ := by monoidal
  rw [hL, hR]
  monoidal

/-- The comparison of the unit object with its chosen right dual. -/
def unitIsoRightDual :
    𝟙_ C ≅ @HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)) :=
  rightDualIso exactPairingUnit
    (@HasRightDual.exact C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)))

/-- The comparison of the unit object with its chosen dual turns the evaluation of the unit
object into the unitor. -/
theorem unitIsoRightDual_hom_whiskerRight_evaluation :
    (unitIsoRightDual (C := C)).hom ▷ 𝟙_ C ≫
        @ExactPairing.evaluation C _ _ (𝟙_ C) _
          (@HasRightDual.exact C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))) =
      (ρ_ (𝟙_ C)).hom :=
  Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation exactPairingUnit
    (@HasRightDual.exact C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)))

/-- The comparisons of duals are compatible with the unitor on the side of the dual of the unit
object that is the left unit law of a monoidal functor, read in `C`. -/
theorem rightDualTensorIso_inv_left_unitality (X : C) :
    (ρ_ (Xᘁ : C)).hom =
      (Xᘁ : C) ◁ (unitIsoRightDual (C := C)).hom ≫
        (@rightDualTensorIso C _ _ (𝟙_ C) X (RightRigidCategory.rightDual (𝟙_ C)) _ _).inv ≫
        ((λ_ X).inv)ᘁ := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := X)
  rw [comp_whiskerRight, comp_whiskerRight, assoc, assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, rightDualTensorIso_inv_whiskerRight_evaluation,
    ← whisker_exchange_assoc]
  symm
  calc
    _ = ((Xᘁ : C) ⊗ 𝟙_ C) ◁ (λ_ X).inv ≫ 𝟙 _ ⊗≫
        (Xᘁ : C) ◁ (((unitIsoRightDual (C := C)).hom ▷ 𝟙_ C ≫ ε_ (𝟙_ C) _) ▷ X) ⊗≫
        ε_ X (Xᘁ : C) := by monoidal
    _ = ((Xᘁ : C) ⊗ 𝟙_ C) ◁ (λ_ X).inv ≫ 𝟙 _ ⊗≫ (Xᘁ : C) ◁ ((ρ_ (𝟙_ C)).hom ▷ X) ⊗≫
        ε_ X (Xᘁ : C) := by
      rw [unitIsoRightDual_hom_whiskerRight_evaluation]
    _ = _ := by monoidal

/-- The comparisons of duals are compatible with the unitor on the other side: the right unit
law of a monoidal functor, read in `C`. -/
theorem rightDualTensorIso_inv_right_unitality (X : C) :
    (λ_ (Xᘁ : C)).hom =
      (unitIsoRightDual (C := C)).hom ▷ (Xᘁ : C) ≫
        (@rightDualTensorIso C _ _ X (𝟙_ C) _ (RightRigidCategory.rightDual (𝟙_ C)) _).inv ≫
        ((ρ_ X).inv)ᘁ := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := X)
  rw [comp_whiskerRight, comp_whiskerRight, assoc, assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, rightDualTensorIso_inv_whiskerRight_evaluation,
    ← whisker_exchange_assoc]
  symm
  calc
    _ = (𝟙_ C ⊗ (Xᘁ : C)) ◁ (ρ_ X).inv ≫ 𝟙 _ ⊗≫
        ((unitIsoRightDual (C := C)).hom ▷ (((Xᘁ : C) ⊗ X) ⊗ 𝟙_ C) ≫
          (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))) ◁
            (ε_ X (Xᘁ : C) ▷ 𝟙_ C)) ⊗≫
        ε_ (𝟙_ C)
          (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))) := by
      monoidal
    _ = (𝟙_ C ⊗ (Xᘁ : C)) ◁ (ρ_ X).inv ≫ 𝟙 _ ⊗≫
        (𝟙_ C ◁ (ε_ X (Xᘁ : C) ▷ 𝟙_ C) ≫
          (unitIsoRightDual (C := C)).hom ▷ (𝟙_ C ⊗ 𝟙_ C)) ⊗≫
        ε_ (𝟙_ C)
          (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))) := by
      rw [whisker_exchange]
    _ = (𝟙_ C ⊗ (Xᘁ : C)) ◁ (ρ_ X).inv ≫ 𝟙 _ ⊗≫ 𝟙_ C ◁ (ε_ X (Xᘁ : C) ▷ 𝟙_ C) ⊗≫
        ((unitIsoRightDual (C := C)).hom ▷ 𝟙_ C ≫ ε_ (𝟙_ C)
          (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)))) := by
      monoidal
    _ = (𝟙_ C ⊗ (Xᘁ : C)) ◁ (ρ_ X).inv ≫ 𝟙 _ ⊗≫ 𝟙_ C ◁ (ε_ X (Xᘁ : C) ▷ 𝟙_ C) ⊗≫
        (ρ_ (𝟙_ C)).hom := by
      rw [unitIsoRightDual_hom_whiskerRight_evaluation]
    _ = _ := by monoidal

/-- Taking the dual morphism is injective. -/
theorem rightAdjointMate_injective {X Y : C} :
    Function.Injective (rightAdjointMate : (X ⟶ Y) → ((Yᘁ : C) ⟶ (Xᘁ : C))) := by
  intro f g h
  apply Pivotal.RigidDuals.eq_of_whiskerLeft_comp_evaluation_eq (B := (Yᘁ : C)) (B' := Y)
  rw [← rightAdjointMate_comp_evaluation, ← rightAdjointMate_comp_evaluation]
  exact congrArg (fun t => t ▷ X ≫ ε_ X (Xᘁ : C)) h

/-- Every morphism between dual objects is the dual of a morphism. -/
theorem rightAdjointMate_surjective {X Y : C} :
    Function.Surjective (rightAdjointMate : (X ⟶ Y) → ((Yᘁ : C) ⟶ (Xᘁ : C))) := by
  intro h
  refine ⟨𝟙 _ ⊗≫ η_ Y (Yᘁ : C) ▷ X ⊗≫ Y ◁ (h ▷ X ≫ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _, ?_⟩
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := X)
  rw [rightAdjointMate_comp_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ ((Yᘁ : C) ◁ η_ Y (Yᘁ : C)) ▷ X ⊗≫
        (((Yᘁ : C) ⊗ Y) ◁ (h ▷ X ≫ ε_ X (Xᘁ : C)) ≫ ε_ Y (Yᘁ : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((Yᘁ : C) ◁ η_ Y (Yᘁ : C)) ▷ X ⊗≫
        (ε_ Y (Yᘁ : C) ▷ ((Yᘁ : C) ⊗ X) ≫ 𝟙_ C ◁ (h ▷ X ≫ ε_ X (Xᘁ : C))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((Yᘁ : C) ◁ η_ Y (Yᘁ : C) ⊗≫ ε_ Y (Yᘁ : C) ▷ (Yᘁ : C)) ▷ X ⊗≫
        (h ▷ X ≫ ε_ X (Xᘁ : C)) := by
      monoidal
    _ = _ := by
      rw [coevaluation_evaluation'']
      monoidal

end Coherence

section Functor

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The duality functor of a right rigid monoidal category, from the opposite category to the
category with the reversed tensor product: `X ↦ Xᘁ` and `f ↦ fᘁ`. -/
def rightDualOpFunctor : Cᵒᵖ ⥤ Cᴹᵒᵖ where
  obj X := mop ((unop X)ᘁ)
  map f := (f.unopᘁ).mop
  map_id X := by simp [rightAdjointMate_id]
  map_comp f g := by simp [comp_rightAdjointMate]

/-- The monoidal structure of the duality functor, as tensorator and unit isomorphisms: the
inverse of the comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` and the comparison of `𝟙_ C` with its dual. -/
def rightDualOpFunctorCoreMonoidal : (rightDualOpFunctor C).CoreMonoidal where
  εIso := (unitIsoRightDual (C := C)).mop
  μIso X Y := (rightDualTensorIso (unop X) (unop Y)).symm.mop
  μIso_hom_natural_left f Z := Quiver.Hom.unmop_inj
    (whiskerLeft_rightAdjointMate_comp_rightDualTensorIso_inv f.unop (unop Z))
  μIso_hom_natural_right Z f := Quiver.Hom.unmop_inj
    (rightAdjointMate_whiskerRight_comp_rightDualTensorIso_inv f.unop (unop Z))
  associativity X Y Z := Quiver.Hom.unmop_inj
    (rightDualTensorIso_inv_associativity (unop X) (unop Y) (unop Z))
  left_unitality X := Quiver.Hom.unmop_inj (rightDualTensorIso_inv_left_unitality (unop X))
  right_unitality X := Quiver.Hom.unmop_inj (rightDualTensorIso_inv_right_unitality (unop X))

/-- The duality functor `Cᵒᵖ ⥤ Cᴹᵒᵖ` of a right rigid monoidal category is monoidal. -/
instance rightDualOpFunctorMonoidal : (rightDualOpFunctor C).Monoidal :=
  (rightDualOpFunctorCoreMonoidal C).toMonoidal

/-- The duality functor is faithful. -/
instance rightDualOpFunctor_faithful : (rightDualOpFunctor C).Faithful where
  map_injective h := Quiver.Hom.unop_inj (rightAdjointMate_injective (Quiver.Hom.mop_inj h))

/-- The duality functor is full. -/
instance rightDualOpFunctor_full : (rightDualOpFunctor C).Full where
  map_surjective h := by
    obtain ⟨f, hf⟩ := rightAdjointMate_surjective h.unmop
    exact ⟨f.op, Quiver.Hom.unmop_inj hf⟩

/-- In a braided right rigid category every object is a dual: `X` is a dual of `Xᘁ`. -/
instance rightDualOpFunctor_essSurj [BraidedCategory C] : (rightDualOpFunctor C).EssSurj where
  mem_essImage Y :=
    ⟨op ((unmop Y)ᘁ), ⟨(rightDualIso HasRightDual.exact
      (BraidedCategory.exactPairing_swap (unmop Y) ((unmop Y)ᘁ))).mop⟩⟩

/-- The duality functor of a braided right rigid category is an equivalence. -/
instance rightDualOpFunctor_isEquivalence [BraidedCategory C] :
    (rightDualOpFunctor C).IsEquivalence where

/-- The identity functor from the category with the reversed tensor product is faithful. -/
instance unmopFunctor_faithful : (unmopFunctor C).Faithful where
  map_injective h := Quiver.Hom.unmop_inj h

/-- The identity functor from the category with the reversed tensor product is full. -/
instance unmopFunctor_full : (unmopFunctor C).Full where
  map_surjective f := ⟨f.mop, rfl⟩

/-- The identity functor from the category with the reversed tensor product is essentially
surjective. -/
instance unmopFunctor_essSurj : (unmopFunctor C).EssSurj where
  mem_essImage X := ⟨mop X, ⟨Iso.refl _⟩⟩

end Functor

section Linear

/-- The linear structure of the opposite of a linear category: scalars act as in the
category. -/
@[reducible]
def Linear.opLinear (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] : Linear k Cᵒᵖ where
  homModule X Y := (opEquiv X Y).module k
  smul_comp _ _ _ r f g := Quiver.Hom.unop_inj (Linear.comp_smul _ _ _ g.unop r f.unop)
  comp_smul _ _ _ f r g := Quiver.Hom.unop_inj (Linear.smul_comp _ _ _ r g.unop f.unop)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C]

/-- Taking the dual morphism is additive. -/
theorem rightAdjointMate_add {X Y : C} (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp [rightAdjointMate, MonoidalPreadditive.whiskerLeft_add,
    MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp]

/-- The duality functor, as a functor `Cᵒᵖ ⥤ C`, is additive. -/
instance rightDualOpFunctor_comp_unmopFunctor_additive :
    (rightDualOpFunctor C ⋙ unmopFunctor C).Additive where
  map_add := rightAdjointMate_add _ _

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Taking the dual morphism commutes with scalar multiplication. -/
theorem rightAdjointMate_smul {X Y : C} (a : k) (f : X ⟶ Y) : (a • f)ᘁ = a • fᘁ := by
  simp [rightAdjointMate]

/-- The duality functor, as a functor `Cᵒᵖ ⥤ C`, is linear for the linear structure
`Linear.opLinear k C` of the opposite category. -/
theorem rightDualOpFunctor_comp_unmopFunctor_linear :
    @Functor.Linear k _ Cᵒᵖ C _ _ _ _ (Linear.opLinear k C) _
      (rightDualOpFunctor C ⋙ unmopFunctor C) :=
  @Functor.Linear.mk k _ Cᵒᵖ C _ _ _ _ (Linear.opLinear k C) _ _
    (fun f a => rightAdjointMate_smul k a f.unop)

end Linear

end CategoryTheory
