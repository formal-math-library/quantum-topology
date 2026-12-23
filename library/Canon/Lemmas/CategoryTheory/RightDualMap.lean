/-
A monoidal functor commutes with right duals, compatibly with tensor products and units.
-/
import Canon.Lemmas.CategoryTheory.DoubleDualIso
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CategoryTheory.RightDualMonoidal

/-!
# The image of a right dual

A monoidal functor `F` carries a right dual `Xᘁ` of `X` to a right dual of `F X`, so there is an
isomorphism `(F X)ᘁ ≅ F (Xᘁ)` (`CategoryTheory.Functor.Monoidal.rightDualMapIso`). It is natural
and compatible with the isomorphisms `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` and `𝟙ᘁ ≅ 𝟙`: both sides are mates of
the same morphism.

* `CategoryTheory.ExactPairing.AreMates.map`: a monoidal functor carries mates to mates.
* `CategoryTheory.Functor.Monoidal.rightDualMapIso`, with
  `rightDualMapIso_hom_naturality`, `rightDualMapIso_hom_tensor`, `rightDualMapIso_hom_unit`.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory ExactPairing

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor carries mates to mates, for the images of the pairings. -/
theorem ExactPairing.AreMates.map {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁} (h : AreMates f g) :
    @AreMates D _ _ (F.obj X₁) (F.obj Y₁) (F.obj X₂) (F.obj Y₂)
      (Functor.Monoidal.mapExactPairing F X₁ Y₁) (Functor.Monoidal.mapExactPairing F X₂ Y₂)
      (F.map f) (F.map g) := by
  change F.obj Y₂ ◁ F.map f ≫ μ F Y₂ X₂ ≫ F.map (ε_ X₂ Y₂) ≫ η F =
    F.map g ▷ F.obj X₁ ≫ μ F Y₁ X₁ ≫ F.map (ε_ X₁ Y₁) ≫ η F
  rw [μ_natural_right_assoc, μ_natural_left_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc, h]

namespace Functor.Monoidal

/-- The tensorator is a mate of the inverse tensorator, from the tensor product of the images of
two pairings to the image of their tensor product. -/
theorem areMates_μ {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    letI := mapExactPairing F X₁ Y₁
    letI := mapExactPairing F X₂ Y₂
    @AreMates D _ _ (F.obj X₁ ⊗ F.obj X₂) (F.obj Y₂ ⊗ F.obj Y₁) (F.obj (X₁ ⊗ X₂))
      (F.obj (Y₂ ⊗ Y₁)) ExactPairing.tensor (mapExactPairing F (X₁ ⊗ X₂) (Y₂ ⊗ Y₁))
      (μ F X₁ X₂) (δ F Y₂ Y₁) := by
  let _ := mapExactPairing F X₁ Y₁
  let _ := mapExactPairing F X₂ Y₂
  have h₁ : ε_ (F.obj X₁) (F.obj Y₁) = μ F Y₁ X₁ ≫ F.map (ε_ X₁ Y₁) ≫ η F := rfl
  have h₂ : ε_ (F.obj X₂) (F.obj Y₂) = μ F Y₂ X₂ ≫ F.map (ε_ X₂ Y₂) ≫ η F := rfl
  change F.obj (Y₂ ⊗ Y₁) ◁ μ F X₁ X₂ ≫ μ F (Y₂ ⊗ Y₁) (X₁ ⊗ X₂) ≫
      F.map (ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) ≫ η F =
    δ F Y₂ Y₁ ▷ (F.obj X₁ ⊗ F.obj X₂) ≫ ε_ (F.obj X₁ ⊗ F.obj X₂) (F.obj Y₂ ⊗ F.obj Y₁)
  have e : ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫
      Y₂ ◁ ((α_ Y₁ X₁ X₂).inv ≫ ε_ X₁ Y₁ ▷ X₂ ≫ (λ_ X₂).hom) ≫ ε_ X₂ Y₂ := by
    rw [ExactPairing.tensor_evaluation]; monoidal
  have e' : ε_ (F.obj X₁ ⊗ F.obj X₂) (F.obj Y₂ ⊗ F.obj Y₁) =
      (α_ (F.obj Y₂) (F.obj Y₁) (F.obj X₁ ⊗ F.obj X₂)).hom ≫
        F.obj Y₂ ◁ ((α_ (F.obj Y₁) (F.obj X₁) (F.obj X₂)).inv ≫
          ε_ (F.obj X₁) (F.obj Y₁) ▷ F.obj X₂ ≫ (λ_ (F.obj X₂)).hom) ≫
        ε_ (F.obj X₂) (F.obj Y₂) := by
    rw [ExactPairing.tensor_evaluation]; monoidal
  rw [← cancel_epi (μ F Y₂ Y₁ ▷ (F.obj X₁ ⊗ F.obj X₂)), ← comp_whiskerRight_assoc,
    Functor.Monoidal.μ_δ, id_whiskerRight, Category.id_comp, e', e, h₁, h₂]
  simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [← whisker_exchange_assoc, Functor.LaxMonoidal.associativity_assoc,
    associator_naturality_right_assoc, ← μ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, Functor.LaxMonoidal.associativity_inv]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc (F.obj Y₂) (μ F _ _),
    ← μ_natural_left, MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← μ_natural_right_assoc, Functor.LaxMonoidal.left_unitality F X₂,
    ← MonoidalCategory.whiskerLeft_comp_assoc (F.obj Y₂) (η F ▷ _), ← comp_whiskerRight_assoc,
    Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- The unit comparison is a mate of its inverse. -/
theorem areMates_ε :
    @AreMates D _ _ (𝟙_ D) (𝟙_ D) (F.obj (𝟙_ C)) (F.obj (𝟙_ C)) exactPairingUnit
      (@mapExactPairing C _ _ D _ _ F _ (𝟙_ C) (𝟙_ C) exactPairingUnit) (ε F) (η F) := by
  change F.obj (𝟙_ C) ◁ ε F ≫ μ F _ _ ≫ F.map (ρ_ (𝟙_ C)).hom ≫ η F =
    η F ▷ 𝟙_ D ≫ (ρ_ (𝟙_ D)).hom
  simp

variable [RightRigidCategory C] [RightRigidCategory D]

/-- The isomorphism `(F X)ᘁ ≅ F (Xᘁ)`: both are right duals of `F X`. -/
def rightDualMapIso (X : C) :
    @HasRightDual.rightDual D _ _ (F.obj X) (RightRigidCategory.rightDual _) ≅
      F.obj (@HasRightDual.rightDual C _ _ X (RightRigidCategory.rightDual X)) :=
  letI := RightRigidCategory.rightDual X
  rightDualIso (@HasRightDual.exact D _ _ (F.obj X) (RightRigidCategory.rightDual _))
    (mapExactPairing F X Xᘁ)

attribute [local instance 1100] RightRigidCategory.rightDual

/-- The isomorphism `(F X)ᘁ ≅ F (Xᘁ)` is the mate of the identity. -/
theorem areMates_rightDualMapIso_hom (X : C) :
    letI := mapExactPairing F X Xᘁ
    AreMates (X₁ := F.obj X) (Y₁ := F.obj Xᘁ) (X₂ := F.obj X) (Y₂ := ((F.obj X)ᘁ : D))
      (𝟙 (F.obj X)) (rightDualMapIso F X).hom :=
  areMates_rightDualIso_hom _ _

/-- The isomorphism `(F X)ᘁ ≅ F (Xᘁ)` is natural in `X`. -/
theorem rightDualMapIso_hom_naturality {X Y : C} (f : X ⟶ Y) :
    (F.map f)ᘁ ≫ (rightDualMapIso F X).hom = (rightDualMapIso F Y).hom ≫ F.map (fᘁ) := by
  let _ := mapExactPairing F X Xᘁ
  let _ := mapExactPairing F Y Yᘁ
  exact ((areMates_rightDualMapIso_hom F X).comp (areMates_rightAdjointMate (F.map f))).ext_right
    (((areMates_rightAdjointMate f).map F).comp (areMates_rightDualMapIso_hom F Y)) (by simp)

/-- The isomorphism `(F X)ᘁ ≅ F (Xᘁ)` is compatible with the tensorators. -/
theorem rightDualMapIso_hom_tensor (X Y : C) :
    (rightDualTensorIso (F.obj X) (F.obj Y)).inv ≫ (δ F X Y)ᘁ ≫
        (rightDualMapIso F (X ⊗ Y)).hom =
      ((rightDualMapIso F Y).hom ⊗ₘ (rightDualMapIso F X).hom) ≫ μ F Yᘁ Xᘁ ≫
        F.map (rightDualTensorIso X Y).inv := by
  let _ := mapExactPairing F X Xᘁ
  let _ := mapExactPairing F Y Yᘁ
  let _ := mapExactPairing F (X ⊗ Y) (X ⊗ Y)ᘁ
  let p := mapExactPairing F (X ⊗ Y) (Yᘁ ⊗ Xᘁ)
  have hd : AreMates (δ F X Y) (μ F Yᘁ Xᘁ) :=
    AreMates.inv (f := μIso F X Y) (g := (μIso F Yᘁ Xᘁ).symm) (areMates_μ F)
  have ht : AreMates (𝟙 (X ⊗ Y)) (rightDualTensorIso X Y).inv :=
    areMates_rightDualIso_hom ExactPairing.tensor HasRightDual.exact
  have hT : AreMates (𝟙 (F.obj X ⊗ F.obj Y)) (rightDualTensorIso (F.obj X) (F.obj Y)).inv :=
    areMates_rightDualIso_hom ExactPairing.tensor HasRightDual.exact
  have hθ := (areMates_rightDualMapIso_hom F X).whiskerRight (X₃ := F.obj Y)
    (Y₃ := ((F.obj Y)ᘁ : D))
  have hθ' := (areMates_rightDualMapIso_hom F Y).whiskerLeft (X₃ := F.obj X) (Y₃ := F.obj Xᘁ)
  rw [tensorHom_def']
  exact (Category.assoc _ _ _).symm.trans (((areMates_rightDualMapIso_hom F (X ⊗ Y)).comp
    ((areMates_rightAdjointMate (δ F X Y)).comp hT)).ext_right
      (((ht.map F).comp hd).comp (hθ'.comp hθ)) (by simp))

/-- The isomorphism `(F X)ᘁ ≅ F (Xᘁ)` is compatible with the units. -/
theorem rightDualMapIso_hom_unit :
    (rightDualUnitIso D).inv ≫ (η F)ᘁ ≫ (rightDualMapIso F (𝟙_ C)).hom =
      ε F ≫ F.map (rightDualUnitIso C).inv := by
  let _ := mapExactPairing F (𝟙_ C) (𝟙_ C)ᘁ
  let p := @mapExactPairing C _ _ D _ _ F _ (𝟙_ C) (𝟙_ C) exactPairingUnit
  have he : AreMates (η F) (ε F) :=
    AreMates.inv (f := εIso F) (g := (εIso F).symm) (areMates_ε F)
  have hu : @AreMates C _ _ _ _ _ _ (@HasRightDual.exact C _ _ (𝟙_ C) _) exactPairingUnit
      (𝟙 (𝟙_ C)) (rightDualUnitIso C).inv :=
    areMates_rightDualIso_hom exactPairingUnit _
  have hU : @AreMates D _ _ _ _ _ _ (@HasRightDual.exact D _ _ (𝟙_ D) _) exactPairingUnit
      (𝟙 (𝟙_ D)) (rightDualUnitIso D).inv :=
    areMates_rightDualIso_hom exactPairingUnit _
  exact (Category.assoc _ _ _).symm.trans (((areMates_rightDualMapIso_hom F (𝟙_ C)).comp
    ((areMates_rightAdjointMate (η F)).comp hU)).ext_right ((hu.map F).comp he)
      (by simp))

end Functor.Monoidal

end CategoryTheory
