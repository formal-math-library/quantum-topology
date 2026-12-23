/-
The left dual functor of a left rigid monoidal category is monoidal.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor

/-!
# The monoidal structure of the left dual functor

In a left rigid monoidal category `C` the left dual functor `X ↦ ᘁX` is a functor from `C` to
`(Cᵒᵖ)ᴹᵒᵖ`: it reverses morphisms and the order of tensor products. This file makes it a
monoidal functor, with tensorator the isomorphism `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` of Mathlib
(`CategoryTheory.leftDualTensorIso`) and unit the isomorphism between the chosen left dual of
the unit object and the unit object.

The laws are proved by a calculus of mates. For exact pairings `(X₁, Y₁)` and `(X₂, Y₂)`, a
morphism `f : X₁ ⟶ X₂` and a morphism `g : Y₂ ⟶ Y₁` are mates when
`Y₂ ◁ f ≫ ε_ X₂ Y₂ = g ▷ X₁ ≫ ε_ X₁ Y₁` (`CategoryTheory.ExactPairing.AreMates`). A morphism
has at most one mate, mates compose and can be whiskered, the associators and the unitors
are mates of associators and unitors, and the comparison of two left duals of one object is
the mate of the identity.

## Main definitions

* `CategoryTheory.ExactPairing.AreMates`: the relation of being mates.
* `CategoryTheory.leftDualMonoidal`: the monoidal structure of `leftDualFunctor C`.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace ExactPairing

/-- For exact pairings `(X₁, Y₁)` and `(X₂, Y₂)`, a morphism `f : X₁ ⟶ X₂` between the left
partners and a morphism `g : Y₂ ⟶ Y₁` between the right partners are mates when the
evaluation of `(X₂, Y₂)` after `f` is the evaluation of `(X₁, Y₁)` after `g`. -/
def AreMates {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] (f : X₁ ⟶ X₂)
    (g : Y₂ ⟶ Y₁) : Prop :=
  Y₂ ◁ f ≫ ε_ X₂ Y₂ = g ▷ X₁ ≫ ε_ X₁ Y₁

namespace AreMates

variable {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
  [ExactPairing X₃ Y₃]

/-- A morphism between the right partners of two exact pairings has at most one mate. -/
theorem ext {f f' : X₁ ⟶ X₂} {g g' : Y₂ ⟶ Y₁} (h : AreMates f g) (h' : AreMates f' g')
    (hg : g = g') : f = f' := by
  subst hg
  have e := congrArg (tensorLeftHomEquiv X₁ X₂ Y₂ (𝟙_ C)) (h.trans h'.symm)
  have hf := @tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ X₁ Y₂ ⟨X₂⟩ f
  have hf' := @tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ X₁ Y₂ ⟨X₂⟩ f'
  exact (cancel_mono (ρ_ X₂).inv).1 (hf.symm.trans (e.trans hf'))

/-- Mates compose, in opposite orders. -/
theorem comp {f₁ : X₁ ⟶ X₂} {g₁ : Y₂ ⟶ Y₁} {f₂ : X₂ ⟶ X₃} {g₂ : Y₃ ⟶ Y₂}
    (h₁ : AreMates f₁ g₁) (h₂ : AreMates f₂ g₂) : AreMates (f₁ ≫ f₂) (g₂ ≫ g₁) := by
  unfold AreMates at h₁ h₂ ⊢
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂, whisker_exchange_assoc, h₁,
    comp_whiskerRight, Category.assoc]

/-- The inverses of two isomorphisms that are mates are mates. -/
theorem inv {f : X₁ ≅ X₂} {g : Y₂ ≅ Y₁} (h : AreMates f.hom g.hom) :
    AreMates f.inv g.inv := by
  unfold AreMates at h ⊢
  rw [← cancel_epi (g.hom ▷ X₂), ← comp_whiskerRight_assoc, g.hom_inv_id, id_whiskerRight,
    Category.id_comp, ← whisker_exchange_assoc, ← h, ← MonoidalCategory.whiskerLeft_comp_assoc,
    f.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Whiskering two mates on the right by an object and on the left by its partner gives
mates, for the tensor products of the pairings. -/
theorem whiskerRight {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁} (h : AreMates f g) :
    AreMates (X₁ := X₁ ⊗ X₃) (Y₁ := Y₃ ⊗ Y₁) (X₂ := X₂ ⊗ X₃) (Y₂ := Y₃ ⊗ Y₂) (f ▷ X₃)
      (Y₃ ◁ g) := by
  unfold AreMates at h ⊢
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ Y₃ ◁ ((Y₂ ◁ f ≫ ε_ X₂ Y₂) ▷ X₃) ⊗≫ ε_ X₃ Y₃ := by monoidal
    _ = _ := by rw [h]; monoidal

/-- Whiskering two mates on the left by an object and on the right by its partner gives
mates, for the tensor products of the pairings. -/
theorem whiskerLeft {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁} (h : AreMates f g) :
    AreMates (X₁ := X₃ ⊗ X₁) (Y₁ := Y₁ ⊗ Y₃) (X₂ := X₃ ⊗ X₂) (Y₂ := Y₂ ⊗ Y₃) (X₃ ◁ f)
      (g ▷ Y₃) := by
  unfold AreMates at h ⊢
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ Y₂ ◁ ((Y₃ ⊗ X₃) ◁ f ≫ ε_ X₃ Y₃ ▷ X₂) ⊗≫ ε_ X₂ Y₂ := by monoidal
    _ = 𝟙 _ ⊗≫ Y₂ ◁ (ε_ X₃ Y₃ ▷ X₁) ⊗≫ (Y₂ ◁ f ≫ ε_ X₂ Y₂) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Y₂ ◁ (ε_ X₃ Y₃ ▷ X₁) ≫ g ▷ (𝟙_ C ⊗ X₁)) ⊗≫ ε_ X₁ Y₁ := by
      rw [h]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end AreMates

variable {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
  [ExactPairing X₃ Y₃]

/-- The associators of the left partners and of the right partners of three exact pairings
are mates. -/
theorem areMates_associator :
    AreMates (X₁ := (X₁ ⊗ X₂) ⊗ X₃) (Y₁ := Y₃ ⊗ Y₂ ⊗ Y₁) (X₂ := X₁ ⊗ X₂ ⊗ X₃)
      (Y₂ := (Y₃ ⊗ Y₂) ⊗ Y₁) (α_ X₁ X₂ X₃).hom (α_ Y₃ Y₂ Y₁).hom := by
  unfold AreMates
  simp only [ExactPairing.tensor_evaluation]
  monoidal

/-- The left unitor of the left partner and the inverse of the right unitor of the right
partner of an exact pairing are mates. -/
theorem areMates_leftUnitor :
    AreMates (X₁ := 𝟙_ C ⊗ X₁) (Y₁ := Y₁ ⊗ 𝟙_ C) (λ_ X₁).hom (ρ_ Y₁).inv := by
  unfold AreMates
  have h : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  simp only [ExactPairing.tensor_evaluation, h]
  monoidal

/-- The right unitor of the left partner and the inverse of the left unitor of the right
partner of an exact pairing are mates. -/
theorem areMates_rightUnitor :
    AreMates (X₁ := X₁ ⊗ 𝟙_ C) (Y₁ := 𝟙_ C ⊗ Y₁) (ρ_ X₁).hom (λ_ Y₁).inv := by
  unfold AreMates
  have h : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  simp only [ExactPairing.tensor_evaluation, h]
  monoidal

/-- The left adjoint mate of a morphism, for chosen left duals, is its mate. -/
theorem areMates_leftAdjointMate {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    AreMates (ᘁf) f :=
  leftAdjointMate_comp_evaluation f

/-- The comparison of two left duals of an object is the mate of the identity. -/
theorem areMates_leftDualIso_hom {X X' Y : C} (p : ExactPairing X Y) (p' : ExactPairing X' Y) :
    AreMates (leftDualIso p p').hom (𝟙 Y) :=
  @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X'⟩ ⟨X⟩ (𝟙 Y)

/-- The inverse of the comparison of two left duals of an object is the mate of the
identity. -/
theorem areMates_leftDualIso_inv {X X' Y : C} (p : ExactPairing X Y) (p' : ExactPairing X' Y) :
    AreMates (leftDualIso p p').inv (𝟙 Y) :=
  @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X⟩ ⟨X'⟩ (𝟙 Y)

end ExactPairing

open ExactPairing

variable [LeftRigidCategory C]

/-- The isomorphism `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` is the mate of the identity of `X ⊗ Y`. -/
theorem areMates_leftDualTensorIso_hom (X Y : C) :
    AreMates (leftDualTensorIso X Y).hom (𝟙 (X ⊗ Y)) :=
  areMates_leftDualIso_hom _ _

/-- The isomorphism `ᘁY ⊗ ᘁX ≅ ᘁ(X ⊗ Y)` is the mate of the identity of `X ⊗ Y`. -/
theorem areMates_leftDualTensorIso_inv (X Y : C) :
    AreMates (leftDualTensorIso X Y).inv (𝟙 (X ⊗ Y)) :=
  areMates_leftDualIso_inv _ _

variable (C) in
/-- The isomorphism between the chosen left dual of the unit object and the unit object. -/
def leftDualUnitIso :
    @HasLeftDual.leftDual C _ _ (𝟙_ C) (LeftRigidCategory.leftDual _) ≅ 𝟙_ C :=
  leftDualIso (@HasLeftDual.exact C _ _ _ (LeftRigidCategory.leftDual _)) exactPairingUnit

/-- The isomorphism `ᘁ𝟙 ≅ 𝟙` is the mate of the identity of the unit object. -/
theorem areMates_leftDualUnitIso_hom :
    @AreMates C _ _ _ _ _ _ (@HasLeftDual.exact C _ _ _ (LeftRigidCategory.leftDual _))
      exactPairingUnit (leftDualUnitIso C).hom (𝟙 (𝟙_ C)) :=
  areMates_leftDualIso_hom _ _

/-- The isomorphism `𝟙 ≅ ᘁ𝟙` is the mate of the identity of the unit object. -/
theorem areMates_leftDualUnitIso_inv :
    @AreMates C _ _ _ _ _ _ exactPairingUnit
      (@HasLeftDual.exact C _ _ _ (LeftRigidCategory.leftDual _)) (leftDualUnitIso C).inv
      (𝟙 (𝟙_ C)) :=
  areMates_leftDualIso_inv _ _

/-- The isomorphism `ᘁ(X ⊗ Z) ≅ ᘁZ ⊗ ᘁX` is natural in `X`. -/
theorem leftDualTensorIso_hom_natural_left {X Y : C} (f : X ⟶ Y) (Z : C) :
    (leftDualTensorIso Y Z).hom ≫ (ᘁZ : C) ◁ (ᘁf) = (ᘁ(f ▷ Z)) ≫ (leftDualTensorIso X Z).hom :=
  ((areMates_leftDualTensorIso_hom Y Z).comp (areMates_leftAdjointMate f).whiskerLeft).ext
    ((areMates_leftAdjointMate (f ▷ Z)).comp (areMates_leftDualTensorIso_hom X Z))
    (by rw [Category.comp_id, Category.id_comp])

/-- The isomorphism `ᘁ(Z ⊗ X) ≅ ᘁX ⊗ ᘁZ` is natural in `X`. -/
theorem leftDualTensorIso_hom_natural_right (Z : C) {X Y : C} (f : X ⟶ Y) :
    (leftDualTensorIso Z Y).hom ≫ (ᘁf) ▷ (ᘁZ : C) = (ᘁ(Z ◁ f)) ≫ (leftDualTensorIso Z X).hom :=
  ((areMates_leftDualTensorIso_hom Z Y).comp (areMates_leftAdjointMate f).whiskerRight).ext
    ((areMates_leftAdjointMate (Z ◁ f)).comp (areMates_leftDualTensorIso_hom Z X))
    (by rw [Category.comp_id, Category.id_comp])

/-- The isomorphisms `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` are compatible with the associators. -/
theorem leftDualTensorIso_hom_associativity (X Y Z : C) :
    (ᘁ(α_ X Y Z).hom) ≫ (leftDualTensorIso (X ⊗ Y) Z).hom ≫
        (ᘁZ : C) ◁ (leftDualTensorIso X Y).hom =
      (leftDualTensorIso X (Y ⊗ Z)).hom ≫ (leftDualTensorIso Y Z).hom ▷ (ᘁX : C) ≫
        (α_ (ᘁZ : C) (ᘁY) (ᘁX)).hom :=
  ((areMates_leftAdjointMate (α_ X Y Z).hom).comp
      ((areMates_leftDualTensorIso_hom (X ⊗ Y) Z).comp
        (areMates_leftDualTensorIso_hom X Y).whiskerLeft)).ext
    ((areMates_leftDualTensorIso_hom X (Y ⊗ Z)).comp
      ((areMates_leftDualTensorIso_hom Y Z).whiskerRight.comp areMates_associator))
    (by simp only [id_whiskerRight, Category.comp_id, Category.id_comp,
      MonoidalCategory.whiskerLeft_id])

/-- The isomorphisms `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` and `ᘁ𝟙 ≅ 𝟙` are compatible with the left
unitor. -/
theorem leftDualTensorIso_hom_left_unitality (X : C) :
    letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
    (ρ_ (ᘁX : C)).inv = (ᘁ(λ_ X).hom) ≫ (leftDualTensorIso (𝟙_ C) X).hom ≫
      (ᘁX : C) ◁ (leftDualUnitIso C).hom :=
  letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
  (AreMates.inv (f := ρ_ (ᘁX : C)) (g := (λ_ X).symm) areMates_rightUnitor).ext
    ((areMates_leftAdjointMate (λ_ X).hom).comp
      ((areMates_leftDualTensorIso_hom (𝟙_ C) X).comp areMates_leftDualUnitIso_hom.whiskerLeft))
    (by simp only [Iso.symm_inv, id_whiskerRight, Category.comp_id, Category.id_comp])

/-- The isomorphisms `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` and `ᘁ𝟙 ≅ 𝟙` are compatible with the right
unitor. -/
theorem leftDualTensorIso_hom_right_unitality (X : C) :
    letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
    (λ_ (ᘁX : C)).inv = (ᘁ(ρ_ X).hom) ≫ (leftDualTensorIso X (𝟙_ C)).hom ≫
      (leftDualUnitIso C).hom ▷ (ᘁX : C) :=
  letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
  (AreMates.inv (f := λ_ (ᘁX : C)) (g := (ρ_ X).symm) areMates_leftUnitor).ext
    ((areMates_leftAdjointMate (ρ_ X).hom).comp
      ((areMates_leftDualTensorIso_hom X (𝟙_ C)).comp
        areMates_leftDualUnitIso_hom.whiskerRight))
    (by simp only [Iso.symm_inv, MonoidalCategory.whiskerLeft_id, Category.comp_id,
      Category.id_comp])

variable (C) in
/-- The left dual functor `C ⥤ (Cᵒᵖ)ᴹᵒᵖ` of a left rigid monoidal category is monoidal: its
tensorator is `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` and its unit is `ᘁ𝟙 ≅ 𝟙`. -/
@[instance_reducible]
def leftDualMonoidal : (leftDualFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := (leftDualUnitIso C).op.mop
    μIso X Y := (leftDualTensorIso X Y).op.mop
    μIso_hom_natural_left f Z := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
      (leftDualTensorIso_hom_natural_left f Z))
    μIso_hom_natural_right Z f := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
      (leftDualTensorIso_hom_natural_right Z f))
    associativity X Y Z := by
      apply Quiver.Hom.unmop_inj; apply Quiver.Hom.unop_inj
      simpa only [leftDualFunctor, unmop_tensorObj, unop_tensorObj, op_tensorObj,
        Functor.mapIso_hom, Iso.op_hom, mopFunctor_map, unmop_comp, unmop_whiskerRight,
        Quiver.Hom.unmop_mop, unop_comp, Quiver.Hom.unop_op, unop_whiskerLeft, Category.assoc,
        unmop_hom_associator, unmop_whiskerLeft, unop_whiskerRight, unop_inv_associator] using
        leftDualTensorIso_hom_associativity X Y Z
    left_unitality X := by
      apply Quiver.Hom.unmop_inj; apply Quiver.Hom.unop_inj
      simpa only [leftDualFunctor, unmop_tensorObj, unmop_tensorUnit, unop_tensorObj,
        unop_tensorUnit, unmop_hom_leftUnitor, unop_hom_rightUnitor, op_tensorUnit,
        Functor.mapIso_hom, Iso.op_hom, mopFunctor_map, op_tensorObj, unmop_comp,
        unmop_whiskerRight, Quiver.Hom.unmop_mop, unop_comp, Quiver.Hom.unop_op, unop_whiskerLeft,
        Category.assoc] using leftDualTensorIso_hom_left_unitality X
    right_unitality X := by
      apply Quiver.Hom.unmop_inj; apply Quiver.Hom.unop_inj
      simpa only [leftDualFunctor, unmop_tensorObj, unmop_tensorUnit, unop_tensorObj,
        unop_tensorUnit, unmop_hom_rightUnitor, unop_hom_leftUnitor, op_tensorUnit,
        Functor.mapIso_hom, Iso.op_hom, mopFunctor_map, op_tensorObj, unmop_comp,
        unmop_whiskerLeft, Quiver.Hom.unmop_mop, unop_comp, Quiver.Hom.unop_op, unop_whiskerRight,
        Category.assoc] using leftDualTensorIso_hom_right_unitality X }

end CategoryTheory
