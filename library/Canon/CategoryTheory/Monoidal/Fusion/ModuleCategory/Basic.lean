import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.CategoryTheory.Monoidal.Fusion.GroupAction
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory
import Canon.CategoryTheory.Monoidal.Center.Unitary


universe w v₁ u₁ v₂ u₂ v₃ u₃ u

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Limits

namespace MonoidalCategory


section DualFunctorMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

namespace ExactPairingMate

theorem tensorLeftHomEquiv_whiskerLeft_comp_ev {A X Y : C} [ExactPairing X Y] (f : A ⟶ X) :
    tensorLeftHomEquiv A X Y (𝟙_ C) (Y ◁ f ≫ ε_ X Y) = f ≫ (ρ_ X).inv :=
  calc
    _ = 𝟙 _ ⊗≫ (η_ X Y ▷ A ≫ (X ⊗ Y) ◁ f) ⊗≫ X ◁ ε_ X Y := by
      dsimp [tensorLeftHomEquiv]; monoidal
    _ = f ⊗≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

theorem ext {A X Y : C} [ExactPairing X Y] {f g : A ⟶ X}
    (h : Y ◁ f ≫ ε_ X Y = Y ◁ g ≫ ε_ X Y) : f = g := by
  have := congrArg (tensorLeftHomEquiv A X Y (𝟙_ C)) h
  rw [tensorLeftHomEquiv_whiskerLeft_comp_ev, tensorLeftHomEquiv_whiskerLeft_comp_ev] at this
  exact (cancel_mono _).1 this

theorem whiskerRight {X₁ Y₁ X₁' Y₁' X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₁' Y₁']
    [ExactPairing X₂ Y₂] {f : X₁ ⟶ X₁'} {g : Y₁' ⟶ Y₁}
    (h : Y₁' ◁ f ≫ ε_ X₁' Y₁' = g ▷ X₁ ≫ ε_ X₁ Y₁) :
    (Y₂ ⊗ Y₁') ◁ (f ▷ X₂) ≫ ε_ (X₁' ⊗ X₂) (Y₂ ⊗ Y₁') =
      (Y₂ ◁ g) ▷ (X₁ ⊗ X₂) ≫ ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) := by
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ Y₂ ◁ ((Y₁' ◁ f ≫ ε_ X₁' Y₁') ▷ X₂) ⊗≫ ε_ X₂ Y₂ := by monoidal
    _ = _ := by rw [h]; monoidal

theorem whiskerLeft {X₁ Y₁ X₂ Y₂ X₂' Y₂' : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    [ExactPairing X₂' Y₂'] {f : X₂ ⟶ X₂'} {g : Y₂' ⟶ Y₂}
    (h : Y₂' ◁ f ≫ ε_ X₂' Y₂' = g ▷ X₂ ≫ ε_ X₂ Y₂) :
    (Y₂' ⊗ Y₁) ◁ (X₁ ◁ f) ≫ ε_ (X₁ ⊗ X₂') (Y₂' ⊗ Y₁) =
      (g ▷ Y₁) ▷ (X₁ ⊗ X₂) ≫ ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) := by
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ Y₂' ◁ ((Y₁ ⊗ X₁) ◁ f ≫ ε_ X₁ Y₁ ▷ X₂') ⊗≫ ε_ X₂' Y₂' := by monoidal
    _ = 𝟙 _ ⊗≫ Y₂' ◁ (ε_ X₁ Y₁ ▷ X₂) ⊗≫ (Y₂' ◁ f ≫ ε_ X₂' Y₂') := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Y₂' ◁ (ε_ X₁ Y₁ ▷ X₂) ≫ g ▷ (𝟙_ C ⊗ X₂)) ⊗≫ ε_ X₂ Y₂ := by
      rw [h]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem assoc {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    [ExactPairing X₃ Y₃] :
    ((Y₃ ⊗ Y₂) ⊗ Y₁) ◁ (α_ X₁ X₂ X₃).hom ≫ ε_ (X₁ ⊗ X₂ ⊗ X₃) ((Y₃ ⊗ Y₂) ⊗ Y₁) =
      (α_ Y₃ Y₂ Y₁).hom ▷ ((X₁ ⊗ X₂) ⊗ X₃) ≫ ε_ ((X₁ ⊗ X₂) ⊗ X₃) (Y₃ ⊗ Y₂ ⊗ Y₁) := by
  simp only [ExactPairing.tensor_evaluation]; monoidal

theorem unit_evaluation : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl

theorem leftUnitor {X Y : C} [ExactPairing X Y] :
    Y ◁ (λ_ X).hom ≫ ε_ X Y = (ρ_ Y).inv ▷ (𝟙_ C ⊗ X) ≫ ε_ (𝟙_ C ⊗ X) (Y ⊗ 𝟙_ C) := by
  simp only [ExactPairing.tensor_evaluation, unit_evaluation]
  monoidal

theorem rightUnitor {X Y : C} [ExactPairing X Y] :
    Y ◁ (ρ_ X).hom ≫ ε_ X Y = (λ_ Y).inv ▷ (X ⊗ 𝟙_ C) ≫ ε_ (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y) := by
  simp only [ExactPairing.tensor_evaluation, unit_evaluation]
  monoidal

theorem comp {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    [ExactPairing X₃ Y₃] {f₁ : X₁ ⟶ X₂} {g₁ : Y₂ ⟶ Y₁} {f₂ : X₂ ⟶ X₃} {g₂ : Y₃ ⟶ Y₂}
    (h₁ : Y₂ ◁ f₁ ≫ ε_ X₂ Y₂ = g₁ ▷ X₁ ≫ ε_ X₁ Y₁)
    (h₂ : Y₃ ◁ f₂ ≫ ε_ X₃ Y₃ = g₂ ▷ X₂ ≫ ε_ X₂ Y₂) :
    Y₃ ◁ (f₁ ≫ f₂) ≫ ε_ X₃ Y₃ = (g₂ ≫ g₁) ▷ X₁ ≫ ε_ X₁ Y₁ := by
  rw [whiskerLeft_comp, Category.assoc, h₂, whisker_exchange_assoc, h₁, comp_whiskerRight,
    Category.assoc]

theorem inv {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] {f : X₁ ≅ X₂}
    {g : Y₂ ≅ Y₁} (h : Y₂ ◁ f.hom ≫ ε_ X₂ Y₂ = g.hom ▷ X₁ ≫ ε_ X₁ Y₁) :
    Y₁ ◁ f.inv ≫ ε_ X₁ Y₁ = g.inv ▷ X₂ ≫ ε_ X₂ Y₂ := by
  calc _ = Y₁ ◁ f.inv ≫ g.inv ▷ X₁ ≫ g.hom ▷ X₁ ≫ ε_ X₁ Y₁ := by
        rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    _ = g.inv ▷ X₂ ≫ Y₂ ◁ f.inv ≫ Y₂ ◁ f.hom ≫ ε_ X₂ Y₂ := by
        rw [h, whisker_exchange_assoc]
    _ = _ := by rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

theorem leftDualIso_hom {X₁ X₂ Y : C} [p₁ : ExactPairing X₁ Y] [p₂ : ExactPairing X₂ Y] :
    Y ◁ (leftDualIso p₁ p₂).hom ≫ ε_ X₂ Y = 𝟙 Y ▷ X₁ ≫ ε_ X₁ Y :=
  @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 Y)

theorem ext_of {X₁ Y₁ X Y : C} [ExactPairing X₁ Y₁] [ExactPairing X Y] {f f' : X₁ ⟶ X}
    {g g' : Y ⟶ Y₁} (h : Y ◁ f ≫ ε_ X Y = g ▷ X₁ ≫ ε_ X₁ Y₁)
    (h' : Y ◁ f' ≫ ε_ X Y = g' ▷ X₁ ≫ ε_ X₁ Y₁) (hg : g = g') : f = f' :=
  ext (h.trans (hg ▸ h'.symm))

theorem leftDualTensorIso_hom [LeftRigidCategory C] (X Y : C) :
    (X ⊗ Y) ◁ (leftDualTensorIso X Y).hom ≫ ε_ ((ᘁY) ⊗ (ᘁX)) (X ⊗ Y) =
      𝟙 (X ⊗ Y) ▷ (ᘁ(X ⊗ Y)) ≫ ε_ (ᘁ(X ⊗ Y)) (X ⊗ Y) :=
  leftDualIso_hom

variable [LeftRigidCategory C]

theorem leftDualFunctor_natLeft {X Y : C} (f : X ⟶ Y) (X' : C) :
    (leftDualTensorIso Y X').hom ≫ (ᘁX') ◁ (ᘁf) = (ᘁ(f ▷ X')) ≫ (leftDualTensorIso X X').hom :=
  ext_of (comp (leftDualTensorIso_hom Y X')
      (whiskerLeft (leftAdjointMate_comp_evaluation f)))
    (comp (leftAdjointMate_comp_evaluation (f ▷ X')) (leftDualTensorIso_hom X X'))
    (by simp only [Category.comp_id, Category.id_comp])

theorem leftDualFunctor_natRight (X' : C) {X Y : C} (f : X ⟶ Y) :
    (leftDualTensorIso X' Y).hom ≫ (ᘁf) ▷ (ᘁX') = (ᘁ(X' ◁ f)) ≫ (leftDualTensorIso X' X).hom :=
  ext_of (comp (leftDualTensorIso_hom X' Y)
      (whiskerRight (leftAdjointMate_comp_evaluation f)))
    (comp (leftAdjointMate_comp_evaluation (X' ◁ f)) (leftDualTensorIso_hom X' X))
    (by simp only [Category.comp_id, Category.id_comp])

theorem leftDualFunctor_assoc (X Y Z : C) :
    (ᘁ(α_ X Y Z).hom) ≫ (leftDualTensorIso (X ⊗ Y) Z).hom ≫ (ᘁZ) ◁ (leftDualTensorIso X Y).hom =
      (leftDualTensorIso X (Y ⊗ Z)).hom ≫ (leftDualTensorIso Y Z).hom ▷ (ᘁX) ≫
        (α_ (ᘁZ) (ᘁY) (ᘁX)).hom :=
  ext_of (comp (leftAdjointMate_comp_evaluation (α_ X Y Z).hom)
      (comp (leftDualTensorIso_hom (X ⊗ Y) Z)
        (whiskerLeft (leftDualTensorIso_hom X Y))))
    (comp (leftDualTensorIso_hom X (Y ⊗ Z))
      (comp (whiskerRight (leftDualTensorIso_hom Y Z)) assoc))
    (by simp only [id_whiskerRight, Category.comp_id, Category.id_comp, whiskerLeft_id])

theorem leftDualFunctor_leftUnitality (X : C) :
    letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
    (ρ_ (ᘁX)).inv = (ᘁ(λ_ X).hom) ≫ (leftDualTensorIso (𝟙_ C) X).hom ≫
      (ᘁX) ◁ (leftDualIso HasLeftDual.exact exactPairingUnit).hom :=
  ext_of (inv (f := ρ_ (HasLeftDual.leftDual X)) (g := (λ_ X).symm) rightUnitor)
    (comp (leftAdjointMate_comp_evaluation (λ_ X).hom)
      (comp (leftDualTensorIso_hom (𝟙_ C) X)
        (whiskerLeft leftDualIso_hom)))
    (by simp only [Iso.symm_inv, id_whiskerRight, Category.comp_id, Category.id_comp])

theorem leftDualFunctor_rightUnitality (X : C) :
    letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
    (λ_ (ᘁX)).inv = (ᘁ(ρ_ X).hom) ≫ (leftDualTensorIso X (𝟙_ C)).hom ≫
      (leftDualIso HasLeftDual.exact exactPairingUnit).hom ▷ (ᘁX) :=
  ext_of (inv (f := λ_ (HasLeftDual.leftDual X)) (g := (ρ_ X).symm) leftUnitor)
    (comp (leftAdjointMate_comp_evaluation (ρ_ X).hom)
      (comp (leftDualTensorIso_hom X (𝟙_ C))
        (whiskerRight leftDualIso_hom)))
    (by simp only [Iso.symm_inv, whiskerLeft_id, Category.comp_id, Category.id_comp])

end ExactPairingMate

end DualFunctorMonoidal

section Dual

attribute [local instance] endofunctorMonoidalCategory

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]

@[instance_reducible]
def MonoidalRightAction.leftActionOnOppositeOfRightDual [RightRigidCategory C]
    [(rightDualFunctor C).Monoidal] [MonoidalRightAction C M]
    (_hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop) :
    MonoidalLeftAction C Mᵒᵖ :=
  letI := MonoidalRightAction.oppositeRightAction (C := C) (D := M)
  letI := MonoidalLeftAction.monoidalOppositeLeftAction (C := Cᵒᵖ) (D := Mᵒᵖ)
  actionOfMonoidalFunctorToEndofunctorMop (rightDualFunctor C ⋙ curriedActionMop (Cᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

@[instance_reducible]
def MonoidalLeftAction.rightActionOnOppositeOfLeftDual [LeftRigidCategory C]
    [(leftDualFunctor C).Monoidal] [MonoidalLeftAction C M]
    (_hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (leftDualFunctor C) X Y = (leftDualTensorIso X Y).hom.op.mop) :
    MonoidalRightAction C Mᵒᵖ :=
  letI := MonoidalLeftAction.oppositeLeftAction (C := C) (D := M)
  letI := MonoidalRightAction.monoidalOppositeRightAction (C := Cᵒᵖ) (D := Mᵒᵖ)
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (leftDualFunctor C ⋙ MonoidalRightAction.curriedAction (Cᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

@[instance_reducible]
def leftDualFunctorMonoidal [LeftRigidCategory C] : (leftDualFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := (@leftDualIso C _ _ _ _ _ (@HasLeftDual.exact C _ _ _ (LeftRigidCategory.leftDual _))
      exactPairingUnit).op.mop
    μIso X Y := (leftDualTensorIso X Y).op.mop
    μIso_hom_natural_left f X' := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
      (ExactPairingMate.leftDualFunctor_natLeft f X'))
    μIso_hom_natural_right X' f := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
      (ExactPairingMate.leftDualFunctor_natRight X' f))
    associativity X Y Z := by
      apply Quiver.Hom.unmop_inj; apply Quiver.Hom.unop_inj
      simpa only [leftDualFunctor, unmop_tensorObj, unop_tensorObj, op_tensorObj,
        Functor.mapIso_hom, Iso.op_hom, mopFunctor_map, unmop_comp, unmop_whiskerRight,
        Quiver.Hom.unmop_mop, unop_comp, Quiver.Hom.unop_op, unop_whiskerLeft, Category.assoc,
        unmop_hom_associator, unmop_whiskerLeft, unop_whiskerRight, unop_inv_associator] using
        ExactPairingMate.leftDualFunctor_assoc X Y Z
    left_unitality X := by
      apply Quiver.Hom.unmop_inj; apply Quiver.Hom.unop_inj
      simpa only [leftDualFunctor, unmop_tensorObj, unmop_tensorUnit, unop_tensorObj,
        unop_tensorUnit, unmop_hom_leftUnitor, unop_hom_rightUnitor, op_tensorUnit,
        Functor.mapIso_hom, Iso.op_hom, mopFunctor_map, op_tensorObj, unmop_comp,
        unmop_whiskerRight, Quiver.Hom.unmop_mop, unop_comp, Quiver.Hom.unop_op, unop_whiskerLeft,
        Category.assoc] using ExactPairingMate.leftDualFunctor_leftUnitality X
    right_unitality X := by
      apply Quiver.Hom.unmop_inj; apply Quiver.Hom.unop_inj
      simpa only [leftDualFunctor, unmop_tensorObj, unmop_tensorUnit, unop_tensorObj,
        unop_tensorUnit, unmop_hom_rightUnitor, unop_hom_leftUnitor, op_tensorUnit,
        Functor.mapIso_hom, Iso.op_hom, mopFunctor_map, op_tensorObj, unmop_comp,
        unmop_whiskerLeft, Quiver.Hom.unmop_mop, unop_comp, Quiver.Hom.unop_op, unop_whiskerRight,
        Category.assoc] using ExactPairingMate.leftDualFunctor_rightUnitality X }

end Dual

end MonoidalCategory

namespace ObjectProperty

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

variable (C) in
class IsLeftModuleSubcategory (P : ObjectProperty M) : Prop where
  prop_actionObj (c : C) {m : M} (hm : P m) : P (c ⊙ₗ m)

end ObjectProperty

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

class IsLocallyFiniteLeftModuleCategory (M : Type u₂) [Category.{v₂} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] : Prop
    extends IsLinearLeftAction k C M, IsLocallyFiniteAbelian k M where
  preservesFiniteLimits_actionRight (m : M) : PreservesFiniteLimits (actionRight C m)
  preservesFiniteColimits_actionRight (m : M) : PreservesFiniteColimits (actionRight C m)

end CategoryTheory

open CategoryTheory

namespace RepresentationTheory

variable (k : Type w) [Field k] (L : Type u₁) [Group L]

structure ProjectiveRepresentation (V : Type u) [AddCommGroup V] [Module k V] (ψ : L × L → kˣ) where
  toFun : L → LinearMap.GeneralLinearGroup k V
  map_mul (g h : L) :
    (toFun g : V →ₗ[k] V) * toFun h = (ψ (g, h) : k) • (toFun (g * h) : V →ₗ[k] V)

structure ProjRep (ψ : L × L → kˣ) where
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  [finiteDimensional : FiniteDimensional k V]
  ρ : ProjectiveRepresentation k L V ψ

attribute [instance] ProjRep.addCommGroup ProjRep.module ProjRep.finiteDimensional

namespace ProjRep

variable {k L} {ψ : L × L → kˣ}

@[ext]
structure Hom (X Y : ProjRep.{w, u₁, u} k L ψ) where
  toLinearMap : X.V →ₗ[k] Y.V
  comm (g : L) (v : X.V) :
    toLinearMap ((X.ρ.toFun g : X.V →ₗ[k] X.V) v) = (Y.ρ.toFun g : Y.V →ₗ[k] Y.V) (toLinearMap v)

instance : Category (ProjRep.{w, u₁, u} k L ψ) where
  Hom := Hom
  id X := ⟨LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun h v => by
    simp only [LinearMap.comp_apply, f.comm, g.comm]⟩
  id_comp f := Hom.ext (LinearMap.comp_id _)
  comp_id f := Hom.ext (LinearMap.id_comp _)
  assoc f g h := Hom.ext (LinearMap.comp_assoc _ _ _).symm

instance : Preadditive (ProjRep.{w, u₁, u} k L ψ) where
  homGroup X Y :=
    letI : Zero (X ⟶ Y) := ⟨⟨0, fun _ _ => by simp only [LinearMap.zero_apply, map_zero]⟩⟩
    letI : Add (X ⟶ Y) := ⟨fun f g => ⟨f.toLinearMap + g.toLinearMap, fun h v => by
      simp only [LinearMap.add_apply, map_add, f.comm, g.comm]⟩⟩
    letI : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.toLinearMap, fun h v => by
      simp only [LinearMap.neg_apply, map_neg, f.comm]⟩⟩
    letI : Sub (X ⟶ Y) := ⟨fun f g => ⟨f.toLinearMap - g.toLinearMap, fun h v => by
      simp only [LinearMap.sub_apply, map_sub, f.comm, g.comm]⟩⟩
    letI : SMul ℕ (X ⟶ Y) := ⟨fun n f => ⟨n • f.toLinearMap, fun h v => by
      simp only [LinearMap.smul_apply, map_nsmul, f.comm]⟩⟩
    letI : SMul ℤ (X ⟶ Y) := ⟨fun n f => ⟨n • f.toLinearMap, fun h v => by
      simp only [LinearMap.smul_apply, map_zsmul, f.comm]⟩⟩
    Function.Injective.addCommGroup (fun f : X ⟶ Y => f.toLinearMap) (fun _ _ => Hom.ext) rfl
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (LinearMap.add_comp _ _ _)

instance : Linear k (ProjRep.{w, u₁, u} k L ψ) where
  homModule X Y :=
    letI : SMul k (X ⟶ Y) := ⟨fun c f => ⟨c • f.toLinearMap, fun h v => by
      simp only [LinearMap.smul_apply, map_smul, f.comm]⟩⟩
    Function.Injective.module k
      (⟨⟨fun f : X ⟶ Y => f.toLinearMap, rfl⟩, fun _ _ => rfl⟩ : (X ⟶ Y) →+ (X.V →ₗ[k] Y.V))
      (fun _ _ => Hom.ext) (fun _ _ => rfl)
  smul_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (LinearMap.smul_comp _ _ _)

end ProjRep

end RepresentationTheory
