import Canon.Analysis.VonNeumannAlgebra.Factor
import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.CategoryTheory.Linear.Semisimple
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.LinearAlgebra.TensorProduct.Tower


universe w v u v₁ u₁ v₂ u₂

open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace ModuleCat.AlgebraTensor

open CategoryTheory MonoidalCategory

variable (k : Type u) [CommRing k] {R : Type u₁} [Ring R] [Algebra k R]

scoped instance moduleOfAlgebra (N : ModuleCat.{u} R) : Module k N :=
  Module.compHom N (algebraMap k R)

scoped instance isScalarTower (N : ModuleCat.{u} R) : IsScalarTower k R N :=
  ⟨fun c r n => by
    change (c • r) • n = algebraMap k R c • r • n
    rw [Algebra.smul_def, mul_smul]⟩

scoped instance smulCommClass (N : ModuleCat.{u} R) : SMulCommClass R k N :=
  ⟨fun r c n => by
    change r • algebraMap k R c • n = algebraMap k R c • r • n
    rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩

local macro "tensorRight_ext" : tactic => `(tactic| (
  apply ConcreteCategory.hom_ext; intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n v =>
    first
    | rfl
    | (revert v; refine fun (v : TensorProduct _ _ _) => ?_
       induction v using TensorProduct.induction_on with
       | zero => simp only [map_zero, TensorProduct.tmul_zero]
       | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
       | tmul a b =>
         first
         | rfl
         | exact (TensorProduct.smul_tmul _ _ _).symm
         | exact TensorProduct.smul_tmul _ _ _)))

open MonoidalRightAction in
scoped instance rightAction : MonoidalRightAction (ModuleCat.{u} k) (ModuleCat.{u} R) where
  actionObj N V := ModuleCat.of R (TensorProduct k N V)
  actionHomLeft f V := ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.map f.hom LinearMap.id)
  actionHomRight N _ _ g := ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lTensor R N g.hom)
  actionAssocIso N V W := (TensorProduct.AlgebraTensorModule.assoc k k R N V W).symm.toModuleIso
  actionUnitIso N := (TensorProduct.AlgebraTensorModule.rid k R N).toModuleIso
  actionAssocIso_hom_naturality f g h := by tensorRight_ext
  actionHomRight_whiskerRight f c d := by tensorRight_ext
  whiskerRight_actionHomLeft c _ _ f d := by tensorRight_ext
  actionHom_associator c₁ c₂ c₃ d := by
    apply ConcreteCategory.hom_ext; intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul n v =>
      revert v; refine fun (v : TensorProduct k (TensorProduct k c₁ c₂) c₃) => ?_
      induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
      | tmul a w =>
        revert a; refine fun (a : TensorProduct k c₁ c₂) => ?_
        induction a using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
        | add x y hx hy =>
          simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hx, hy]
        | tmul a b => rfl
  actionHom_leftUnitor c d := by tensorRight_ext
  actionHom_rightUnitor c d := by tensorRight_ext

end ModuleCat.AlgebraTensor

namespace CategoryTheory

open MonoidalCategory CategoryTheory.Bicategory

abbrev Functor.ModLinear (k : Type u) [CommRing k] {𝓜 : Type u₁} [Category.{v₁} 𝓜]
    {𝓝 : Type u₂} [Category.{v₂} 𝓝] [MonoidalRightAction (ModuleCat.{u} k) 𝓜]
    [MonoidalRightAction (ModuleCat.{u} k) 𝓝] (F : 𝓜 ⥤ 𝓝) : Type _ :=
  F.RightLinear (ModuleCat.{u} k)

namespace Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

structure RadfordData (X : B) where
  dual : B
  ev : M.tensorObj X dual ⟶ M.tensorUnit.unit
  coev : M.tensorUnit.unit ⟶ M.tensorObj dual X
  zigzagLeft : M.tensorUnit.rightUnitor.inv.app X ≫ M.tensorHom (𝟙 X) coev ≫
    M.assocInvApp X dual X ≫ M.tensorHom ev (𝟙 X) ≫ M.tensorUnit.lApp X ≅ 𝟙 X
  zigzagRight : M.tensorUnit.leftUnitor.inv.app dual ≫ M.tensorHom coev (𝟙 dual) ≫
    M.assocApp dual X dual ≫ M.tensorHom (𝟙 dual) ev ≫ M.tensorUnit.rApp dual ≅ 𝟙 dual
  evR : M.tensorUnit.unit ⟶ M.tensorObj X dual
  adjR : ev ⊣ evR
  evL : M.tensorUnit.unit ⟶ M.tensorObj X dual
  adjL : evL ⊣ ev
  ambidex : evR ⊣ ev

namespace RadfordData

variable {M} (Sm : SymmetricMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
  M.tensorUnit M.twoUnitors) {X : B} (D : M.RadfordData X)

def serreOf (e : M.tensorUnit.unit ⟶ M.tensorObj X D.dual) : X ⟶ X :=
  M.tensorUnit.rightUnitor.inv.app X ≫ M.tensorHom (𝟙 X) e ≫ M.assocInvApp X X D.dual ≫
    M.tensorHom (Sm.braiding.bApp X X) (𝟙 D.dual) ≫ M.assocApp X X D.dual ≫
    M.tensorHom (𝟙 X) D.ev ≫ M.tensorUnit.rApp X

def ambidexIso : D.evR ≅ D.evL :=
  (conjugateIsoEquiv D.adjL D.ambidex).symm (Iso.refl D.ev)

def radfordIso : D.serreOf Sm D.evR ≅ D.serreOf Sm D.evL :=
  whiskerLeftIso _ (whiskerRightIso (M.tensorHomIso (Iso.refl (𝟙 X)) D.ambidexIso) _)

def sqIsoOfInvCell (ι : D.serreOf Sm D.evR ≫ D.serreOf Sm D.evL ≅ 𝟙 X) :
    D.serreOf Sm D.evR ≫ D.serreOf Sm D.evR ≅ 𝟙 X :=
  whiskerLeftIso _ (D.radfordIso Sm) ≪≫ ι

end RadfordData

end Bicategory.MonoidalBicategory

structure ModTwoGrading (k : Type u) [Semiring k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear k C] where
  parityFlip : C ⥤ C
  [additive : parityFlip.Additive]
  [linear : parityFlip.Linear k]
  flipFlip : parityFlip ⋙ parityFlip ≅ 𝟭 C
  flipFlip_hom_app_parityFlip (X : C) :
    flipFlip.hom.app (parityFlip.obj X) = parityFlip.map (flipFlip.hom.app X)

structure SemisimpleModTwoGrading (k : Type u) [Semiring k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] extends ModTwoGrading k C where
  isSemisimpleCategory : IsSemisimpleCategory C

def ModTwoGrading.IsFlipFixed {k : Type u} [Semiring k] {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear k C] (G : ModTwoGrading k C) (P : C) : Prop :=
  Nonempty (G.parityFlip.obj P ≅ P)

end CategoryTheory

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def IsSeparableFactor (M : VonNeumannAlgebra H) : Prop :=
  M.IsFactor ∧ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
    (_ : CompleteSpace K) (_ : TopologicalSpace.SeparableSpace K) (N : VonNeumannAlgebra K),
    Nonempty (M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)

end VonNeumannAlgebra
