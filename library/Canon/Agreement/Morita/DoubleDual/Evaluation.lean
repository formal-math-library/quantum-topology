/-
The action of the dual category on a module category by evaluation.
-/
import Canon.TensorCat.ModuleEnd

/-!
# Evaluation

* `RefAgreement.evaluationAction`: the dual category `C*_M` acts on `M` by evaluation.
-/

namespace RefAgreement

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- The action of the dual category `C*_M` on `M` by evaluation: a module endofunctor `F` sends
an object `m` to `F m` and a morphism `g` to `F g`, a morphism `ν` of module endofunctors acts
at `m` by its component `ν_m`, and the associativity and unit constraints are identities, the
tensor product being composition and the unit the identity functor.

Convention: evaluation is defined for any action of any monoidal category on a linear category, with no linearity of `C` and no bilinearity of the action assumed, where the source has an exact module category over a multitensor category.

See more: egno-tensor-categories p.173 -/
@[instance_reducible]
def evaluationAction : MonoidalLeftAction (ModuleEnd k C M) M where
  actionObj F m := F.toFunctor.obj m
  actionHomLeft ν m := (ModuleEnd.natTrans ν).app m
  actionHomRight F _ _ g := F.toFunctor.map g
  actionAssocIso F G m := Iso.refl (F.toFunctor.obj (G.toFunctor.obj m))
  actionUnitIso m := Iso.refl m
  actionHomRight_id F m := F.toFunctor.map_id m
  id_actionHomLeft _ _ := rfl
  actionHom_comp {F F' F'' m m' m''} f₁ f₂ g₁ g₂ := by
    change (ModuleEnd.natTrans (f₁ ≫ f₂)).app m ≫ F''.toFunctor.map (g₁ ≫ g₂) =
      ((ModuleEnd.natTrans f₁).app m ≫ F'.toFunctor.map g₁) ≫
        ((ModuleEnd.natTrans f₂).app m' ≫ F''.toFunctor.map g₂)
    simp
  actionAssocIso_hom_naturality {F₁ F₂ F₃ F₄ m₁ m₂} f g h := by simp
  actionUnitIso_hom_naturality g := by simp
  whiskerLeft_actionHomLeft F {G G'} f m := by simp
  whiskerRight_actionHomLeft {F F'} G f m := by simp
  associator_actionHom F G H m := by simp
  leftUnitor_actionHom F m := by simp
  rightUnitor_actionHom F m := by simp

end RefAgreement
