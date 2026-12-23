/-
The double dual of a linear monoidal category with respect to a module category.
-/
import Canon.Agreement.Morita.DoubleDual.Evaluation
import Canon.TensorCat.DualTensorCategory

/-!
# The double dual

Let a linear monoidal category `C` act bilinearly on a linear category `M`.

* `RefAgreement.actionLinear_evaluationAction`: evaluation is bilinear.
* `RefAgreement.doubleDualCat`: the dual category `(C*_M)*_M` of `C*_M` with respect to that
  action.

The canonical tensor functor to it is `RefAgreement.canonicalFunctor` in
`Canon.Agreement.Morita.DoubleDual.Monoidal`.
-/

namespace RefAgreement

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- Evaluation is bilinear on morphisms, for objectwise addition and scalar multiplication in
the dual category. -/
theorem actionLinear_evaluationAction :
    @ActionLinear k _ (ModuleEnd k C M) _ _ _ _ M _ _ _ (evaluationAction k C M) :=
  letI := evaluationAction k C M
  { add_actionHomLeft := fun _ _ _ => rfl
    actionHomRight_add := fun F {_ _} _ _ => F.toFunctor.map_add
    smul_actionHomLeft := fun _ {_ _} _ _ => rfl
    actionHomRight_smul := fun r F {_ _} f => Functor.map_smul F.toFunctor r f }

/-- The double dual `(C*_M)*_M`: the dual tensor category of `C*_M` relative to `M` with the
evaluation action. Its objects are the module endofunctors of `M` over `C*_M` and its tensor
product is composition.

Convention: module endofunctors are linear and right exact, which for semisimple `M` is every linear one; as for the dual category, the setting is any bilinear action.

See more: egno-tensor-categories p.173 -/
def doubleDualCat : LinearMonoidalCat k :=
  letI := evaluationAction k C M
  haveI := actionLinear_evaluationAction k C M
  dualTensorCat k (ModuleEnd k C M) M

/-- The functor that reads the double dual as the category of module endofunctors of `M` over
`C*_M` acting by evaluation. -/
def doubleDualCat.toModuleEnd :
    letI := evaluationAction k C M
    doubleDualCat k C M ⥤ ModuleEnd k (ModuleEnd k C M) M :=
  letI := evaluationAction k C M
  { obj := fun F => F
    map := fun f => f }

end RefAgreement
