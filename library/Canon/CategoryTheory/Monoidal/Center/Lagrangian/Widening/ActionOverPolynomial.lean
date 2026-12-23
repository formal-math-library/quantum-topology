import Canon.CategoryTheory.Monoidal.Center.Lagrangian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.RingTheory.Polynomial.Basic

namespace LagrangianWidening.ActionOverPolynomial

open CategoryTheory MonoidalCategory Polynomial

attribute [local instance] endofunctorMonoidalCategory

/-- The regular action of the category of `ℚ[X]`-modules on itself, `V ⊗ X = V ⊗_{ℚ[X]} X`, as an
action over the ring `ℚ[X]`: each `V ⊗ -` is additive and `ℚ[X]`-linear. -/
noncomputable def regularAction :
    EndofunctorAction ℚ[X] (ModuleCat.{0} ℚ[X]) (ModuleCat.{0} ℚ[X]) where
  toFunctor := MonoidalLeftAction.curriedActionMop _ _
  additive := fun _ => { map_add := by intros; simp only [
    MonoidalLeftAction.curriedActionMop_obj_unmop_map, selfLeftAction_actionHomRight,
    MonoidalPreadditive.whiskerLeft_add]; rfl }
  linear := fun _ => { map_smul := by intros; simp only [
    MonoidalLeftAction.curriedActionMop_obj_unmop_map, selfLeftAction_actionHomRight,
    MonoidalLinear.whiskerLeft_smul]; rfl }

/-- The action is evaluated at objects as the tensor product of `ℚ[X]`-modules:
`V ⊗ X = V ⊗_{ℚ[X]} X`. -/
theorem regularAction_act_obj (V W : ModuleCat.{0} ℚ[X]) :
    (regularAction.act V).obj W = V ⊗ W :=
  rfl

/-- The regular action over `ℚ[X]` is `ℚ[X]`-linear (`EndofunctorAction.IsLinear`):
`F(a • f + g)_W = a • F(f)_W + F(g)_W`. -/
theorem regularAction_isLinear : regularAction.IsLinear := by
  intro V W a f g Y
  simp only [regularAction, MonoidalLeftAction.curriedActionMop_map_unmop_app,
    selfLeftAction_actionHomLeft, MonoidalPreadditive.add_whiskerRight,
    MonoidalLinear.smul_whiskerRight]
  rfl

/-- The source's standing assumption fails at this instance: the ring of scalars `ℚ[X]` is not a
field (so a fortiori not an algebraically closed field of characteristic 0). -/
theorem not_isField_scalars : ¬ IsField ℚ[X] :=
  Polynomial.not_isField ℚ

end LagrangianWidening.ActionOverPolynomial
