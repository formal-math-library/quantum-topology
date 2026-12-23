/-
The effective action as a quadratic functional.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Linear
import Canon.Lemmas.FieldTheory.BVBFV.State.Action

/-!
# The effective action is quadratic

* `BVBFV.isQuadratic_complexAction`: a multiple of the complex action is a quadratic functional.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A multiple of the effective action is a quadratic formal functional. -/
theorem isQuadratic_complexAction (G : GaugeFixing P) (c : ℂ) :
    IsQuadratic (stateFields P) ℂ (c • complexAction G) :=
  ⟨(formalFunctionals (stateFields P) ℂ).smul_mem c (complexAction_mem G),
    fun b => funext fun l => by
      show _ * (c * complexAction G l) = c * complexAction G l
      rw [mul_left_comm]
      exact congrArg _ (congrFun (twist_complexAction G b) l),
    fun l hl => by simp [complexAction, effectiveAction_of_length G hl]⟩

end BVBFV
