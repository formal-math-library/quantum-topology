/-
Loops from maps of the circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Path

/-!
# Maps of the circle as paths

A map of the circle is read as the loop `s ↦ c (exp (2 π i s))` at its value at `1`.

## Main definitions

* `SpineCalculus.circlePath`: the loop.
-/

noncomputable section

open scoped unitInterval

namespace SpineCalculus

/-- A map of the circle as a loop at its value at `1`. -/
def circlePath {M : Type*} [TopologicalSpace M] (c : C(Circle, M)) : Path (c 1) (c 1) where
  toFun s := c (Circle.exp (2 * Real.pi * s))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

end SpineCalculus

end
