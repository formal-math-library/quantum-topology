/-
The vertical unit vector of three-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The vertical unit vector

Plane diagrams are vertical projections of links in `ℝ³`: the third coordinate is the height.
This file names the unit vector of the third coordinate, along which a link over a diagram is
lifted off itself.

## Main definitions

* `Diagram.vertical`: the vertical unit vector of `ℝ³`.
-/

namespace Diagram

/-- The vertical unit vector of `ℝ³`. -/
noncomputable def vertical : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

@[simp] theorem vertical_apply_zero : vertical 0 = 0 := by simp [vertical]

@[simp] theorem vertical_apply_one : vertical 1 = 0 := by simp [vertical]

@[simp] theorem vertical_apply_two : vertical 2 = 1 := by simp [vertical]

end Diagram
