/-
The circle of the standing unknot.
-/
import Canon.Lemmas.CGP.Modification.Shape

/-!
# The circle of the standing unknot
-/

open Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace CGP.StandingUnknot

/-! ### The tube around the arc -/

/-- The square of the distance of the tube point of `p` from the axis `y = z = 1 / 2` in the
second coordinate: the radius squared minus the height squared. -/
def tubeRadiusSq (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 / 4 + (p.2.1 - 1 / 2) / 8) ^ 2 - ((p.2.2 - 1 / 2) / 8) ^ 2

/-! ### The axis and the two middle ribbons -/

/-- A vector field along the image of `CGP.StandingUnknot.line c` under the tube map, tangent to
it and pointing upwards; for `c = 0` it is the velocity of the circle. -/
def velocity (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, (1 / 4 + c * bigonWidth (8 * (p.2.2 - 1 / 2) + 1 / 2) / 8) *
      (c * bigonSlope (8 * (p.2.2 - 1 / 2) + 1 / 2)) - (p.2.2 - 1 / 2), p.2.1 - 1 / 2)

theorem velocity_zero (p : ℝ × ℝ × ℝ) :
    velocity 0 p = (0, -(p.2.2 - 1 / 2), p.2.1 - 1 / 2) := by
  simp [velocity]

/-! ### The circle -/

/-- The standing circle. -/
def circle : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 = 1 / 2 ∧ (p.2.1 - 1 / 2) ^ 2 + (p.2.2 - 1 / 2) ^ 2 = 1 / 16}

end CGP.StandingUnknot
