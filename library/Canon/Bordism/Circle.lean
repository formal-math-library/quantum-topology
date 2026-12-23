/-
The circle as a closed oriented manifold of dimension one.
-/
import Canon.Bordism.Basic
import Canon.Surface.Torus

/-!
# The circle

The generating object of the oriented bordism category of dimension two.

## Main definitions

* `BordismB.circle`: the circle `S¹`, a closed oriented manifold of dimension one.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The circle `S¹` as a closed oriented manifold of dimension one: the unit circle of the
complex plane with the counterclockwise orientation.

See more: carqueville-runkel-introductory-lectures-tqft p.27
Convention: the counterclockwise orientation, in which `t ↦ exp (t * I)` preserves orientation. -/
def circle : ClosedOrientedManifold 1 where
  carrier := Circle
  orientation := Surface.circleOrientation

end BordismB
