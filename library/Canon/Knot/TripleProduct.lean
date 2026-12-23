/-
The scalar triple product of three vectors of Euclidean 3-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The triple product in `ℝ³`

The determinant of three vectors of Euclidean 3-space, which tells whether they form a positively
oriented basis. It is used to tell the two resolutions of a double point of a singular link apart
(`Knot.MarkedSingularLink.IsPositiveResolution`).
-/

namespace Knot

/-- The determinant of three vectors `x`, `y`, `z` of `ℝ³`, the scalar triple product
`(x × y) · z`. It is positive exactly when `(x, y, z)` is a basis with the orientation of the
standard basis. -/
def tripleProduct (x y z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Matrix.det !![x 0, x 1, x 2; y 0, y 1, y 2; z 0, z 1, z 2]

end Knot
