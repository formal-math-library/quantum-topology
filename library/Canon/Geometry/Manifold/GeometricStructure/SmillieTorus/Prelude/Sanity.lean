import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Prelude
import Canon.Models.SmillieTorus.Quadrilaterals

namespace SmillieAffinePreludeRows

open SmillieAffine SmillieQuadrilaterals

/-- The diagonal `[0, 1 + i]` of the unit square separates `1` from `i`. -/
theorem square_diagSep : DiagSep square 0 := by
  have s0 : square 0 = 0 := rfl
  have s1 : square 1 = 1 := rfl
  have s2 : square 2 = 1 + Complex.I := rfl
  have s3 : square 3 = Complex.I := rfl
  show cross (square 2 - square 0) (square 1 - square 0) *
    cross (square 2 - square 0) (square 3 - square 0) < 0
  rw [s0, s1, s2, s3]
  norm_num [cross]

/-- The unit square listed counterclockwise has signed area `2`, twice its area. -/
theorem square_signedArea : signedArea square = 2 := by
  have s0 : square 0 = 0 := rfl
  have s1 : square 1 = 1 := rfl
  have s2 : square 2 = 1 + Complex.I := rfl
  have s3 : square 3 = Complex.I := rfl
  rw [signedArea, Fin.sum_univ_four]
  show cross (square 0) (square 1) + cross (square 1) (square 2) + cross (square 2) (square 3) +
    cross (square 3) (square 0) = 2
  rw [s0, s1, s2, s3]
  norm_num [cross]

/-- At the trapezoid `σ₁` halves: `σ₁ u = i + u / 2`. -/
theorem trapezoid_σ₁ (u : ℂ) : σ₁ trapezoid u = Complex.I + u / 2 := by
  simp [σ₁, trapezoid]
  ring

end SmillieAffinePreludeRows
