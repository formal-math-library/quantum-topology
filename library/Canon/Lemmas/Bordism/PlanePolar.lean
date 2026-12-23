/-
Polar coordinates and the rays of the plane.
-/
import Canon.LinearAlgebra.RaySpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Polar coordinates of the plane

The point of the plane `ℝ²` with polar coordinates `(r, θ)`, and the ray of the plane of
direction `θ`.  The glueing of marked surfaces is written in these coordinates.

* `BordismB.MarkedSurface.polar r θ`: the point `(r cos θ, r sin θ)`.
* `BordismB.MarkedSurface.planeRay θ`: the ray of the vector `(cos θ, sin θ)`.
-/

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- The point of the plane `ℝ²` with polar coordinates `(r, θ)`: the point
`(r cos θ, r sin θ)`. -/
def polar (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[r * Real.cos θ, r * Real.sin θ]

/-- The point of the plane with polar coordinates `(1, θ)` is not the origin. -/
theorem polar_one_ne_zero (θ : ℝ) : polar 1 θ ≠ 0 := fun h => by
  have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (v : Fin 2 → ℝ)) h) 0
  have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (v : Fin 2 → ℝ)) h) 1
  simp [polar] at h0 h1
  have := Real.sin_sq_add_cos_sq θ
  rw [h0, h1] at this
  norm_num at this

/-- The ray of the plane `ℝ²` of direction `θ`: the ray of the vector `(cos θ, sin θ)`. -/
def planeRay (θ : ℝ) : Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
  rayOfNeZero ℝ (polar 1 θ) (polar_one_ne_zero θ)

end MarkedSurface

end BordismB
