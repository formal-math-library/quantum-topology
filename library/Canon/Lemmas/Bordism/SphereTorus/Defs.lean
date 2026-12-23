/-
The sphere with its two poles and the torus: the maps of the glueing.
-/
import Canon.Lemmas.Bordism.PlanePolar
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The sphere glued at its two poles: the maps

Blowing up the two poles of the sphere `S²` and identifying the two circles gives a torus.  This
file has the maps which exhibit the torus `ℝ² / ℤ²` as this glued surface:

* `BordismB.SphereTorus.sphPt`: spherical coordinates, the point of colatitude `π t` and
  longitude `2 π s`;
* `BordismB.SphereTorus.northChart`, `BordismB.SphereTorus.southChart`: the inverse
  stereographic coordinates of the sphere at the two poles;
* `BordismB.SphereTorus.collapse`: the map of the torus onto the sphere which sends the circle
  `t = 0` to the north pole, spherical coordinates on the rest;
* `BordismB.SphereTorus.polarTorus`: the coordinates `(r, θ)` of the torus around the circle
  `t = 0` in which the collapse is polar coordinates at the two poles.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB.SphereTorus

/-- The north pole `(0, 0, 1)` of the sphere. -/
def north : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The south pole `(0, 0, -1)` of the sphere. -/
def south : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨-EuclideanSpace.single 2 1, by simp⟩

/-- The vector `(sin πt cos 2πs, sin πt sin 2πs, cos πt)` has norm one. -/
theorem norm_sphVec (t s : ℝ) :
    ‖(!₂[Real.sin (Real.pi * t) * Real.cos (2 * Real.pi * s),
      Real.sin (Real.pi * t) * Real.sin (2 * Real.pi * s), Real.cos (Real.pi * t)] :
        EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  change (Real.sin (Real.pi * t) * Real.cos (2 * Real.pi * s)) ^ 2 +
    (Real.sin (Real.pi * t) * Real.sin (2 * Real.pi * s)) ^ 2 + Real.cos (Real.pi * t) ^ 2 = 1
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t), Real.sin_sq_add_cos_sq (2 * Real.pi * s)]

/-- Spherical coordinates: the point of the sphere of colatitude `π t` and longitude `2 π s`,
for `z = (t, s)`; this is the point `(sin πt cos 2πs, sin πt sin 2πs, cos πt)`. -/
def sphPt (z : EuclideanSpace ℝ (Fin 2)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[Real.sin (Real.pi * z 0) * Real.cos (2 * Real.pi * z 1),
    Real.sin (Real.pi * z 0) * Real.sin (2 * Real.pi * z 1), Real.cos (Real.pi * z 0)],
    mem_sphere_zero_iff_norm.2 (norm_sphVec (z 0) (z 1))⟩

/-- The vector `(4a, 4b, e (4 - a² - b²)) / (a² + b² + 4)` has norm one when `e² = 1`. -/
theorem norm_stereoVec (a b e : ℝ) (he : e ^ 2 = 1) :
    ‖(!₂[4 * a / (a ^ 2 + b ^ 2 + 4), 4 * b / (a ^ 2 + b ^ 2 + 4),
      e * (4 - a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2 + 4)] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hD : a ^ 2 + b ^ 2 + 4 ≠ 0 := by positivity
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  change (4 * a / (a ^ 2 + b ^ 2 + 4)) ^ 2 + (4 * b / (a ^ 2 + b ^ 2 + 4)) ^ 2 +
    (e * (4 - a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2 + 4)) ^ 2 = 1
  field_simp
  rw [he]
  ring

/-- The inverse stereographic coordinates of the sphere at the north pole: the point
`(4 w₀, 4 w₁, 4 - |w|²) / (|w|² + 4)`. -/
def northChart (w : EuclideanSpace ℝ (Fin 2)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[4 * w 0 / (w 0 ^ 2 + w 1 ^ 2 + 4), 4 * w 1 / (w 0 ^ 2 + w 1 ^ 2 + 4),
    1 * (4 - w 0 ^ 2 - w 1 ^ 2) / (w 0 ^ 2 + w 1 ^ 2 + 4)],
    mem_sphere_zero_iff_norm.2 (norm_stereoVec (w 0) (w 1) 1 (one_pow 2))⟩

/-- The inverse stereographic coordinates of the sphere at the south pole, with the second
coordinate reversed: the point `(4 w₀, -4 w₁, |w|² - 4) / (|w|² + 4)`. -/
def southChart (w : EuclideanSpace ℝ (Fin 2)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[4 * w 0 / (w 0 ^ 2 + (-w 1) ^ 2 + 4), 4 * (-w 1) / (w 0 ^ 2 + (-w 1) ^ 2 + 4),
    -1 * (4 - w 0 ^ 2 - (-w 1) ^ 2) / (w 0 ^ 2 + (-w 1) ^ 2 + 4)],
    mem_sphere_zero_iff_norm.2 (norm_stereoVec (w 0) (-w 1) (-1) (by norm_num))⟩

/-- The collapse of the torus onto the sphere: the point of the torus with coordinates
`(t, s)`, `0 ≤ t < 1`, goes to the point of the sphere with spherical coordinates `(t, s)`.
The circle `t = 0` goes to the north pole. -/
def collapse (y : Manifold.FlatTorus 2) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  sphPt (Manifold.FlatTorus.lift y)

/-- Coordinates `(r, θ)` of the torus around the circle `t = 0`: the point with
`t = (2 / π) arctan (r / 2)` and `s = θ / 2π`. -/
def polarTorus (x : ℝ × ℝ) : Manifold.FlatTorus 2 :=
  Manifold.FlatTorus.proj !₂[2 / Real.pi * Real.arctan (x.1 / 2), x.2 / (2 * Real.pi)]

end BordismB.SphereTorus
