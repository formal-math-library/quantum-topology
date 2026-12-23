/-
The flat collar of a half-space of Euclidean 3-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The flat collar of a half-space

Turaev's relative vector fields on a region of a 3-manifold are directed outside along collar
charts of the boundary.  The simplest region with a collar is the upper half-space `s ≥ 0` of
Euclidean 3-space, with the collar chart `(x, y, s) ↦ (x, y, s)`: the boundary is the plane
`s = 0` and the coordinate `s` grows inwards.

## Main definitions and results

* `SmoothEulerStructure.flatCollar`: the linear map `(x, y, s) ↦ (x, y, s)` from `ℝ × ℝ × ℝ` to
  Euclidean 3-space.
* `SmoothEulerStructure.mfderiv_flatCollar`: its differential at every point is the map itself.
-/

open scoped Manifold

noncomputable section

namespace SmoothEulerStructure

/-- The flat collar chart of Euclidean 3-space: the point `(x, y, s)` goes to the point with the
coordinates `(x, y, s)`.  It is a collar chart of the upper half-space, with the boundary plane
at `s = 0`. -/
def flatCollar : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p.1, p.2.1, p.2.2]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp }

/-- The first coordinate of a point of the flat collar. -/
@[simp]
theorem flatCollar_apply_zero (p : ℝ × ℝ × ℝ) : flatCollar p 0 = p.1 :=
  rfl

/-- The second coordinate of a point of the flat collar. -/
@[simp]
theorem flatCollar_apply_one (p : ℝ × ℝ × ℝ) : flatCollar p 1 = p.2.1 :=
  rfl

/-- The third coordinate of a point of the flat collar, its height over the boundary plane. -/
@[simp]
theorem flatCollar_apply_two (p : ℝ × ℝ × ℝ) : flatCollar p 2 = p.2.2 :=
  rfl

/-- Every point of Euclidean 3-space is the point of the flat collar with its coordinates. -/
theorem flatCollar_mk (a : EuclideanSpace ℝ (Fin 3)) : flatCollar (a 0, a 1, a 2) = a := by
  ext i
  fin_cases i <;> rfl

/-- The differential of the flat collar chart at every point is the chart itself, which is
linear. -/
theorem mfderiv_flatCollar (p v : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) flatCollar p v = flatCollar v := by
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

end SmoothEulerStructure
