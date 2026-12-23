/-
The automorphism that turns a rectangle of small height into one of large height.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleVertices

/-!
# Points of the closed disc and of the half plane

* `FloerAnalysis.contDiffOn_vertexShiftFun`: it is smooth on the closed disc.
* `FloerAnalysis.eq_of_halfPlanePoint_eq`: points of the closed disc with the same point of the half
  plane are equal.
* `FloerAnalysis.eq_stripMap_of_halfPlanePoint`: a point of the closed disc with a positive point of
  the half plane lies on the left edge, at the height of that point.
-/

open Complex Set Metric Filter HeegaardFloer
open scoped Real Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open StripDisc (halfPlanePoint_ne_zero)

/-! ### The cyclic automorphism in the half plane -/

/-- It is smooth on the closed disc. -/
theorem contDiffOn_vertexShiftFun : ContDiffOn ℝ ∞ vertexShiftFun (closedBall 0 1) :=
  fun z hz => by
  have hd := vertexShift_den_ne_zero (mem_closedBall_zero_iff.1 hz)
  exact ((((contDiffAt_const (c := I)).add (contDiffAt_const.mul contDiffAt_id)).div
    ((contDiffAt_const (c := (1 : ℂ) - 2 * I)).sub ((contDiffAt_const (c := I)).mul contDiffAt_id))
      hd).restrict_scalars ℝ).contDiffWithinAt

/-- Points of the closed disc with the same point of the half plane are equal. -/
theorem eq_of_halfPlanePoint_eq {z w : ℂ} (hz : z ≠ -I) (hw : w ≠ -I)
    (h : halfPlanePoint z = halfPlanePoint w) : z = w := by
  rw [eq_of_halfPlanePoint hz, eq_of_halfPlanePoint hw, h]

/-! ### Turning holomorphic rectangles -/

/-- A point of the closed disc with a positive point of the half plane lies on the left edge, at
the height of that point. -/
theorem eq_stripMap_of_halfPlanePoint {z : ℂ} (hz : z ≠ -I) {r : ℝ} (hr : 0 < r)
    (h : halfPlanePoint z = r) : z = stripMap ((-Real.log r / π : ℝ) * I) := by
  have hE := exp_pi_I_mul_add_I_ne_zero (w := ((-Real.log r / π : ℝ) : ℂ) * I) (by simp) (by simp)
  refine eq_of_halfPlanePoint_eq hz (stripMap_ne_neg_I hE) ?_
  rw [h, halfPlanePoint_stripMap hE]
  have e : (π : ℂ) * I * (((-Real.log r / π : ℝ) : ℂ) * I) = (Real.log r : ℂ) := by
    push_cast
    field_simp
    linear_combination (-(Real.log r : ℂ)) * I_sq
  rw [e, ← ofReal_exp, Real.exp_log hr]

end FloerAnalysis
