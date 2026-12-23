/-
The coordinates of the third end of the triangle.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The coordinates of the third end

## Main results

* `FarFloer.ContactIndependence.cornerCoordinate_cornerPoint`: the two changes of coordinates at
  the third end are inverse to one another.
-/

noncomputable section

namespace FarFloer.ContactIndependence

open scoped Manifold ContDiff
open Set HeegaardFloer Complex

/-- The half plane point in polar form. -/
theorem halfPlanePoint_re_im (q : ℝ × ℝ) :
    halfPlanePoint q = (Real.exp (-(Real.pi * q.2)) : ℂ) * Complex.exp ((Real.pi * q.1 : ℝ) * I) := by
  rw [halfPlanePoint, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (Real.pi : ℂ) * q.2 * Complex.I_mul_I

/-- Its modulus. -/
theorem norm_halfPlanePoint (q : ℝ × ℝ) : ‖halfPlanePoint q‖ = Real.exp (-(Real.pi * q.2)) := by
  rw [halfPlanePoint_re_im, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- At negative times it lies outside the unit circle. -/
theorem one_lt_norm_halfPlanePoint {q : ℝ × ℝ} (hq : q.2 < 0) : 1 < ‖halfPlanePoint q‖ := by
  rw [norm_halfPlanePoint]
  exact Real.one_lt_exp_iff.2 (by nlinarith [Real.pi_pos])

/-- At negative times it is not `-1`. -/
theorem add_one_ne_zero {q : ℝ × ℝ} (hq : q.2 < 0) : halfPlanePoint q + 1 ≠ 0 := fun h => by
  have := one_lt_norm_halfPlanePoint hq
  rw [eq_neg_of_add_eq_zero_left h] at this
  simp at this

/-- At negative times it is not `1`. -/
theorem sub_one_ne_zero {q : ℝ × ℝ} (hq : q.2 < 0) : halfPlanePoint q - 1 ≠ 0 := fun h => by
  have := one_lt_norm_halfPlanePoint hq
  rw [sub_eq_zero.1 h] at this
  simp at this

/-- The half plane point of a complex coordinate. -/
theorem halfPlanePoint_equivRealProd (z : ℂ) :
    halfPlanePoint (equivRealProd z) = Complex.exp (I * Real.pi * z) := by
  rw [halfPlanePoint]
  congr 2
  rw [equivRealProd_apply, mul_comm I]
  exact re_add_im z

/-- The half plane point of a point given by its third-end coordinates. -/
theorem halfPlanePoint_cornerPoint {q : ℝ × ℝ} (hq : q.2 < 0) :
    halfPlanePoint (cornerPoint q) = (halfPlanePoint q - 1) / (halfPlanePoint q + 1) := by
  rw [cornerPoint, halfPlanePoint_equivRealProd]
  rw [mul_div_cancel₀ _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))]
  exact Complex.exp_log (div_ne_zero (sub_one_ne_zero hq) (add_one_ne_zero hq))

/-- The coordinates are read back from the half plane point. -/
theorem equivRealProd_log_halfPlanePoint {q : ℝ × ℝ} (hs : q.1 ∈ Icc (0:ℝ) 1) :
    equivRealProd (Complex.log (halfPlanePoint q) / (I * Real.pi)) = q := by
  rw [halfPlanePoint, Complex.log_exp (by simp; nlinarith [Real.pi_pos, hs.1])
    (by simp; nlinarith [Real.pi_pos, hs.2]),
    mul_div_cancel_left₀ _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))]
  rw [equivRealProd_apply]
  simp

/-- The two changes of coordinates are inverse to one another. -/
theorem cornerCoordinate_cornerPoint {q : ℝ × ℝ} (hq : q.2 < 0) (hs : q.1 ∈ Icc (0:ℝ) 1) :
    cornerCoordinate (cornerPoint q) = q := by
  rw [cornerCoordinate, halfPlanePoint_cornerPoint hq]
  have hp := add_one_ne_zero hq
  have e : (1 + (halfPlanePoint q - 1) / (halfPlanePoint q + 1)) /
      (1 - (halfPlanePoint q - 1) / (halfPlanePoint q + 1)) = halfPlanePoint q := by
    field_simp
    ring
  rw [e]
  exact equivRealProd_log_halfPlanePoint hs

end FarFloer.ContactIndependence

end
