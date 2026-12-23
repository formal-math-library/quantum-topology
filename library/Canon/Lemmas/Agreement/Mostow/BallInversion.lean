import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The inversion that exchanges the unit ball and a half-space

Let `e` be a unit vector of a real inner product space. The inversion in the sphere of centre `-e`
and radius `√2` is an involution which exchanges the open unit ball and the half-space
`{y | 0 < ⟪y, e⟫}`. These lemmas give that fact, the height of an image point, and the identity
that carries the closed formula for the hyperbolic distance of the ball to that of the half-space.

## Main results

* `RefAgreement.BallInversion.inner_inversion`: the height of the image of `x`.
* `RefAgreement.BallInversion.inner_inversion_pos`: the ball goes into the half-space.
* `RefAgreement.BallInversion.norm_inversion_lt_one`: the half-space goes into the ball.
* `RefAgreement.BallInversion.norm_sub_sq_div`: the identity of the two cross ratios.
-/

noncomputable section

open EuclideanGeometry

open scoped RealInnerProductSpace

namespace RefAgreement.BallInversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e x y : E}

/-- The inversion of centre `-e` and radius `√2` in vector notation. -/
theorem inversion_eq (e x : E) :
    inversion (-e) (√2) x = (2 / ‖x + e‖ ^ 2) • (x + e) - e := by
  simp only [inversion_def]
  rw [dist_eq_norm, sub_neg_eq_add, vsub_eq_sub, sub_neg_eq_add, vadd_eq_add,
    div_pow, Real.sq_sqrt two_pos.le, ← sub_eq_add_neg]

omit [InnerProductSpace ℝ E] in
/-- A point of the open unit ball is not the centre of the inversion. -/
theorem add_ne_zero_of_norm_lt_one (he : ‖e‖ = 1) (hx : ‖x‖ < 1) : x + e ≠ 0 := by
  intro h
  rw [add_eq_zero_iff_eq_neg] at h
  rw [h, norm_neg, he] at hx
  exact lt_irrefl _ hx

/-- A point of the half-space is not the centre of the inversion. -/
theorem add_ne_zero_of_inner_pos (he : ‖e‖ = 1) (hy : 0 < ⟪y, e⟫) : y + e ≠ 0 := by
  intro h
  rw [add_eq_zero_iff_eq_neg] at h
  rw [h, inner_neg_left, real_inner_self_eq_norm_sq, he] at hy
  norm_num at hy

/-- The height of an image point: `⟪ι x, e⟫ = (1 - ‖x‖²) / ‖x + e‖²`. -/
theorem inner_inversion (he : ‖e‖ = 1) (hx : x + e ≠ 0) :
    ⟪inversion (-e) (√2) x, e⟫ = (1 - ‖x‖ ^ 2) / ‖x + e‖ ^ 2 := by
  have h : ‖x + e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  rw [inversion_eq, inner_sub_left, real_inner_smul_left, inner_add_left,
    real_inner_self_eq_norm_sq, he, eq_div_iff h, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ h,
    norm_add_sq_real, he]
  ring

/-- The inversion is an involution. -/
theorem inversion_inversion_eq (e x : E) :
    inversion (-e) (√2) (inversion (-e) (√2) x) = x :=
  inversion_inversion _ (Real.sqrt_ne_zero'.2 two_pos) x

/-- The inversion carries the open unit ball into the half-space. -/
theorem inner_inversion_pos (he : ‖e‖ = 1) (hx : ‖x‖ < 1) :
    0 < ⟪inversion (-e) (√2) x, e⟫ := by
  have h := add_ne_zero_of_norm_lt_one he hx
  rw [inner_inversion he h]
  refine div_pos (sub_pos.2 ?_) (pow_pos (norm_pos_iff.2 h) 2)
  exact pow_lt_one₀ (norm_nonneg x) hx two_ne_zero

/-- The inversion carries the half-space into the open unit ball. -/
theorem norm_inversion_lt_one (he : ‖e‖ = 1) (hy : 0 < ⟪y, e⟫) :
    ‖inversion (-e) (√2) y‖ < 1 := by
  have hne : inversion (-e) (√2) y + e ≠ 0 := by
    rw [inversion_eq, sub_add_cancel, smul_ne_zero_iff]
    have h := add_ne_zero_of_inner_pos he hy
    exact ⟨div_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 h)), h⟩
  have h := inner_inversion he hne
  rw [inversion_inversion_eq] at h
  rw [h, div_pos_iff_of_pos_right (pow_pos (norm_pos_iff.2 hne) 2), sub_pos] at hy
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hy

/-- The distance of two image points: `‖ι x - ι y‖ = 2 ‖x - y‖ / (‖x + e‖ ‖y + e‖)`. -/
theorem norm_inversion_sub (hx : x + e ≠ 0) (hy : y + e ≠ 0) :
    ‖inversion (-e) (√2) x - inversion (-e) (√2) y‖ =
      2 / (‖x + e‖ * ‖y + e‖) * ‖x - y‖ := by
  have hx' : x ≠ -e := fun h => hx (by rw [h, neg_add_cancel])
  have hy' : y ≠ -e := fun h => hy (by rw [h, neg_add_cancel])
  simp only [← dist_eq_norm, dist_inversion_inversion hx' hy', Real.sq_sqrt two_pos.le]
  simp only [dist_eq_norm, sub_neg_eq_add]

/-- The identity that carries the distance formula of the ball to that of the half-space:
`‖ι x - ι y‖² / (2 ⟪ι x, e⟫ ⟪ι y, e⟫) = 2 ‖x - y‖² / ((1 - ‖x‖²) (1 - ‖y‖²))`. -/
theorem norm_sub_sq_div (he : ‖e‖ = 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖inversion (-e) (√2) x - inversion (-e) (√2) y‖ ^ 2 /
        (2 * ⟪inversion (-e) (√2) x, e⟫ * ⟪inversion (-e) (√2) y, e⟫) =
      2 * ‖x - y‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
  have hx1 := add_ne_zero_of_norm_lt_one he hx
  have hy1 := add_ne_zero_of_norm_lt_one he hy
  have hx2 : 1 - ‖x‖ ^ 2 ≠ 0 := (sub_pos.2 (pow_lt_one₀ (norm_nonneg x) hx two_ne_zero)).ne'
  have hy2 : 1 - ‖y‖ ^ 2 ≠ 0 := (sub_pos.2 (pow_lt_one₀ (norm_nonneg y) hy two_ne_zero)).ne'
  have hx3 := norm_ne_zero_iff.2 hx1
  have hy3 := norm_ne_zero_iff.2 hy1
  rw [norm_inversion_sub hx1 hy1, inner_inversion he hx1, inner_inversion he hy1]
  field_simp

/-- The inversion is continuous on the open unit ball. -/
theorem continuousOn_inversion_ball (he : ‖e‖ = 1) :
    ContinuousOn (inversion (-e) (√2)) (Metric.ball (0 : E) 1) := by
  refine continuousOn_const.inversion continuousOn_const continuousOn_id fun z hz h => ?_
  exact add_ne_zero_of_norm_lt_one he (mem_ball_zero_iff.1 hz)
    (by rw [h, neg_add_cancel])

/-- The inversion is continuous on the half-space. -/
theorem continuousOn_inversion_halfSpace (he : ‖e‖ = 1) :
    ContinuousOn (inversion (-e) (√2)) {z : E | 0 < ⟪z, e⟫} := by
  refine continuousOn_const.inversion continuousOn_const continuousOn_id fun z hz h => ?_
  exact add_ne_zero_of_inner_pos he hz (by rw [h, neg_add_cancel])

end RefAgreement.BallInversion
