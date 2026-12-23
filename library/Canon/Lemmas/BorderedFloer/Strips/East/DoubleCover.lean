/-
The double cover of the half-plane with one branch value, and its logarithms.
-/
import Canon.Lemmas.RiemannSurface.SectorLogarithm

/-!
# Two sheets of a strip merging at east infinity

Where one branch value runs into the point `(1, t)` at the puncture, two sheets of the projection
are a double cover of a half disc.  In a coordinate `z` of the closed upper half-plane without the
origin it is `(z - p) (z + q) / z` with `p, q > 0`, the preimages of the height of the level: one
sheet is the region of large `z`, the other that of large `ζ = -p q / z`, and in both coordinates
the cover is the same expression.  The logarithm of the surface projection is `a log (z - p) +
b log (z + q) - c log z` up to a function real on the axis; on the second sheet it differs from
`c log ζ` by `(a - c) log p + (b - c) log q`, a constant, and terms small with `p` and `q`.

## Main definitions

* `BorderedFloer.Strips.East.doubleCover`: the double cover.
* `BorderedFloer.Strips.East.doubleLog`: the singular part of the logarithm.

## Main results

* `BorderedFloer.Strips.East.exists_doubleCover_eq`: every branch value occurs for one pair
  `(p, q)`.
* `BorderedFloer.Strips.East.doubleLog_eq`: the logarithm on the first sheet.
* `BorderedFloer.Strips.East.doubleLog_swap`: the logarithm on the second sheet.
-/

open Set Filter Metric Complex SectorPuncture
open scoped ComplexConjugate Real Topology

noncomputable section

namespace BorderedFloer.Strips.East

/-- The double cover of the half-plane for which `p` and `-q` lie over the origin. -/
def doubleCover (p q : ℝ) (z : ℂ) : ℂ :=
  z + (q - p : ℝ) - (p * q : ℝ) / z

/-- The singular part of the logarithm of the surface projection on two merging sheets. -/
def doubleLog (p q a b c : ℝ) (z : ℂ) : ℂ :=
  a * upperLog (z - p) + b * upperLog (z + q) - c * upperLog z

variable {p q : ℝ} {z w : ℂ}

/-- The factorisation of the double cover. -/
theorem doubleCover_eq (hz : z ≠ 0) : doubleCover p q z = (z - p) * (z + q) / z := by
  rw [doubleCover]
  field_simp
  push_cast
  ring

/-- The preimages of the origin. -/
theorem doubleCover_eq_zero_iff (hz : z ≠ 0) :
    doubleCover p q z = 0 ↔ z = p ∨ z = -(q : ℂ) := by
  simp [doubleCover_eq hz, hz, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- The second sheet: in the coordinate `-p q / z` the cover is the same. -/
theorem doubleCover_swap (hpq : p * q ≠ 0) (hz : z ≠ 0) :
    doubleCover p q (-((p * q : ℝ) : ℂ) / z) = doubleCover p q z := by
  simp only [doubleCover]
  have : ((p * q : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hpq
  field_simp
  ring

/-- Two points have the same image exactly when they agree or correspond on the two sheets. -/
theorem doubleCover_eq_iff (hz : z ≠ 0) (hw : w ≠ 0) :
    doubleCover p q z = doubleCover p q w ↔ z = w ∨ z * w = -((p * q : ℝ) : ℂ) := by
  rw [← sub_eq_zero, show doubleCover p q z - doubleCover p q w =
    (z - w) * (z * w + ((p * q : ℝ) : ℂ)) / (z * w) by
      simp only [doubleCover]
      field_simp
      ring]
  simp [hz, hw, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- The imaginary part of the double cover. -/
theorem doubleCover_im (p q : ℝ) (z : ℂ) :
    (doubleCover p q z).im = z.im * (1 + p * q / normSq z) := by
  simp [doubleCover, Complex.div_im]
  ring

/-- The upper half-plane goes to the upper half-plane. -/
theorem doubleCover_im_pos (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 < z.im) :
    0 < (doubleCover p q z).im := by
  rw [doubleCover_im]
  exact mul_pos hz (add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg hp hq)
    (normSq_nonneg _)))

/-- The closed upper half-plane goes to itself. -/
theorem doubleCover_im_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z.im) :
    0 ≤ (doubleCover p q z).im := by
  rw [doubleCover_im]
  exact mul_nonneg hz (add_nonneg zero_le_one (div_nonneg (mul_nonneg hp hq) (normSq_nonneg _)))

/-- The boundary goes to the boundary, and only it. -/
theorem doubleCover_im_eq_zero_iff (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (doubleCover p q z).im = 0 ↔ z.im = 0 := by
  rw [doubleCover_im, mul_eq_zero]
  exact or_iff_left (add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mul_nonneg hp hq) (normSq_nonneg _))).ne'

/-- The derivative of the double cover. -/
theorem hasDerivAt_doubleCover (hz : z ≠ 0) :
    HasDerivAt (doubleCover p q) (1 + (p * q : ℝ) / z ^ 2) z := by
  have h := ((hasDerivAt_id z).add_const (((q - p : ℝ) : ℂ))).sub
    ((hasDerivAt_inv hz).const_mul ((p * q : ℝ) : ℂ))
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp [doubleCover, div_eq_mul_inv]

/-- The branch value. -/
theorem doubleCover_branch (hp : 0 < p) (hq : 0 < q) :
    doubleCover p q ((√(p * q) : ℝ) * I) = ⟨q - p, 2 * √(p * q)⟩ := by
  have h0 := (Real.sqrt_pos.2 (mul_pos hp hq)).ne'
  apply Complex.ext
  · simp [doubleCover, Complex.div_re, Complex.mul_re]
  · rw [doubleCover_im]
    simp [Complex.normSq]
    field_simp
    rw [Real.sq_sqrt (mul_pos hp hq).le]
    ring

/-- **Every branch value occurs for exactly one pair of preimages of the origin.** -/
theorem exists_doubleCover_eq {b : ℂ} (hb : 0 < b.im) :
    ∃! pq : ℝ × ℝ, 0 < pq.1 ∧ 0 < pq.2 ∧ pq.2 - pq.1 = b.re ∧ 2 * √(pq.1 * pq.2) = b.im := by
  set s := √(b.re ^ 2 + b.im ^ 2) with hs
  have hs2 : s ^ 2 = b.re ^ 2 + b.im ^ 2 := Real.sq_sqrt (by positivity)
  have hlt : |b.re| < s := by
    rw [hs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  obtain ⟨h1, h2⟩ := abs_lt.1 hlt
  refine ⟨((s - b.re) / 2, (s + b.re) / 2), ⟨by linarith, by linarith, by ring, ?_⟩, ?_⟩
  · rw [show (s - b.re) / 2 * ((s + b.re) / 2) = (b.im / 2) ^ 2 by linarith,
      Real.sqrt_sq (by linarith)]
    ring
  rintro ⟨x, y⟩ ⟨hx, hy, hd, hr⟩
  have hr2 : x * y = (b.im / 2) ^ 2 := by
    rw [← hr]
    field_simp
    rw [Real.sq_sqrt (mul_pos hx hy).le]
  have hsum : (x + y) ^ 2 = s ^ 2 := by
    rw [hs2, ← hd]
    linarith
  rw [pow_left_inj₀ (by positivity) (Real.sqrt_nonneg _) two_ne_zero] at hsum
  exact Prod.ext (by show x = (s - b.re) / 2; linarith) (by show y = (s + b.re) / 2; linarith)

/-- The upper logarithm of a negative multiple of the inverse. -/
theorem upperLog_neg_div {r : ℝ} (hr : 0 < r) (hw : 0 ≤ w.im) (hw0 : w ≠ 0) :
    upperLog (-(r : ℂ) / w) = Real.log r + π * I - upperLog w := by
  obtain ⟨h1, h2⟩ := upperLog_im_mem hw
  have hπ := Real.pi_pos
  have h : exp (Real.log r + π * I - upperLog w) = -(r : ℂ) / w := by
    rw [Complex.exp_sub, Complex.exp_add, exp_pi_mul_I, exp_upperLog hw0, ← ofReal_exp,
      Real.exp_log hr, mul_neg_one]
  rw [← h, upperLog_exp (by simp; linarith) (by simp; linarith)]

/-- **The first sheet**: away from the origin the logarithm is that of the merged chord and two
small terms. -/
theorem doubleLog_eq (a b c : ℝ) (hz : 0 ≤ z.im) (hp : |p| < ‖z‖) (hq : |q| < ‖z‖) :
    doubleLog p q a b c z = ((a + b - c : ℝ) : ℂ) * upperLog z + a * log (1 - p / z) +
      b * log (1 + q / z) := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((abs_nonneg p).trans_lt hp)
  have key : ∀ r : ℝ, |r| < ‖z‖ → upperLog (z + r) = upperLog z + log (1 + r / z) := fun r hr => by
    have hlt : ‖(r : ℂ) / z‖ < 1 := by
      rw [norm_div, norm_real, Real.norm_eq_abs, div_lt_one (norm_pos_iff.2 hz0)]
      exact hr
    have hre : 0 < (1 + (r : ℂ) / z).re := by
      have := neg_abs_le ((r : ℂ) / z).re
      have := abs_re_le_norm ((r : ℂ) / z)
      simp only [add_re, one_re]
      linarith
    rw [← upperLog_mul hz hz0 hre]
    congr 1
    field_simp
  have h1 := key (-p) (by rwa [abs_neg])
  push_cast [← sub_eq_add_neg, neg_div] at h1
  rw [doubleLog, h1, key q hq]
  push_cast
  ring

/-- **The second sheet**: in the coordinate `-p q / z` the logarithm differs by a constant from one
of the same kind. -/
theorem doubleLog_swap (a b c : ℝ) (hp : 0 < p) (hq : 0 < q) (hw : 0 ≤ w.im) (hpw : p < ‖w‖)
    (hqw : q < ‖w‖) :
    doubleLog p q a b c (-((p * q : ℝ) : ℂ) / w) =
      ((a - c) * Real.log p + (b - c) * Real.log q : ℝ) + ((a - c) * π : ℝ) * I +
        c * upperLog w + a * log (1 + q / w) + b * log (1 - p / w) := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hp.trans hpw)
  set ζ : ℂ := -((p * q : ℝ) : ℂ) / w with hζ
  have key : ∀ r : ℝ, |r| < ‖w‖ → 0 < (1 + (r : ℂ) / w).re := fun r hr => by
    have hlt : ‖(r : ℂ) / w‖ < 1 := by
      rw [norm_div, norm_real, Real.norm_eq_abs, div_lt_one (norm_pos_iff.2 hw0)]
      exact hr
    have := neg_abs_le ((r : ℂ) / w).re
    have := abs_re_le_norm ((r : ℂ) / w)
    simp only [add_re, one_re]
    linarith
  have h1 : upperLog (ζ - p) = (Real.log p : ℂ) + π * I + log (1 + q / w) := by
    have hre := key q (by rwa [abs_of_pos hq])
    rw [show ζ - (p : ℂ) = -(p : ℂ) * (1 + q / w) by rw [hζ]; push_cast; ring,
      upperLog_mul (by simp) (neg_ne_zero.2 (ofReal_ne_zero.2 hp.ne')) hre,
      show (-(p : ℂ)) = -(p : ℂ) / 1 from (div_one _).symm,
      upperLog_neg_div hp (by simp) one_ne_zero]
    congr 1
    rw [show upperLog (1 : ℂ) = 0 from Complex.ext (by simp [upperLog_re])
      (upperLog_im_of_pos (by simp) (by simp)), sub_zero]
  have h2 : upperLog (ζ + q) = (Real.log q : ℂ) + log (1 - p / w) := by
    have hre := key (-p) (by rwa [abs_neg, abs_of_pos hp])
    rw [show ζ + (q : ℂ) = (q : ℂ) * (1 + ((-p : ℝ) : ℂ) / w) by rw [hζ]; push_cast; ring,
      upperLog_mul (by simp) (ofReal_ne_zero.2 hq.ne') hre,
      show upperLog (q : ℂ) = (Real.log q : ℂ) from Complex.ext
        (by simp [upperLog_re, abs_of_pos hq])
        (by simpa using upperLog_im_of_pos (z := (q : ℂ)) (by simp) (by simpa using hq))]
    push_cast
    congr 2
    ring
  rw [doubleLog, h1, h2, hζ, upperLog_neg_div (mul_pos hp hq) hw hw0,
    Real.log_mul hp.ne' hq.ne']
  push_cast
  ring

end BorderedFloer.Strips.East
