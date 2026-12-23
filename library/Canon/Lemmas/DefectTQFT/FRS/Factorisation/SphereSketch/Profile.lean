/-
The profiles of the columns in the drawing of the sphere with two bulk insertions.
-/
import Canon.Lemmas.Analysis.SmoothReparametrisation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The profiles of the columns over the two-point sphere

A point `(η, x, y)` of the sphere times the line is drawn at the place `x + shear η` on the level
`y`, the height `η` being its depth.  A column stands over the segment from its pole to its slot,
at the height `height g` over the point `g` of the segment.  The shear carries the upper column
left of the lower one by twice `scale * gap g`.

## Main results

* `DefectTQFT.FRS.SphereSketch.shear_of_le`, `DefectTQFT.FRS.SphereSketch.shear_of_neg_le`: far
  from the slice the shear is linear.
* `DefectTQFT.FRS.SphereSketch.deriv_shear_neg`, `DefectTQFT.FRS.SphereSketch.deriv_shear_pos`:
  the shear decreases away from the slice.
* `DefectTQFT.FRS.SphereSketch.shear_sub_shear`, `DefectTQFT.FRS.SphereSketch.gap_pos`: the two
  columns are apart.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The size of the frames. -/
def scale : ℝ :=
  1 / 100

theorem scale_pos : 0 < scale := by
  norm_num [scale]

/-- The height of a column over the point `g` of its segment: `1 - g` up to the middle, then down
to the slice with contact of infinite order at `g = 1`. -/
def height (g : ℝ) : ℝ :=
  (1 - smoothStep (1 / 2) (3 / 4) g) * (1 - g) +
    smoothStep (1 / 2) (3 / 4) g * (expNegInvGlue (1 - g) / 8)

theorem contDiff_height : ContDiff ℝ ∞ height :=
  ((contDiff_const.sub (contDiff_smoothStep _ _)).mul (contDiff_const.sub contDiff_id)).add
    ((contDiff_smoothStep _ _).mul
      ((expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div_const _))

theorem height_of_le {g : ℝ} (h : g ≤ 1 / 2) : height g = 1 - g := by
  rw [height, smoothStep_of_le (by norm_num) h]
  ring

theorem height_of_ge {g : ℝ} (h : 1 ≤ g) : height g = 0 := by
  rw [height, smoothStep_of_ge (by norm_num) (by linarith),
    expNegInvGlue.zero_of_nonpos (by linarith)]
  ring

theorem height_pos {g : ℝ} (h : g < 1) : 0 < height g := by
  have h0 : 0 ≤ smoothStep (1 / 2) (3 / 4) g := smoothTransition.nonneg _
  have h1 : smoothStep (1 / 2) (3 / 4) g ≤ 1 := smoothTransition.le_one _
  have hE := expNegInvGlue.pos_of_pos (sub_pos.2 h)
  rcases h1.eq_or_lt with e | e
  · rw [height, e]
    linarith
  · rw [height]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 e) (sub_pos.2 h))
      (mul_nonneg h0 (by positivity))

theorem height_nonneg (g : ℝ) : 0 ≤ height g := by
  rcases lt_or_ge g 1 with h | h
  exacts [(height_pos h).le, (height_of_ge h).ge]

theorem expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  rw [expNegInvGlue]
  split_ifs with h
  · exact zero_le_one
  · exact exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (le_of_lt (not_le.1 h))))

theorem height_lt_one {g : ℝ} (h : 0 < g) : height g < 1 := by
  rcases le_or_gt g (1 / 2) with h2 | h2
  · rw [height_of_le h2]
    linarith
  have h0 : 0 ≤ smoothStep (1 / 2) (3 / 4) g := smoothTransition.nonneg _
  have h1 : smoothStep (1 / 2) (3 / 4) g ≤ 1 := smoothTransition.le_one _
  have hE := expNegInvGlue_le_one (1 - g)
  rw [height]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 - g ≤ 1 / 2 by linarith) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left (show expNegInvGlue (1 - g) / 8 ≤ 1 / 8 by linarith) h0]

/-- `1` from `1 / 2` on, `0` up to `1 / 4`. -/
def outer (η : ℝ) : ℝ :=
  smoothStep (1 / 4) (1 / 2) η

theorem contDiff_outer : ContDiff ℝ ∞ outer :=
  contDiff_smoothStep _ _

theorem outer_of_le {η : ℝ} (h : η ≤ 1 / 4) : outer η = 0 :=
  smoothStep_of_le (by norm_num) h

theorem outer_of_ge {η : ℝ} (h : 1 / 2 ≤ η) : outer η = 1 :=
  smoothStep_of_ge (by norm_num) h

theorem outer_mem (η : ℝ) : outer η ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem deriv_outer_nonneg (η : ℝ) : 0 ≤ deriv outer η :=
  (monotone_smoothStep (by norm_num)).deriv_nonneg

theorem deriv_outer_of_lt {η : ℝ} (h : η < 1 / 4) : deriv outer η = 0 := by
  have : outer =ᶠ[𝓝 η] fun _ => (0 : ℝ) :=
    (eventually_lt_nhds h).mono fun x hx => outer_of_le hx.le
  rw [this.deriv_eq, deriv_const]

theorem deriv_outer_of_gt {η : ℝ} (h : 1 / 2 < η) : deriv outer η = 0 := by
  have : outer =ᶠ[𝓝 η] fun _ => (1 : ℝ) :=
    (eventually_gt_nhds h).mono fun x hx => outer_of_ge hx.le
  rw [this.deriv_eq, deriv_const]

/-- The even part of the shear: `η ^ 2` near the slice and `|η|` far from it. -/
def bend (η : ℝ) : ℝ :=
  η ^ 2 + (η - η ^ 2) * outer η + (-η - η ^ 2) * outer (-η)

/-- Its odd part: `0` near the slice and `η` far from it. -/
def odd (η : ℝ) : ℝ :=
  η * (outer η + outer (-η))

/-- The shear of the drawing. -/
def shear (η : ℝ) : ℝ :=
  -2 * bend η - scale * odd η

theorem contDiff_shear : ContDiff ℝ ∞ shear := by
  have h1 : ContDiff ℝ ∞ fun η : ℝ => outer (-η) := contDiff_outer.comp contDiff_neg
  exact (contDiff_const.mul ((((contDiff_id.pow 2).add
    ((contDiff_id.sub (contDiff_id.pow 2)).mul contDiff_outer))).add
    ((contDiff_neg.sub (contDiff_id.pow 2)).mul h1))).sub
      (contDiff_const.mul (contDiff_id.mul (contDiff_outer.add h1)))

theorem shear_of_le {η : ℝ} (h : 1 / 2 ≤ η) : shear η = -(2 + scale) * η := by
  rw [shear, bend, odd, outer_of_ge h, outer_of_le (show -η ≤ 1 / 4 by linarith)]
  ring

theorem shear_of_neg_le {η : ℝ} (h : η ≤ -(1 / 2)) : shear η = (2 - scale) * η := by
  rw [shear, bend, odd, outer_of_ge (show 1 / 2 ≤ -η by linarith),
    outer_of_le (show η ≤ 1 / 4 by linarith)]
  ring

theorem shear_zero : shear 0 = 0 := by
  simp [shear, bend, odd]

theorem odd_nonneg {η : ℝ} (h : 0 ≤ η) : 0 ≤ odd η :=
  mul_nonneg h (add_nonneg (outer_mem η).1 (outer_mem (-η)).1)

theorem shear_sub_shear (η : ℝ) : shear (-η) - shear η = 2 * scale * odd η := by
  simp only [shear, bend, odd, neg_neg]
  ring

/-- The derivative of the shear. -/
def shearRate (η : ℝ) : ℝ :=
  -2 * (2 * η + (1 - 2 * η) * outer η + (η - η ^ 2) * deriv outer η +
      (-1 - 2 * η) * outer (-η) - (-η - η ^ 2) * deriv outer (-η)) -
    scale * (outer η + outer (-η) + η * (deriv outer η - deriv outer (-η)))

theorem hasDerivAt_shear (η : ℝ) : HasDerivAt shear (shearRate η) η := by
  have ho : ∀ x, HasDerivAt outer (deriv outer x) x := fun x =>
    (contDiff_outer.differentiable (by simp) x).hasDerivAt
  have hn : HasDerivAt (fun x : ℝ => outer (-x)) (-deriv outer (-η)) η := by
    simpa [Function.comp_def] using (ho (-η)).comp η (hasDerivAt_neg η)
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * η) η := by
    simpa using hasDerivAt_pow 2 η
  refine ((((h2.add (((hasDerivAt_id' η).sub h2).mul (ho η))).add
    (((hasDerivAt_neg η).sub h2).mul hn)).const_mul (-2)).sub
      (((hasDerivAt_id' η).mul ((ho η).add hn)).const_mul scale)).congr_deriv ?_
  simp only [shearRate, Pi.add_apply, Pi.sub_apply]
  ring

theorem deriv_shear (η : ℝ) : deriv shear η = shearRate η :=
  (hasDerivAt_shear η).deriv

theorem deriv_shear_zero : deriv shear 0 = 0 := by
  rw [deriv_shear, shearRate, outer_of_le (by norm_num), neg_zero,
    deriv_outer_of_lt (by norm_num : (0 : ℝ) < 1 / 4), outer_of_le (by norm_num)]
  ring

/-- Away from the slice, upwards, the shear decreases. -/
theorem deriv_shear_neg {η : ℝ} (h : 0 < η) : deriv shear η < 0 := by
  rw [deriv_shear, shearRate, outer_of_le (show -η ≤ 1 / 4 by linarith),
    deriv_outer_of_lt (show -η < 1 / 4 by linarith)]
  have hε := scale_pos
  have hd := deriv_outer_nonneg η
  obtain ⟨h0, h1⟩ := outer_mem η
  rcases le_or_gt η (1 / 2) with h2 | h2
  · have : 0 ≤ (η - η ^ 2) * deriv outer η := mul_nonneg (by nlinarith) hd
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * η by linarith) h0,
      mul_nonneg hε.le (mul_nonneg h.le hd), mul_nonneg hε.le h0]
  · rw [deriv_outer_of_gt h2, outer_of_ge h2.le]
    linarith

/-- Away from the slice, downwards, the shear decreases. -/
theorem deriv_shear_pos {η : ℝ} (h : η < 0) : 0 < deriv shear η := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ η = -u := ⟨-η, by linarith, (neg_neg η).symm⟩
  rw [deriv_shear, shearRate, neg_neg, outer_of_le (show -u ≤ 1 / 4 by linarith),
    deriv_outer_of_lt (show -u < 1 / 4 by linarith)]
  have hε : scale = 1 / 100 := rfl
  have hd := deriv_outer_nonneg u
  obtain ⟨h0, h1⟩ := outer_mem u
  rcases le_or_gt u (1 / 2) with h2 | h2
  · rcases le_or_gt u (1 / 4) with h4 | h4
    · rw [outer_of_le h4]
      nlinarith [mul_nonneg (show 0 ≤ u - u ^ 2 by nlinarith) hd, mul_nonneg hu.le hd]
    · nlinarith [mul_nonneg (show 0 ≤ 2 * (u - u ^ 2) - u / 100 by nlinarith) hd,
        mul_nonneg (show 0 ≤ 1 - 2 * u by linarith) h0]
  · rw [deriv_outer_of_gt h2, outer_of_ge h2.le]
    linarith

/-- Half the distance of the two columns over the point `g`, in units of `scale`. -/
def gap (g : ℝ) : ℝ :=
  g + odd (height g)

theorem contDiff_gap : ContDiff ℝ ∞ gap :=
  contDiff_id.add (contDiff_height.mul
    ((contDiff_outer.comp contDiff_height).add (contDiff_outer.comp contDiff_height.neg)))

theorem gap_of_le {g : ℝ} (h : g ≤ 1 / 2) : gap g = 1 := by
  rw [gap, odd, height_of_le h, outer_of_ge (show 1 / 2 ≤ 1 - g by linarith),
    outer_of_le (show -(1 - g) ≤ 1 / 4 by linarith)]
  ring

theorem gap_pos (g : ℝ) : 0 < gap g := by
  rcases le_or_gt g (1 / 2) with h | h
  · rw [gap_of_le h]
    exact one_pos
  · exact add_pos_of_pos_of_nonneg (by linarith) (odd_nonneg (height_nonneg g))

/-- The place of a column over the point `g`, in units of `scale` over the pole. -/
theorem slot_shear_sub (g : ℝ) :
    3 * scale * g + shear (-height g) - (scale * g + shear (height g)) =
      2 * scale * gap g := by
  have := shear_sub_shear (height g)
  rw [gap]
  linarith

end DefectTQFT.FRS.SphereSketch

end
