/-
The profile by which one of two crossing strands is bent into a fold.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Folded profiles

Where two strands are graphs over one line, their crossings are the zeros of the difference of
the graphs.  The cubics `x ^ 3 - 3 x + c` have one zero or three, and a small bump at the fold
`-1` makes or removes two of them there without changing the signs of the slopes.

## Main results

* `FloerLinks.Sweep.exists_isFoldBump`: bumps at the fold.
* `FloerLinks.Sweep.IsFoldBump.deriv_pos`, `FloerLinks.Sweep.IsFoldBump.deriv_neg`: **the
  slopes keep their signs.**
-/

noncomputable section

open Set
open scoped ContDiff

namespace FloerLinks.Sweep

/-- The cubic with folds at `-1` and `1`. -/
def foldCubic (c x : ℝ) : ℝ := x ^ 3 - 3 * x + c

/-- The cubic with a bump `φ` of height `b`. -/
def bentCubic (φ : ℝ → ℝ) (c b x : ℝ) : ℝ := foldCubic c x + b * φ x

/-- The slope of the cubic. -/
theorem hasDerivAt_foldCubic (c x : ℝ) : HasDerivAt (foldCubic c) (3 * x ^ 2 - 3) x := by
  have h := ((hasDerivAt_pow 3 x).sub ((hasDerivAt_id x).const_mul (3 : ℝ))).add_const c
  simpa [show foldCubic c = fun x => x ^ 3 - 3 * x + c from rfl] using h

/-- A bump at the left fold that is flat near it, and so low, at heights within `2 δ`, that it
changes no sign of the slope. -/
structure IsFoldBump (φ : ℝ → ℝ) (w δ : ℝ) : Prop where
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ φ
  /-- The half width is positive. -/
  width_pos : 0 < w
  /-- It is small. -/
  width_le : w ≤ 1 / 4
  /-- The height is positive. -/
  height_pos : 0 < δ
  /-- The height is small. -/
  height_le : δ ≤ 1 / 4
  /-- Its values are between zero and one. -/
  mem_Icc : ∀ x, φ x ∈ Icc (0 : ℝ) 1
  /-- It is one near the fold. -/
  one : ∀ x, |x + 1| ≤ w → φ x = 1
  /-- It is zero away from it. -/
  zero : ∀ x, 2 * w ≤ |x + 1| → φ x = 0
  /-- Its slope is small. -/
  slope : ∀ x, δ * |deriv φ x| < 2 * w

/-- **Bumps at the fold.** -/
theorem exists_isFoldBump {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 4) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ φ δ, IsFoldBump φ w δ ∧ δ ≤ δ₀ := by
  let χ : ContDiffBump (-1 : ℝ) := ⟨w, 2 * w, hw, lt_mul_of_one_lt_left hw one_lt_two⟩
  have hc : Continuous (deriv χ) := (χ.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support χ.hasCompactSupport.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨χ, min δ₀ (min (1 / 4) (w / (C + 1))), ⟨χ.contDiff, hw, hw', ?_, ?_, fun x =>
    ⟨χ.nonneg, χ.le_one⟩, fun x hx => χ.one_of_mem_closedBall ?_, fun x hx => χ.zero_of_le_dist ?_,
    fun x => ?_⟩, min_le_left _ _⟩
  · exact lt_min hδ₀ (lt_min (by norm_num) (by positivity))
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · rwa [Metric.mem_closedBall, Real.dist_eq, sub_neg_eq_add]
  · rwa [Real.dist_eq, sub_neg_eq_add]
  · have h : min δ₀ (min (1 / 4) (w / (C + 1))) * |deriv χ x| ≤ w / (C + 1) * C :=
      mul_le_mul ((min_le_right _ _).trans (min_le_right _ _)) (hC x) (abs_nonneg _) (by positivity)
    have h' : w / (C + 1) * C ≤ w := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hw.le
    exact (lt_add_of_le_of_pos (h.trans h') hw).trans_eq (two_mul _).symm

namespace IsFoldBump

variable {φ : ℝ → ℝ} {w δ : ℝ} (h : IsFoldBump φ w δ) {c b x : ℝ}

include h

/-- Near the fold the slope of the bump vanishes, away from it too. -/
theorem deriv_eq_zero (hx : |x + 1| < w ∨ 2 * w < |x + 1|) : deriv φ x = 0 := by
  have hev : φ =ᶠ[nhds x] fun _ => φ x := by
    have hc : Continuous fun z : ℝ => |z + 1| := by fun_prop
    rcases hx with hx | hx
    · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hx] with z hz
      rw [h.one z hz.le, h.one x hx.le]
    · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hx] with z hz
      rw [h.zero z hz.le, h.zero x hx.le]
  rw [hev.deriv_eq, deriv_const]

/-- The slope of the bent cubic. -/
theorem hasDerivAt (c b x : ℝ) :
    HasDerivAt (bentCubic φ c b) (3 * x ^ 2 - 3 + b * deriv φ x) x :=
  (hasDerivAt_foldCubic c x).add
    (((h.smooth.differentiable (by simp)) x).hasDerivAt.const_mul b)

/-- **Outside the folds the bent cubic rises.** -/
theorem deriv_pos (hb : b ∈ Icc (-(2 * δ)) (2 * δ)) (hx : x < -1 ∨ 1 < x) :
    0 < deriv (bentCubic φ c b) x := by
  rw [(h.hasDerivAt c b x).deriv]
  have hsq : 0 < 3 * x ^ 2 - 3 := by rcases hx with hx | hx <;> nlinarith
  by_cases hflat : |x + 1| < w ∨ 2 * w < |x + 1|
  · rw [h.deriv_eq_zero hflat, mul_zero, add_zero]
    exact hsq
  push Not at hflat
  have hbd : |b * deriv φ x| < 4 * w := by
    rw [abs_mul]
    nlinarith [abs_le.2 ⟨hb.1, hb.2⟩, h.slope x, abs_nonneg (deriv φ x)]
  have hw := h.width_le
  have hw0 := h.width_pos
  have hbig : 4 * w ≤ 3 * x ^ 2 - 3 := by
    rcases hx with hx | hx
    · rw [abs_of_neg (lt_sub_iff_add_lt.1 (hx.trans_le (by norm_num)))] at hflat
      nlinarith [hflat.1, hflat.2]
    · rw [abs_of_pos (add_pos (zero_le_one.trans_lt hx) zero_lt_one)] at hflat
      linarith [hflat.2]
  exact neg_lt_iff_pos_add.1 ((neg_lt.2 (abs_lt.1 hbd).1).trans_le hbig)

/-- **Between the folds it falls.** -/
theorem deriv_neg (hb : b ∈ Icc (-(2 * δ)) (2 * δ)) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv (bentCubic φ c b) x < 0 := by
  rw [(h.hasDerivAt c b x).deriv]
  have hsq : 3 * x ^ 2 - 3 < 0 := by nlinarith [hx.1, hx.2]
  by_cases hflat : |x + 1| < w ∨ 2 * w < |x + 1|
  · rw [h.deriv_eq_zero hflat, mul_zero, add_zero]
    exact hsq
  push Not at hflat
  rw [abs_of_pos (neg_lt_iff_pos_add.1 hx.1)] at hflat
  have hbd : |b * deriv φ x| < 4 * w := by
    rw [abs_mul]
    nlinarith [abs_le.2 ⟨hb.1, hb.2⟩, h.slope x, abs_nonneg (deriv φ x)]
  have hw := h.width_le
  have hw0 := h.width_pos
  have hbig : 3 * x ^ 2 - 3 ≤ -(4 * w) := by nlinarith [hflat.1, hflat.2]
  linarith [(abs_lt.1 hbd).2]

/-- The value at the left fold. -/
theorem apply_left (c b : ℝ) : bentCubic φ c b (-1) = c + 2 + b := by
  simp only [bentCubic, foldCubic, h.one (-1) (by simp [h.width_pos.le])]
  ring

/-- The bump is not seen from `0` on. -/
theorem apply_of_nonneg (hx : 0 ≤ x) : bentCubic φ c b x = foldCubic c x := by
  have hw := h.width_le
  simp [bentCubic, h.zero x (by rw [abs_of_nonneg (add_nonneg hx zero_le_one)]; linarith)]

/-- The bent cubic rises up to the left fold. -/
theorem strictMonoOn_left (hb : b ∈ Icc (-(2 * δ)) (2 * δ)) :
    StrictMonoOn (bentCubic φ c b) (Iic (-1)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun x _ => (h.hasDerivAt c b x).continuousAt.continuousWithinAt) fun x hx => by
    rw [interior_Iic] at hx
    exact h.deriv_pos hb (.inl hx)

/-- It falls between the folds. -/
theorem strictAntiOn_middle (hb : b ∈ Icc (-(2 * δ)) (2 * δ)) :
    StrictAntiOn (bentCubic φ c b) (Icc (-1) 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ => (h.hasDerivAt c b x).continuousAt.continuousWithinAt) fun x hx => by
    rw [interior_Icc] at hx
    exact h.deriv_neg hb hx

/-- It rises from the right fold. -/
theorem strictMonoOn_right (hb : b ∈ Icc (-(2 * δ)) (2 * δ)) :
    StrictMonoOn (bentCubic φ c b) (Ici 1) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x _ => (h.hasDerivAt c b x).continuousAt.continuousWithinAt) fun x hx => by
    rw [interior_Ici] at hx
    exact h.deriv_pos hb (.inr hx)

/-- The greatest value left of the right fold is that at the left one. -/
theorem le_apply_left (hb : b ∈ Icc (-(2 * δ)) (2 * δ)) (hx : x ≤ 1) :
    bentCubic φ c b x ≤ c + 2 + b := by
  rw [← h.apply_left c b]
  rcases le_total x (-1) with hx' | hx'
  · exact (h.strictMonoOn_left hb).monotoneOn hx' self_mem_Iic hx'
  · exact (h.strictAntiOn_middle hb).antitoneOn ⟨le_rfl, by norm_num⟩ ⟨hx', hx⟩ hx'

/-- A zero is simple unless it is at a fold. -/
theorem deriv_ne_zero (hb : b ∈ Icc (-(2 * δ)) (2 * δ)) (hx : x ≠ -1) (hx' : x ≠ 1) :
    deriv (bentCubic φ c b) x ≠ 0 := by
  rcases lt_trichotomy x (-1) with hl | hl | hl
  · exact (h.deriv_pos hb (.inl hl)).ne'
  · exact absurd hl hx
  rcases lt_trichotomy x 1 with hr | hr | hr
  · exact (h.deriv_neg hb ⟨hl, hr⟩).ne
  · exact absurd hr hx'
  · exact (h.deriv_pos hb (.inr hr)).ne'

end IsFoldBump

end FloerLinks.Sweep

end
