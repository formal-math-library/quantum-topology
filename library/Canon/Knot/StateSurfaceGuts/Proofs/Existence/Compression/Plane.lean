/-
The plane picture of a compression along a bigon.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The plane picture of a compression

The sphere of a ball, the side of the old disc left out, is the disc of radius `2`; the collar of
the old disc is the annulus beyond radius `1` and the bigon meets it in a thin strip about the
real axis.  The rim of a new disc is a closed curve made of an arc of a circle about the origin
and of a segment parallel to the axis.  These curves are the levels of `bandLevel`.

## Main definitions

* `SkeinStructure.Guts.bandLevel`: the level of a point.
* `SkeinStructure.Guts.bandCurve`: the curve of a level.

## Main results

* `SkeinStructure.Guts.bandCurve_mem_iff`: which points of a curve lie in a pattern that is the
  strip and `2 d` radial sectors.
-/

open Set Metric
open scoped Real

noncomputable section

namespace SkeinStructure.Guts

/-- The radius of the arc of a level. -/
def bandRadius (s : ℝ) : ℝ :=
  3 / 2 + s / 4

/-- The height of the segment of a level. -/
def bandHeight (ε s : ℝ) : ℝ :=
  ε * (1 / 2 - s / 4)

/-- The angle at which the segment of a level meets its arc. -/
def bandAngle (ε s : ℝ) : ℝ :=
  Real.arcsin (bandHeight ε s / bandRadius s)

/-- The level of a point. -/
def bandLevel (ε : ℝ) (w : ℂ) : ℝ :=
  max (4 * (‖w‖ - 3 / 2)) (4 * (1 / 2 - w.im / ε))

/-- Half the angle of a point of the circle, from `0` to `π`. -/
def halfAngle (z : ℂ) : ℝ :=
  ((-z).arg + π) / 2

/-- The curve of the level `s`, parametrised by the circle: the segment near `1`, the arc on the
rest. -/
def bandCurve (ε : ℝ) (z : ℂ) (s : ℝ) : ℂ :=
  if |z.arg| ≤ 2 * bandAngle ε s then
    ⟨bandRadius s * Real.cos (bandAngle ε s) * (z.arg / (2 * bandAngle ε s)), bandHeight ε s⟩
  else bandRadius s * Complex.exp (halfAngle z * Complex.I)

variable {ε : ℝ}

/-- The radii lie between `1` and `2`. -/
theorem bandRadius_mem {s : ℝ} (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    bandRadius s ∈ Icc (11 / 8 : ℝ) (13 / 8) := by
  simp only [bandRadius, mem_Icc] at *
  constructor <;> linarith [hs.1, hs.2]

/-- The heights are positive and below the width of the strip. -/
theorem bandHeight_mem (hε : 0 < ε) {s : ℝ} (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    bandHeight ε s ∈ Icc (3 / 8 * ε) (5 / 8 * ε) := by
  simp only [bandHeight, mem_Icc] at *
  constructor <;> nlinarith [hs.1, hs.2]

/-- The angle of a level is small and has its sine. -/
theorem bandAngle_spec {d : ℕ} (hd : 0 < d) (hε : 0 < ε) (hεd : ε * d ≤ 1) {s : ℝ}
    (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    0 < bandAngle ε s ∧ 4 * d * bandAngle ε s < π ∧
      bandRadius s * Real.sin (bandAngle ε s) = bandHeight ε s := by
  obtain ⟨hR, -⟩ := bandRadius_mem hs
  obtain ⟨hh, hh'⟩ := bandHeight_mem hε hs
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hq : 0 < bandHeight ε s / bandRadius s := div_pos (by linarith) (by linarith)
  have hq1 : bandHeight ε s / bandRadius s ≤ 5 / 11 * ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h0 : 0 < bandAngle ε s := Real.arcsin_pos.2 hq
  have hsin : Real.sin (bandAngle ε s) = bandHeight ε s / bandRadius s :=
    Real.sin_arcsin (by linarith) (by nlinarith)
  refine ⟨h0, ?_, by rw [hsin]; field_simp [show bandRadius s ≠ 0 by linarith]⟩
  have h2 := Real.mul_le_sin h0.le (Real.arcsin_le_pi_div_two _)
  rw [hsin] at h2
  have h3 : 2 / π * bandAngle ε s ≤ 5 / 11 * ε := h2.trans hq1
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h3
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ d by positivity)]

/-- A point is at most at the level `s` when it is within the arc and above the segment. -/
theorem bandLevel_le_iff (hε : 0 < ε) {w : ℂ} {s : ℝ} :
    bandLevel ε w ≤ s ↔ ‖w‖ ≤ bandRadius s ∧ bandHeight ε s ≤ w.im := by
  have h : (1 / 2 - w.im / ε) * 4 ≤ s ↔ bandHeight ε s ≤ w.im := by
    rw [bandHeight, ← mul_le_mul_iff_right₀ hε]
    have : ε * ((1 / 2 - w.im / ε) * 4) = 2 * ε - 4 * w.im := by field_simp; ring
    rw [this]
    constructor <;> intro h <;> linarith
  rw [bandLevel, max_le_iff, mul_comm _ (1 / 2 - _ : ℝ), h, bandRadius]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- A point is at least at the level `s` when it is beyond the arc or below the segment. -/
theorem le_bandLevel_iff (hε : 0 < ε) {w : ℂ} {s : ℝ} :
    s ≤ bandLevel ε w ↔ bandRadius s ≤ ‖w‖ ∨ w.im ≤ bandHeight ε s := by
  have h : s ≤ (1 / 2 - w.im / ε) * 4 ↔ w.im ≤ bandHeight ε s := by
    rw [bandHeight, ← mul_le_mul_iff_right₀ hε]
    have : ε * ((1 / 2 - w.im / ε) * 4) = 2 * ε - 4 * w.im := by field_simp; ring
    rw [this]
    constructor <;> intro h <;> linarith
  rw [bandLevel, le_max_iff, mul_comm _ (1 / 2 - _ : ℝ), h, bandRadius]
  exact or_congr_left ⟨fun h => by linarith, fun h => by linarith⟩

/-- A point of the circle is the double of its half angle. -/
theorem exp_halfAngle {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (((2 * halfAngle z : ℝ) : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg, hz, Complex.ofReal_one, one_mul] at h
  rw [show 2 * halfAngle z = (-z).arg + π by simp [halfAngle]; ring, Complex.ofReal_add, add_mul,
    Complex.exp_add, h, Complex.exp_pi_mul_I]
  ring

/-- The arccosine of the real part of a point of the circle is the modulus of its argument. -/
theorem arccos_re_eq_abs_arg {z : ℂ} (hz : ‖z‖ = 1) : Real.arccos z.re = |z.arg| := by
  have h : z.re = Real.cos |z.arg| := by
    rw [Real.cos_abs, Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hz]; norm_num)), hz, div_one]
  rw [h, Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z)]

/-- Off the segment the half angle is strictly between the angle of the level and its
supplement. -/
theorem halfAngle_mem {z : ℂ} (hz : ‖z‖ = 1) {η : ℝ} (hη : 0 < η) (hη' : 2 * η ≤ π)
    (h : ¬|z.arg| ≤ 2 * η) : halfAngle z ∈ Ioo η (π - η) := by
  have h1 := Complex.neg_pi_lt_arg (-z)
  have h2 := Complex.arg_le_pi (-z)
  have hre : z.re = Real.cos (2 * halfAngle z) := by
    conv_lhs => rw [← exp_halfAngle hz]
    exact Complex.exp_ofReal_mul_I_re _
  have hlt : z.re < Real.cos (2 * η) := by
    rw [← Real.cos_arccos (x := z.re) (by linarith [(abs_le.1 (hz ▸ Complex.abs_re_le_norm z)).1])
      (by linarith [(abs_le.1 (hz ▸ Complex.abs_re_le_norm z)).2]), arccos_re_eq_abs_arg hz]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (Complex.abs_arg_le_pi z) (not_le.1 h)
  rw [hre] at hlt
  have hh : 2 * halfAngle z = (-z).arg + π := by simp [halfAngle]; ring
  constructor <;> by_contra! hc
  · exact absurd (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hη'
      (show 2 * halfAngle z ≤ 2 * η by linarith)) (not_le.2 hlt)
  · refine absurd ?_ (not_le.2 hlt)
    rw [← Real.cos_two_pi_sub (2 * halfAngle z)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hη' (by linarith)

/-- The sine of an angle between two supplementary ones is larger. -/
theorem sin_lt_sin_of_mem {η φ : ℝ} (hη : 0 ≤ η) (hφ : φ ∈ Ioo η (π - η)) :
    Real.sin η < Real.sin φ := by
  obtain ⟨h1, h2⟩ := hφ
  rcases le_or_gt φ (π / 2) with h | h
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) h h1
  · rw [← Real.sin_pi_sub φ]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)

section Curve

variable {d : ℕ} (hd : 0 < d) (hε : 0 < ε) (hεd : ε * d ≤ 1)
include hd hε hεd

/-- The two parts of a curve. -/
theorem bandCurve_cases {z : ℂ} (hz : ‖z‖ = 1) {s : ℝ} (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (|z.arg| ≤ 2 * bandAngle ε s ∧ (bandCurve ε z s).im = bandHeight ε s ∧
      ‖bandCurve ε z s‖ ≤ bandRadius s) ∨
    (¬|z.arg| ≤ 2 * bandAngle ε s ∧ halfAngle z ∈ Ioo (bandAngle ε s) (π - bandAngle ε s) ∧
      bandCurve ε z s = bandRadius s * Complex.exp (halfAngle z * Complex.I) ∧
      bandHeight ε s < (bandCurve ε z s).im ∧ ‖bandCurve ε z s‖ = bandRadius s) := by
  obtain ⟨hη, hηd, hsin⟩ := bandAngle_spec hd hε hεd hs
  have hR : 0 < bandRadius s := by linarith [(bandRadius_mem hs).1]
  have hηπ : 4 * bandAngle ε s < π := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
    nlinarith
  by_cases h : |z.arg| ≤ 2 * bandAngle ε s
  · refine Or.inl ⟨h, by simp [bandCurve, h], ?_⟩
    simp only [bandCurve, if_pos h]
    have hq : |z.arg / (2 * bandAngle ε s)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * bandAngle ε s), div_le_one (by linarith)]
      exact h
    refine abs_le_of_sq_le_sq' ?_ hR.le |>.2
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only
    rw [← hsin]
    nlinarith [Real.sin_sq_add_cos_sq (bandAngle ε s), abs_le.1 hq,
      mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one _).2 hq)
        (sq_nonneg (bandRadius s * Real.cos (bandAngle ε s)))]
  · have hφ := halfAngle_mem hz hη (by linarith) h
    refine Or.inr ⟨h, hφ, by simp [bandCurve, h], ?_, ?_⟩
    · simp only [bandCurve, if_neg h, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      rw [← hsin]
      exact mul_lt_mul_of_pos_left (sin_lt_sin_of_mem hη.le hφ) hR
    · simp [bandCurve, if_neg h, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR]

/-- The curve of a level has that level. -/
theorem bandLevel_bandCurve {z : ℂ} (hz : ‖z‖ = 1) {s : ℝ} (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    bandLevel ε (bandCurve ε z s) = s := by
  rcases bandCurve_cases hd hε hεd hz hs with ⟨-, hi, hn⟩ | ⟨-, -, -, hi, hn⟩
  · exact le_antisymm ((bandLevel_le_iff hε).2 ⟨hn, hi.ge⟩) ((le_bandLevel_iff hε).2 (Or.inr hi.le))
  · exact le_antisymm ((bandLevel_le_iff hε).2 ⟨hn.le, hi.le⟩)
      ((le_bandLevel_iff hε).2 (Or.inl hn.ge))

/-- The curves are simple and disjoint. -/
theorem injOn_bandCurve :
    InjOn (fun p : ℂ × ℝ => bandCurve ε p.1 p.2)
      (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) := by
  rintro ⟨z, s⟩ ⟨hz, hs⟩ ⟨z', s'⟩ ⟨hz', hs'⟩ h
  rw [mem_sphere_zero_iff_norm] at hz hz'
  dsimp only at h hz hz' hs hs'
  obtain rfl : s = s' := by
    rw [← bandLevel_bandCurve hd hε hεd hz hs, h, bandLevel_bandCurve hd hε hεd hz' hs']
  refine Prod.ext ?_ rfl
  obtain ⟨hη, -, -⟩ := bandAngle_spec hd hε hεd hs
  rcases bandCurve_cases hd hε hεd hz hs with ⟨a, hi, -⟩ | ⟨a, -, e, hi, -⟩ <;>
    rcases bandCurve_cases hd hε hεd hz' hs with ⟨a', hi', -⟩ | ⟨a', -, e', hi', -⟩
  · have hre := congrArg Complex.re h
    simp only [bandCurve, if_pos a, if_pos a'] at hre
    have hc : 0 < Real.cos (bandAngle ε s) := by
      refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ?_⟩
      have := (bandAngle_spec hd hε hεd hs).2.1
      have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
      nlinarith
    have hR : 0 < bandRadius s := by linarith [(bandRadius_mem hs).1]
    have := mul_left_cancel₀ (mul_pos hR hc).ne' hre
    rw [div_left_inj' (by linarith)] at this
    rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I z', hz, hz', this]
  · rw [h] at hi; linarith
  · rw [← h] at hi'; linarith
  · rw [e, e'] at h
    have h2 := congrArg (fun w => w ^ 2) (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
      (by linarith [(bandRadius_mem hs).1] : bandRadius s ≠ 0)) h)
    simp only [← Complex.exp_nat_mul] at h2
    rw [← exp_halfAngle hz, ← exp_halfAngle hz']
    push_cast at h2 ⊢
    simpa [mul_assoc] using h2

/-- Every point of a level is on its curve. -/
theorem exists_bandCurve_eq {w : ℂ} (hw : bandLevel ε w ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ bandCurve ε z (bandLevel ε w) = w := by
  set s := bandLevel ε w with hs
  obtain ⟨hη, hηd, hsin⟩ := bandAngle_spec hd hε hεd hw
  have hR : 0 < bandRadius s := by linarith [(bandRadius_mem hw).1]
  have hηπ : 4 * bandAngle ε s < π := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
    nlinarith
  have hc : 0 < Real.cos (bandAngle ε s) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  obtain ⟨hn, hi⟩ := (bandLevel_le_iff hε).1 hs.ge
  rcases hi.eq_or_lt with hi | hi
  · -- on the segment
    set q := w.re / (bandRadius s * Real.cos (bandAngle ε s)) with hqdef
    have hq : |q| ≤ 1 := by
      rw [hqdef, abs_div, abs_of_pos (mul_pos hR hc), div_le_one (mul_pos hR hc)]
      refine abs_le_of_sq_le_sq ?_ (mul_pos hR hc).le
      have hw2 : w.re * w.re + w.im * w.im ≤ bandRadius s * bandRadius s := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
        exact mul_le_mul hn hn (norm_nonneg _) hR.le
      rw [← hi, ← hsin] at hw2
      nlinarith [Real.sin_sq_add_cos_sq (bandAngle ε s)]
    have habs : |2 * bandAngle ε s * q| ≤ 2 * bandAngle ε s := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * bandAngle ε s)]
      exact mul_le_of_le_one_right (by linarith) hq
    refine ⟨Complex.exp (((2 * bandAngle ε s * q : ℝ) : ℂ) * Complex.I),
      Complex.norm_exp_ofReal_mul_I _, ?_⟩
    have harg : (Complex.exp (((2 * bandAngle ε s * q : ℝ) : ℂ) * Complex.I)).arg =
        2 * bandAngle ε s * q := by
      rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I]
      exact ⟨by linarith [(abs_le.1 habs).1], by linarith [(abs_le.1 habs).2]⟩
    simp only [bandCurve, harg, if_pos habs]
    refine Complex.ext ?_ hi
    simp only [hqdef]
    field_simp
  · -- on the arc
    have hn' : ‖w‖ = bandRadius s := by
      rcases (le_bandLevel_iff hε).1 hs.le with h | h
      · exact le_antisymm hn h
      · linarith
    have him : Real.sin (bandAngle ε s) < Real.sin w.arg := by
      rw [Complex.sin_arg, hn', lt_div_iff₀ hR, mul_comm, hsin]
      exact hi
    have ha0 : 0 ≤ w.arg := Complex.arg_nonneg_iff.2
      (le_trans (by linarith [(bandHeight_mem hε hw).1]) hi.le)
    have hmem : w.arg ∈ Ioo (bandAngle ε s) (π - bandAngle ε s) := by
      constructor <;> by_contra! hc'
      · exact absurd (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) hc') (not_le.2 him)
      · rw [← Real.sin_pi_sub w.arg] at him
        exact absurd (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, Complex.arg_le_pi w]) (by linarith) (by linarith))
          (not_le.2 him)
    set z := Complex.exp (((2 * w.arg : ℝ) : ℂ) * Complex.I) with hzdef
    have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hneg : -z = Complex.exp (((2 * w.arg - π : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, hzdef]
      ring
    have hhalf : halfAngle z = w.arg := by
      rw [halfAngle, hneg, Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [hmem.1], by linarith [hmem.2]⟩]
      ring
    have hna : ¬|z.arg| ≤ 2 * bandAngle ε s := by
      intro hle
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hle
      rw [← arccos_re_eq_abs_arg hz, Real.cos_arccos
        (abs_le.1 (hz ▸ Complex.abs_re_le_norm z)).1 (abs_le.1 (hz ▸ Complex.abs_re_le_norm z)).2,
        hzdef, Complex.exp_ofReal_mul_I_re] at hcos
      rcases le_or_gt (2 * w.arg) π with h | h
      · exact absurd (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) h
          (by linarith [hmem.1] : 2 * bandAngle ε s < 2 * w.arg)) (not_lt.2 hcos)
      · rw [← Real.cos_two_pi_sub (2 * w.arg)] at hcos
        exact absurd (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith)
          (by linarith : 2 * π - 2 * w.arg ≤ π)
          (by linarith [hmem.2] : 2 * bandAngle ε s < 2 * π - 2 * w.arg)) (not_lt.2 hcos)
    refine ⟨z, hz, ?_⟩
    simp only [bandCurve, if_neg hna, hhalf, ← hn']
    exact Complex.norm_mul_exp_arg_mul_I w

/-- The curves depend continuously on their parameters. -/
theorem continuousOn_bandCurve :
    ContinuousOn (fun p : ℂ × ℝ => bandCurve ε p.1 p.2)
      (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) := by
  have hRc : Continuous bandRadius := by unfold bandRadius; fun_prop
  have hhc : Continuous (bandHeight ε) := by unfold bandHeight; fun_prop
  have hac : ContinuousOn (bandAngle ε) (Icc (-1 / 2) (1 / 2)) :=
    Real.continuous_arcsin.comp_continuousOn
      (hhc.continuousOn.div hRc.continuousOn fun s hs => by linarith [(bandRadius_mem hs).1])
  set W : Set (ℂ × ℝ) := sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2) with hW
  have hWc : IsClosed W := isClosed_sphere.prod isClosed_Icc
  have hη : ContinuousOn (fun p : ℂ × ℝ => 2 * bandAngle ε p.2) W :=
    continuousOn_const.mul (hac.comp continuousOn_snd fun p hp => hp.2)
  have habs : ∀ p ∈ W, |p.1.arg| = Real.arccos p.1.re := fun p hp =>
    (arccos_re_eq_abs_arg (mem_sphere_zero_iff_norm.1 hp.1)).symm
  have hf : ContinuousOn (fun p : ℂ × ℝ => Real.arccos p.1.re) W :=
    (Real.continuous_arccos.comp (Complex.continuous_re.comp continuous_fst)).continuousOn
  have small : ∀ p ∈ W, 2 * bandAngle ε p.2 < π := fun p hp => by
    have := (bandAngle_spec hd hε hεd hp.2).2.1
    have := (bandAngle_spec hd hε hεd hp.2).1
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
    nlinarith
  set W₁ := {p | p ∈ W ∧ Real.arccos p.1.re ≤ 2 * bandAngle ε p.2} with hW₁
  set W₂ := {p | p ∈ W ∧ 2 * bandAngle ε p.2 ≤ Real.arccos p.1.re} with hW₂
  have hsplit : W = W₁ ∪ W₂ := by
    ext p
    exact ⟨fun hp => (le_total _ _).imp (⟨hp, ·⟩) (⟨hp, ·⟩), fun h => h.elim And.left And.left⟩
  rw [hsplit]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hWc.isClosed_le hf hη)
    (hWc.isClosed_le hη hf)
  · have harg : ContinuousOn (fun p : ℂ × ℝ => p.1.arg) W₁ := fun p hp => by
      refine ((Complex.continuousAt_arg ?_).comp continuous_fst.continuousAt).continuousWithinAt
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨fun h => ?_, norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hp.1.1]; norm_num)⟩
      have := hp.2
      rw [← habs p hp.1, h, abs_of_pos Real.pi_pos] at this
      linarith [small p hp.1]
    have hmap : MapsTo Prod.snd W₁ (Icc (-1 / 2 : ℝ) (1 / 2)) := fun p hp => hp.1.2
    have hcurve : EqOn (fun p : ℂ × ℝ => bandCurve ε p.1 p.2)
        (fun p => ((bandRadius p.2 * Real.cos (bandAngle ε p.2) *
          (p.1.arg / (2 * bandAngle ε p.2)) : ℝ) : ℂ) + (bandHeight ε p.2 : ℝ) * Complex.I) W₁ :=
      fun p hp => by
        simp only [bandCurve, if_pos ((habs p hp.1).trans_le hp.2)]
        exact Complex.mk_eq_add_mul_I _ _
    refine ContinuousOn.congr ?_ hcurve
    refine ContinuousOn.add (Complex.continuous_ofReal.comp_continuousOn ?_)
      ((Complex.continuous_ofReal.comp_continuousOn
        (hhc.comp_continuousOn continuousOn_snd)).mul continuousOn_const)
    exact ((hRc.comp_continuousOn continuousOn_snd).mul
      (Real.continuous_cos.comp_continuousOn (hac.comp continuousOn_snd hmap))).mul
      (harg.div (hη.mono fun p hp => hp.1) fun p hp => by
        linarith [(bandAngle_spec hd hε hεd hp.1.2).1])
  · have hhalf : ContinuousOn (fun p : ℂ × ℝ => halfAngle p.1) W₂ := fun p hp => by
      refine (((Complex.continuousAt_arg ?_).comp
        continuous_fst.neg.continuousAt).continuousWithinAt.add continuousWithinAt_const
          ).div_const 2
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨fun h => ?_, neg_ne_zero.2
        (norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hp.1.1]; norm_num))⟩
      obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.1 h
      simp at hre him
      have h1 : p.1.re = 1 := by
        have := mem_sphere_zero_iff_norm.1 hp.1.1
        rw [← Complex.re_add_im p.1, him] at this
        simpa [abs_of_pos hre] using this
      have := hp.2
      rw [h1, Real.arccos_one] at this
      linarith [(bandAngle_spec hd hε hεd hp.1.2).1]
    have hcurve : EqOn (fun p : ℂ × ℝ => bandCurve ε p.1 p.2)
        (fun p => (bandRadius p.2 : ℂ) * Complex.exp (halfAngle p.1 * Complex.I)) W₂ := by
      intro p hp
      by_cases h : |p.1.arg| ≤ 2 * bandAngle ε p.2
      · -- at the seam both formulas give the end of the segment
        obtain ⟨hη0, -, hsin⟩ := bandAngle_spec hd hε hεd hp.1.2
        have hz := mem_sphere_zero_iff_norm.1 hp.1.1
        have heq : |p.1.arg| = 2 * bandAngle ε p.2 := le_antisymm h (habs p hp.1 ▸ hp.2)
        have hπ := small p hp.1
        simp only [bandCurve, if_pos h]
        rcases eq_or_eq_neg_of_abs_eq heq with e | e
        · have hneg : -p.1 = Complex.exp (((2 * bandAngle ε p.2 - π : ℝ) : ℂ) * Complex.I) := by
            conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.1, hz, e, Complex.ofReal_one, one_mul]
            rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
            ring
          have hh : halfAngle p.1 = bandAngle ε p.2 := by
            rw [halfAngle, hneg, Complex.exp_mul_I,
              Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
            ring
          rw [hh, e, div_self (by linarith)]
          apply Complex.ext <;>
            simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hsin]
        · have hneg : -p.1 = Complex.exp (((π - 2 * bandAngle ε p.2 : ℝ) : ℂ) * Complex.I) := by
            conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.1, hz, e, Complex.ofReal_one, one_mul]
            rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I,
              Complex.ofReal_neg, neg_mul, Complex.exp_neg]
            field_simp
          have hh : halfAngle p.1 = π - bandAngle ε p.2 := by
            rw [halfAngle, hneg, Complex.exp_mul_I,
              Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
            ring
          rw [hh, e, neg_div, div_self (by linarith)]
          apply Complex.ext <;>
            simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub,
              Real.cos_pi_sub, hsin, -Complex.ofReal_sub]
      · simp only [bandCurve, if_neg h]
    refine ContinuousOn.congr ?_ hcurve
    exact (Complex.continuous_ofReal.comp_continuousOn (hRc.comp_continuousOn continuousOn_snd)).mul
      ((Complex.continuous_ofReal.comp_continuousOn hhalf).mul continuousOn_const).cexp

/-- In a pattern that holds the strip and, above the axis in the collar, the sectors where
`cos (2 d φ) ≥ 0`, the curve of a level lies over the `d` arcs of the circle where
`re (z ^ d) ≥ 0`. -/
theorem bandCurve_mem_iff {A : Set ℂ} (hstrip : ∀ w : ℂ, ‖w‖ ≤ 2 → |w.im| ≤ ε → w ∈ A)
    (hcollar : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 → 0 ≤ w.im →
      (w ∈ A ↔ 0 ≤ Real.cos (2 * d * w.arg)))
    {z : ℂ} (hz : ‖z‖ = 1) {s : ℝ} (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    bandCurve ε z s ∈ A ↔ 0 ≤ (z ^ d).re := by
  obtain ⟨hR1, hR2⟩ := bandRadius_mem hs
  obtain ⟨hh1, hh2⟩ := bandHeight_mem hε hs
  obtain ⟨hη, hηd, hsin⟩ := bandAngle_spec hd hε hεd hs
  rcases bandCurve_cases hd hε hεd hz hs with ⟨h, hi, hn⟩ | ⟨-, hφ, he, hi, hn⟩
  · refine iff_of_true (hstrip _ (by linarith) ?_) ?_
    · rw [hi, abs_of_pos (by linarith)]
      linarith
    · rw [← Complex.norm_mul_exp_arg_mul_I z, hz, Complex.ofReal_one, one_mul,
        ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
      have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have := abs_le.1 h
      refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;> nlinarith
  · have harg : (bandCurve ε z s).arg = halfAngle z := by
      rw [he, Complex.exp_mul_I,
        Complex.arg_mul_cos_add_sin_mul_I (by linarith)
          ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩]
    rw [hcollar _ (by linarith) (by linarith) (by linarith), harg]
    conv_rhs => rw [← exp_halfAngle hz, ← Complex.exp_nat_mul, ← mul_assoc,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [show (2 : ℝ) * d * halfAngle z = d * (2 * halfAngle z) by ring]

end Curve

/-- The points at most at one level form a convex set. -/
theorem convex_bandLevel_le (hε : 0 < ε) (s : ℝ) : Convex ℝ {w : ℂ | bandLevel ε w ≤ s} := by
  simp only [bandLevel_le_iff hε]
  refine Convex.inter (s := {w : ℂ | ‖w‖ ≤ bandRadius s}) ?_
    (convex_halfSpace_ge Complex.imLm.isLinear _)
  rw [show {w : ℂ | ‖w‖ ≤ bandRadius s} = closedBall 0 (bandRadius s) by ext w; simp]
  exact convex_closedBall _ _

/-- The closed annulus between two positive radii is connected. -/
theorem isPreconnected_annulus {a b : ℝ} (ha : 0 < a) :
    IsPreconnected {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} := by
  have : {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Icc a b ×ˢ univ) := by
    ext w
    constructor
    · exact fun hw => ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      rw [mem_ofPred_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hp.1])]
      exact hp
  rw [this]
  exact (isPreconnected_Icc.prod isPreconnected_univ).image _ (by fun_prop)

/-- An annulus and a convex part of its disc that meets it form a connected set. -/
theorem isPreconnected_annulus_union {a b : ℝ} (ha : 0 < a) {K : Set ℂ} (hK : Convex ℝ K)
    (h : (K ∩ {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}).Nonempty) :
    IsPreconnected ({w | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} ∪ K) :=
  let ⟨p, hpK, hpA⟩ := h
  IsPreconnected.union p hpA hpK (isPreconnected_annulus ha) hK.isPreconnected

/-- The part of the disc of radius `2` at least at one level is connected. -/
theorem isPreconnected_le_bandLevel (hε : 0 < ε) {s : ℝ} (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    IsPreconnected {w : ℂ | ‖w‖ ≤ 2 ∧ s ≤ bandLevel ε w} := by
  obtain ⟨hR, hR'⟩ := bandRadius_mem hs
  have hh := bandHeight_mem hε hs
  have : {w : ℂ | ‖w‖ ≤ 2 ∧ s ≤ bandLevel ε w} = {w | bandRadius s ≤ ‖w‖ ∧ ‖w‖ ≤ 2} ∪
      (closedBall 0 2 ∩ {w | w.im ≤ bandHeight ε s}) := by
    ext w
    simp only [mem_ofPred_eq, le_bandLevel_iff hε, mem_union, mem_inter_iff,
      mem_closedBall_zero_iff]
    tauto
  rw [this]
  refine isPreconnected_annulus_union (by linarith)
    ((convex_closedBall 0 2).inter (convex_halfSpace_le Complex.imLm.isLinear _))
    ⟨(bandRadius s : ℂ), ⟨?_, ?_⟩, ?_⟩
  all_goals simp [abs_of_pos (show 0 < bandRadius s by linarith)]
  all_goals linarith [hh.1]

/-- The part between the two bands and the outer circle is connected. -/
theorem isPreconnected_middle (hε : 0 < ε) {s : ℝ} (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    IsPreconnected {w : ℂ | ‖w‖ ≤ 2 ∧ s ≤ bandLevel ε w ∧ s ≤ bandLevel ε (-w)} := by
  obtain ⟨hR, hR'⟩ := bandRadius_mem hs
  have hh := bandHeight_mem hε hs
  have : {w : ℂ | ‖w‖ ≤ 2 ∧ s ≤ bandLevel ε w ∧ s ≤ bandLevel ε (-w)} =
      {w | bandRadius s ≤ ‖w‖ ∧ ‖w‖ ≤ 2} ∪ (closedBall 0 2 ∩
        ({w | w.im ≤ bandHeight ε s} ∩ {w | -bandHeight ε s ≤ w.im})) := by
    ext w
    simp only [mem_ofPred_eq, le_bandLevel_iff hε, mem_union, mem_inter_iff,
      mem_closedBall_zero_iff, norm_neg, Complex.neg_im, neg_le]
    tauto
  rw [this]
  refine isPreconnected_annulus_union (by linarith)
    ((convex_closedBall 0 2).inter ((convex_halfSpace_le Complex.imLm.isLinear _).inter
      (convex_halfSpace_ge Complex.imLm.isLinear _))) ⟨(bandRadius s : ℂ), ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals simp [abs_of_pos (show 0 < bandRadius s by linarith)]
  all_goals linarith [hh.1]

end SkeinStructure.Guts

end
