/-
The profiles of the map that folds a cap column onto half of a band around a loop.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Profiles of the fold of a column

A cap of width `r` of the round sphere has the height `ζ ∈ (-r, 1]`; below the equator it is a half
band with coordinate `band r ζ = -2 ζ / r`.  Three profiles in `ζ` describe the fold of the column
over the cap onto half of the band times `[-1, 1]`: the distance from the loop, the height and the
weight of the straight part.  From the band coordinate `1 / 4` on all of them are those of the
identity, and from `ζ = 1 / 2` on the first two are a sixteenth of the distance `√(1 - ζ²)` from
the axis, shrunk into the disc of radius `1 / 2`, and the third is `0`.  A fourth one, the ledge,
is a positive part which is smooth as long as its second argument is positive.

## Main definitions

* `DefectTQFT.FRS.CircleFold.gap`, `DefectTQFT.FRS.CircleFold.rise`,
  `DefectTQFT.FRS.CircleFold.straight`, `DefectTQFT.FRS.CircleFold.ledge`: the profiles.
-/

open Real Set Filter
open scoped Topology ContDiff

noncomputable section

namespace DefectTQFT.FRS.CircleFold

/-- The coordinate in the band of the height `ζ` below the equator. -/
def band (r ζ : ℝ) : ℝ :=
  -2 * ζ / r

/-- The square of the distance from the axis: `1 - ζ²` from `ζ = 1 / 2` on, decreasing below. -/
def poleSq (ζ : ℝ) : ℝ :=
  (1 - ζ) * (3 / 2 + smoothTransition (4 * ζ - 1) * (ζ - 1 / 2))

/-- The radius about the new core: a sixteenth of the distance from the axis, shrunk into the
disc of radius `1 / 2`. -/
def poleRadius (ζ : ℝ) : ℝ :=
  √(poleSq ζ) / (2 * √(256 + √(poleSq ζ) ^ 2))

/-- The distance from the loop. -/
def gap (r ζ : ℝ) : ℝ :=
  poleRadius ζ + smoothTransition (8 * band r ζ - 1) * (band r ζ - poleRadius ζ)

/-- The height. -/
def rise (ζ : ℝ) : ℝ :=
  1 - smoothTransition (2 * ζ) * (1 - poleRadius ζ)

/-- The weight of the straight part. -/
def straight (r ζ : ℝ) : ℝ :=
  smoothTransition (4 * band r ζ)

/-- The positive part of `x`, cut off smoothly where it is below `w / 4`. -/
def ledge (x w : ℝ) : ℝ :=
  max x 0 * (1 - smoothTransition (w / max x 0 - 4))

variable {r ζ ζ' x x' w : ℝ}

theorem poleSq_of_half_le (h : 1 / 2 ≤ ζ) : poleSq ζ = 1 - ζ ^ 2 := by
  rw [poleSq, smoothTransition.one_of_one_le (by linarith)]
  ring

theorem lift_pos (ζ : ℝ) : 5 / 4 ≤ 3 / 2 + smoothTransition (4 * ζ - 1) * (ζ - 1 / 2) := by
  rcases le_or_gt ζ (1 / 4) with h0 | h0
  · rw [smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · nlinarith [mul_nonneg (smoothTransition.nonneg (4 * ζ - 1)) (sub_nonneg.2 h0.le),
      smoothTransition.le_one (4 * ζ - 1)]

theorem poleSq_nonneg (h : ζ ≤ 1) : 0 ≤ poleSq ζ :=
  mul_nonneg (by linarith) (by linarith [lift_pos ζ])

theorem poleSq_pos (h : ζ < 1) : 0 < poleSq ζ :=
  mul_pos (by linarith) (by linarith [lift_pos ζ])

theorem poleSq_le (h : -1 ≤ ζ) (h' : ζ ≤ 1) : poleSq ζ ≤ 4 := by
  have h1 : 3 / 2 + smoothTransition (4 * ζ - 1) * (ζ - 1 / 2) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show ζ - 1 / 2 ≤ 1 / 2 by linarith)
      (smoothTransition.nonneg (4 * ζ - 1)), smoothTransition.le_one (4 * ζ - 1)]
  calc poleSq ζ ≤ 2 * 2 := mul_le_mul (by linarith) h1 (by linarith [lift_pos ζ]) (by norm_num)
    _ = 4 := by norm_num

theorem poleSq_strictAnti (h : ζ < ζ') (h' : ζ' ≤ 1) : poleSq ζ' < poleSq ζ := by
  set T := smoothTransition (4 * ζ - 1)
  set T' := smoothTransition (4 * ζ' - 1) with hT'
  have hL := lift_pos ζ
  have hle : T ≤ T' := smoothTransition.monotone (by linarith)
  have h1 : 0 ≤ (1 - ζ') * ((T' - T) * (1 / 2 - ζ)) := by
    refine mul_nonneg (by linarith) ?_
    rcases le_or_gt ζ (1 / 2) with h0 | h0
    · exact mul_nonneg (by linarith) (by linarith)
    · have e : T = 1 := smoothTransition.one_of_one_le (by linarith)
      have e' : T' = 1 := smoothTransition.one_of_one_le (by linarith)
      rw [e, e', sub_self, zero_mul]
  have h2 : (1 - ζ') * T' < 5 / 4 := by
    rcases le_or_gt ζ' (1 / 4) with h0 | h0
    · rw [hT', smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    · nlinarith [smoothTransition.le_one (4 * ζ' - 1), smoothTransition.nonneg (4 * ζ' - 1)]
  show (1 - ζ') * (3 / 2 + T' * (ζ' - 1 / 2)) < (1 - ζ) * (3 / 2 + T * (ζ - 1 / 2))
  nlinarith [mul_pos (sub_pos.2 h)
    (show 0 < 3 / 2 + T * (ζ - 1 / 2) - (1 - ζ') * T' by linarith)]

theorem poleRadius_nonneg (ζ : ℝ) : 0 ≤ poleRadius ζ :=
  div_nonneg (sqrt_nonneg _) (by positivity)

theorem poleRadius_pos (h : ζ < 1) : 0 < poleRadius ζ :=
  div_pos (sqrt_pos.2 (poleSq_pos h)) (by positivity)

theorem poleRadius_lt (h : -1 ≤ ζ) : poleRadius ζ < 1 / 8 := by
  have h1 : √(poleSq ζ) ≤ 2 := by
    rcases le_or_gt ζ 1 with h' | h'
    · exact sqrt_le_iff.2 ⟨by norm_num, by linarith [poleSq_le h h']⟩
    · rw [sqrt_eq_zero_of_nonpos]
      · norm_num
      · rw [poleSq_of_half_le (by linarith)]
        nlinarith
  have h2 : 16 ≤ √(256 + √(poleSq ζ) ^ 2) :=
    le_sqrt_of_sq_le (by nlinarith [sq_nonneg √(poleSq ζ)])
  rw [poleRadius, div_lt_iff₀ (by linarith)]
  linarith

theorem shrink_strictMono {s t : ℝ} (h0 : 0 ≤ s) (h : s < t) :
    s / (2 * √(256 + s ^ 2)) < t / (2 * √(256 + t ^ 2)) := by
  have hs := sqrt_pos.2 (show 0 < 256 + s ^ 2 by positivity)
  have ht := sqrt_pos.2 (show 0 < 256 + t ^ 2 by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (h0.trans h.le) (by positivity)) ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  nlinarith [mul_pos (sub_pos.2 h) (show 0 < t + s by linarith)]

theorem poleRadius_strictAnti (h : ζ < ζ') (h' : ζ' ≤ 1) : poleRadius ζ' < poleRadius ζ :=
  shrink_strictMono (sqrt_nonneg _) (sqrt_lt_sqrt (poleSq_nonneg h') (poleSq_strictAnti h h'))

theorem band_strictAnti (hr : 0 < r) (h : ζ < ζ') : band r ζ' < band r ζ :=
  div_lt_div_of_pos_right (by linarith) hr

theorem band_nonpos (hr : 0 < r) (h : 0 ≤ ζ) : band r ζ ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le

theorem band_pos (hr : 0 < r) (h : ζ < 0) : 0 < band r ζ :=
  div_pos (by linarith) hr

theorem straight_mem (r ζ : ℝ) : straight r ζ ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem straight_eq_zero (hr : 0 < r) (h : 0 ≤ ζ) : straight r ζ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith [band_nonpos hr h])

theorem straight_eq_one (h : 1 / 4 ≤ band r ζ) : straight r ζ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem straight_antitone (hr : 0 < r) : Antitone (straight r) := fun ζ ζ' h =>
  smoothTransition.monotone (by
    rcases h.eq_or_lt with rfl | h
    · rfl
    · linarith [band_strictAnti hr h])

theorem gap_eq_band (h : 1 / 4 ≤ band r ζ) : gap r ζ = band r ζ := by
  rw [gap, smoothTransition.one_of_one_le (by linarith)]
  ring

theorem gap_eq_poleRadius (hr : 0 < r) (h : 0 ≤ ζ) : gap r ζ = poleRadius ζ := by
  rw [gap, smoothTransition.zero_of_nonpos (by linarith [band_nonpos hr h]), zero_mul, add_zero]

theorem cut_mul_sub_nonneg (h : -1 ≤ ζ) :
    0 ≤ smoothTransition (8 * band r ζ - 1) * (band r ζ - poleRadius ζ) := by
  rcases le_or_gt (8 * band r ζ - 1) 0 with h0 | h0
  · rw [smoothTransition.zero_of_nonpos h0, zero_mul]
  · exact mul_nonneg (smoothTransition.nonneg _) (by linarith [poleRadius_lt h])

theorem gap_nonneg (h : -1 ≤ ζ) : 0 ≤ gap r ζ :=
  add_nonneg (poleRadius_nonneg ζ) (cut_mul_sub_nonneg h)

theorem gap_pos (h : -1 ≤ ζ) (h' : ζ < 1) : 0 < gap r ζ :=
  add_pos_of_pos_of_nonneg (poleRadius_pos h') (cut_mul_sub_nonneg h)

theorem gap_one (hr : 0 < r) : gap r 1 = 0 := by
  rw [gap_eq_poleRadius hr zero_le_one]
  simp [poleRadius, poleSq]

theorem gap_strictAntiOn (hr : 0 < r) : StrictAntiOn (gap r) (Icc (-1) 1) := by
  intro ζ hζ ζ' hζ' h
  set T := smoothTransition (8 * band r ζ - 1) with hT
  set T' := smoothTransition (8 * band r ζ' - 1) with hT'
  have hb := band_strictAnti hr h
  have hs := poleRadius_strictAnti h hζ'.2
  have hle : T' ≤ T := smoothTransition.monotone (by linarith)
  have h1 : 0 ≤ (T - T') * (band r ζ - poleRadius ζ) := by
    rcases le_or_gt (8 * band r ζ - 1) 0 with h0 | h0
    · rw [hT, hT', smoothTransition.zero_of_nonpos h0,
        smoothTransition.zero_of_nonpos (by linarith), sub_self, zero_mul]
    · exact mul_nonneg (by linarith) (by linarith [poleRadius_lt hζ.1])
  have h2 : 0 < T' * (band r ζ - band r ζ') + (1 - T') * (poleRadius ζ - poleRadius ζ') := by
    rcases (smoothTransition.nonneg (8 * band r ζ' - 1)).eq_or_lt with h0 | h0
    · rw [← hT'] at h0
      rw [← h0]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 (by linarith))
        (mul_nonneg (by linarith [smoothTransition.le_one (8 * band r ζ' - 1)]) (by linarith))
  show poleRadius ζ' + T' * (band r ζ' - poleRadius ζ') <
    poleRadius ζ + T * (band r ζ - poleRadius ζ)
  linarith

theorem rise_eq_one (h : ζ ≤ 0) : rise ζ = 1 := by
  rw [rise, smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]

theorem rise_eq_poleRadius (h : 1 / 2 ≤ ζ) : rise ζ = poleRadius ζ := by
  rw [rise, smoothTransition.one_of_one_le (by linarith), one_mul, sub_sub_cancel]

theorem rise_one : rise 1 = 0 := by
  rw [rise_eq_poleRadius (by norm_num)]
  simp [poleRadius, poleSq]

theorem rise_le_one (h : -1 ≤ ζ) : rise ζ ≤ 1 := by
  have := mul_nonneg (smoothTransition.nonneg (2 * ζ))
    (show 0 ≤ 1 - poleRadius ζ by linarith [poleRadius_lt h])
  unfold rise
  linarith

theorem rise_pos (h : ζ < 1) : 0 < rise ζ := by
  rcases le_or_gt ζ 0 with h0 | h0
  · rw [rise_eq_one h0]; exact one_pos
  · have := poleRadius_lt (show -1 ≤ ζ by linarith)
    have := poleRadius_pos h
    nlinarith [smoothTransition.le_one (2 * ζ), smoothTransition.nonneg (2 * ζ),
      show rise ζ = 1 - smoothTransition (2 * ζ) * (1 - poleRadius ζ) from rfl]

theorem rise_strictAntiOn : StrictAntiOn rise (Icc 0 1) := by
  intro ζ hζ ζ' hζ' h
  have hs := poleRadius_strictAnti h hζ'.2
  have hle : smoothTransition (2 * ζ) ≤ smoothTransition (2 * ζ') :=
    smoothTransition.monotone (by linarith)
  have hp : 0 < smoothTransition (2 * ζ') :=
    smoothTransition.pos_of_pos (by linarith [hζ.1])
  have hsm := poleRadius_lt (show -1 ≤ ζ by linarith [hζ.1])
  show 1 - smoothTransition (2 * ζ') * (1 - poleRadius ζ') <
    1 - smoothTransition (2 * ζ) * (1 - poleRadius ζ)
  nlinarith [mul_nonneg (sub_nonneg.2 hle) (show 0 ≤ 1 - poleRadius ζ by linarith),
    mul_pos hp (sub_pos.2 hs)]

theorem rise_antitone (h : -1 ≤ ζ) (hle : ζ ≤ ζ') (h' : ζ' ≤ 1) : rise ζ' ≤ rise ζ := by
  rcases le_or_gt ζ 0 with h0 | h0
  · rw [rise_eq_one h0]
    exact rise_le_one (h.trans hle)
  · exact rise_strictAntiOn.antitoneOn ⟨h0.le, hle.trans h'⟩ ⟨h0.le.trans hle, h'⟩ hle

theorem ledge_of_nonpos (h : x ≤ 0) (w : ℝ) : ledge x w = 0 := by
  simp [ledge, max_eq_right h]

theorem ledge_zero_right (x : ℝ) : ledge x 0 = max x 0 := by
  rw [ledge, zero_div, smoothTransition.zero_of_nonpos (by norm_num), sub_zero, mul_one]

theorem ledge_eq_self (hx : 1 / 4 ≤ x) (hw : w ≤ 1) : ledge x w = x := by
  rw [ledge, max_eq_left (by linarith), smoothTransition.zero_of_nonpos, sub_zero, mul_one]
  rw [sub_nonpos, div_le_iff₀ (by linarith)]
  linarith

theorem ledge_nonneg (x w : ℝ) : 0 ≤ ledge x w :=
  mul_nonneg (le_max_right _ _) (sub_nonneg.2 (smoothTransition.le_one _))

theorem ledge_le (x w : ℝ) : ledge x w ≤ max x 0 :=
  mul_le_of_le_one_right (le_max_right _ _)
    (sub_le_self _ (smoothTransition.nonneg _))

theorem ledge_mono (hw : 0 ≤ w) (h : x ≤ x') : ledge x w ≤ ledge x' w := by
  rcases le_or_gt x 0 with h0 | h0
  · rw [ledge_of_nonpos h0]
    exact ledge_nonneg _ _
  · rw [ledge, ledge, max_eq_left h0.le, max_eq_left (h0.le.trans h)]
    refine mul_le_mul h ?_ (sub_nonneg.2 (smoothTransition.le_one _)) (h0.le.trans h)
    exact sub_le_sub_left (smoothTransition.monotone
      (sub_le_sub_right (div_le_div_of_nonneg_left hw h0 h) 4)) 1

theorem continuous_ledge : Continuous fun q : ℝ × ℝ => ledge q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  intro q
  rcases eq_or_ne (max q.1 0) 0 with h | h
  · have hm : Tendsto (fun y : ℝ × ℝ => max y.1 0) (𝓝 q) (𝓝 0) :=
      (continuous_fst.max continuous_const).tendsto' q 0 h
    show Tendsto _ (𝓝 q) (𝓝 (ledge q.1 q.2))
    rw [show ledge q.1 q.2 = 0 from ledge_of_nonpos ((le_max_left _ _).trans h.le) _]
    exact squeeze_zero (fun y => ledge_nonneg _ _) (fun y => ledge_le _ _) hm
  · exact (continuous_fst.max continuous_const).continuousAt.mul (continuousAt_const.sub
      (smoothTransition.continuous.continuousAt.comp ((continuous_snd.continuousAt.div
        (continuous_fst.max continuous_const).continuousAt h).sub continuousAt_const)))

theorem contDiffAt_ledge {q : ℝ × ℝ} (hq : 0 < q.2) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => ledge y.1 y.2) q := by
  rcases le_or_gt q.1 0 with h | h
  · have hev : (fun y : ℝ × ℝ => ledge y.1 y.2) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const
        (show q.1 < q.2 / 10 by linarith),
        continuous_snd.continuousAt.eventually (lt_mem_nhds (show q.2 / 2 < q.2 by linarith))]
        with y hy hy'
      rcases le_or_gt y.1 0 with h0 | h0
      · exact ledge_of_nonpos h0 _
      · rw [ledge, max_eq_left h0.le, smoothTransition.one_of_one_le, sub_self, mul_zero]
        rw [le_sub_iff_add_le, le_div_iff₀ h0]
        linarith
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : (fun y : ℝ × ℝ => ledge y.1 y.2) =ᶠ[𝓝 q]
        fun y => y.1 * (1 - smoothTransition (y.2 / y.1 - 4)) := by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with y hy
      rw [ledge, max_eq_left (le_of_lt hy)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact contDiffAt_fst.mul (contDiffAt_const.sub (smoothTransition.contDiffAt.comp q
      ((contDiffAt_snd.div contDiffAt_fst h.ne').sub contDiffAt_const)))

theorem continuous_poleSq : Continuous poleSq := by
  have := smoothTransition.continuous
  unfold poleSq
  fun_prop

theorem continuous_poleRadius : Continuous poleRadius :=
  (continuous_sqrt.comp continuous_poleSq).div
    (continuous_const.mul ((continuous_const.add
      ((continuous_sqrt.comp continuous_poleSq).pow 2)).sqrt)) fun ζ => by positivity

theorem continuous_gap (r : ℝ) : Continuous (gap r) := by
  have := continuous_poleRadius
  have := smoothTransition.continuous
  unfold gap band
  fun_prop

theorem continuous_rise : Continuous rise := by
  have := continuous_poleRadius
  have := smoothTransition.continuous
  unfold rise
  fun_prop

theorem continuous_straight (r : ℝ) : Continuous (straight r) := by
  have := smoothTransition.continuous
  unfold straight band
  fun_prop

theorem contDiff_poleSq : ContDiff ℝ ∞ poleSq :=
  (contDiff_const.sub contDiff_id).mul (contDiff_const.add
    ((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const)))

theorem contDiffAt_poleRadius (h : ζ < 1) : ContDiffAt ℝ ∞ poleRadius ζ :=
  have hs := contDiff_poleSq.contDiffAt.sqrt (x := ζ) (poleSq_pos h).ne'
  hs.div (contDiffAt_const.mul ((contDiffAt_const.add (hs.pow 2)).sqrt (by positivity)))
    (by positivity)

theorem deriv_poleRadius_neg (h : ζ < 1) : deriv poleRadius ζ < 0 := by
  set T := smoothTransition (4 * ζ - 1) with hTdef
  set d := deriv smoothTransition (4 * ζ - 1) with hddef
  have hT : HasDerivAt (fun y => smoothTransition (4 * y - 1)) (d * 4) ζ := by
    have hlin : HasDerivAt (fun y : ℝ => 4 * y - 1) 4 ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul (4 : ℝ)).sub_const 1
    exact ((smoothTransition.contDiff.differentiable (n := 1) (by simp)) _).hasDerivAt.comp ζ hlin
  have hq : HasDerivAt poleSq (-1 * (3 / 2 + T * (ζ - 1 / 2)) +
      (1 - ζ) * (d * 4 * (ζ - 1 / 2) + T * 1)) ζ :=
    ((hasDerivAt_id ζ).const_sub 1).mul
      ((hT.mul ((hasDerivAt_id ζ).sub_const (1 / 2))).const_add (3 / 2))
  have hneg : -1 * (3 / 2 + T * (ζ - 1 / 2)) + (1 - ζ) * (d * 4 * (ζ - 1 / 2) + T * 1) < 0 := by
    have h1 := lift_pos ζ
    rw [← hTdef] at h1
    have h2 : (1 - ζ) * T < 5 / 4 := by
      rcases le_or_gt ζ (1 / 4) with h0 | h0
      · rw [hTdef, smoothTransition.zero_of_nonpos (by linarith)]
        norm_num
      · nlinarith [smoothTransition.le_one (4 * ζ - 1), smoothTransition.nonneg (4 * ζ - 1)]
    have h3 : (1 - ζ) * (d * 4 * (ζ - 1 / 2)) ≤ 0 := by
      rcases le_or_gt ζ (1 / 2) with h0 | h0
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num)) (by linarith))
      · have : d = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
          rw [smoothTransition.one_of_one_le (x := 4 * ζ - 1) (by linarith)]
          exact smoothTransition.le_one y)
        simp [this]
    linarith
  have hq0 := poleSq_pos h
  set t := √(poleSq ζ) with htdef
  have ht : 0 < t := sqrt_pos.2 hq0
  have hS : 0 < √(256 + t ^ 2) := sqrt_pos.2 (by positivity)
  have hg : HasDerivAt (fun y => y / (2 * √(256 + y ^ 2)))
      (256 / (2 * √(256 + t ^ 2) ^ 3)) t := by
    have hs' : HasDerivAt (fun y => √(256 + y ^ 2)) (2 * t / (2 * √(256 + t ^ 2))) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add 256).sqrt (by positivity)
    refine ((hasDerivAt_id t).div (hs'.const_mul 2) (by positivity)).congr_deriv ?_
    simp only [id_eq]
    field_simp
    rw [sq_sqrt (by positivity)]
    ring
  rw [(show HasDerivAt poleRadius _ ζ from
    HasDerivAt.comp (h₂ := fun y => y / (2 * √(256 + y ^ 2))) ζ hg (hq.sqrt hq0.ne')).deriv]
  exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos hneg (by positivity))

theorem contDiff_band (r : ℝ) : ContDiff ℝ ∞ (band r) := by
  unfold band
  fun_prop

theorem contDiff_straight (r : ℝ) : ContDiff ℝ ∞ (straight r) :=
  smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_band r))

theorem contDiffAt_gap (r : ℝ) (h : ζ < 1) : ContDiffAt ℝ ∞ (gap r) ζ :=
  (contDiffAt_poleRadius h).add
    ((smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_band r)).sub
      contDiff_const)).contDiffAt.mul
      ((contDiff_band r).contDiffAt.sub (contDiffAt_poleRadius h)))

theorem contDiffAt_rise (h : ζ < 1) : ContDiffAt ℝ ∞ rise ζ :=
  contDiffAt_const.sub ((smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_id)).contDiffAt.mul
      (contDiffAt_const.sub (contDiffAt_poleRadius h)))

theorem deriv_straight_nonpos (hr : 0 < r) (ζ : ℝ) : deriv (straight r) ζ ≤ 0 :=
  (straight_antitone hr).deriv_nonpos

theorem deriv_rise_nonpos (h : -1 < ζ) (h' : ζ < 1) : deriv rise ζ ≤ 0 := by
  have hA : AntitoneOn rise (Ioo (-1) 1) := fun a ha b hb hab =>
    rise_antitone ha.1.le hab hb.2.le
  rw [← derivWithin_of_mem_nhds (Ioo_mem_nhds h h')]
  exact hA.derivWithin_nonpos

theorem deriv_gap_neg (hr : 0 < r) (h : -1 < ζ) (h' : ζ < 1) : deriv (gap r) ζ < 0 := by
  have hb : HasDerivAt (band r) (-2 / r) ζ := by
    have h0 := ((hasDerivAt_id ζ).const_mul (-2 : ℝ)).div_const r
    rw [mul_one] at h0
    exact h0
  have hs : HasDerivAt poleRadius (deriv poleRadius ζ) ζ :=
    ((contDiffAt_poleRadius h').differentiableAt (by simp)).hasDerivAt
  have hTm : Monotone smoothTransition := smoothTransition.monotone
  have hT : HasDerivAt (fun y => smoothTransition (8 * band r y - 1))
      (deriv smoothTransition (8 * band r ζ - 1) * (8 * (-2 / r))) ζ :=
    ((smoothTransition.contDiff.differentiable (n := 1) (by simp)) _).hasDerivAt.comp ζ
      ((hb.const_mul 8).sub_const 1)
  rw [(show HasDerivAt (gap r) _ ζ from hs.add (hT.mul (hb.sub hs))).deriv]
  set T := smoothTransition (8 * band r ζ - 1) with hTdef
  have hT0 : 0 ≤ T := smoothTransition.nonneg _
  have hT1 : T ≤ 1 := smoothTransition.le_one _
  have h1 : -2 / r < 0 := div_neg_of_neg_of_pos (by norm_num) hr
  have h2 := deriv_poleRadius_neg h'
  have h3 : deriv smoothTransition (8 * band r ζ - 1) * (8 * (-2 / r)) *
      (band r ζ - poleRadius ζ) ≤ 0 := by
    rcases le_or_gt (8 * band r ζ - 1) 0 with h0 | h0
    · have : deriv smoothTransition (8 * band r ζ - 1) = 0 :=
        IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
          rw [smoothTransition.zero_of_nonpos h0]; exact smoothTransition.nonneg y)
      simp [this]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hTm.deriv_nonneg (by linarith))
        (by linarith [poleRadius_lt h.le])
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hT0 h1.le,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hT1) h2.le]

end DefectTQFT.FRS.CircleFold

end
