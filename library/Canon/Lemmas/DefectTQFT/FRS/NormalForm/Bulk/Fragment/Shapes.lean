/-
The shapes of the chart around the field of a bulk insertion.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Frame
import Canon.Lemmas.Analysis.SmoothReparametrisation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Shapes of the chart around a bulk field

In a frame the two standard vertical ribbons arrive at the bottom base of the field from the
heights on the two sides.  A horizontal warp in a thin band below the field makes their
projections vertical there, and a lift of the middle slice passes through them.

## Main definitions

* `DefectTQFT.FRS.warp`: the warp.
* `DefectTQFT.FRS.liftWeight`, `DefectTQFT.FRS.liftProfile`: the two factors of the lift.
* `DefectTQFT.FRS.chartLevel`: the levels of the chart.

## Main results

* `DefectTQFT.FRS.warp_injective`: the warp is injective.
* `DefectTQFT.FRS.liftProfile_columnProfile`: the lift follows the standard vertical ribbons.
-/

open Set Function Real
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- `1` within `1 / 10` of `c`, and `0` further than `2 / 5` from it. -/
def plateau (c x : ℝ) : ℝ :=
  smoothStep (c - 2 / 5) (c - 1 / 10) x - smoothStep (c + 1 / 10) (c + 2 / 5) x

theorem contDiff_plateau (c : ℝ) : ContDiff ℝ ∞ (plateau c) :=
  (contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)

theorem plateau_eq_one {c x : ℝ} (h : |x - c| ≤ 1 / 10) : plateau c x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [plateau, smoothStep_of_ge (by linarith) (by linarith),
    smoothStep_of_le (by linarith) (by linarith), sub_zero]

theorem plateau_eq_zero {c x : ℝ} (h : 2 / 5 ≤ |x - c|) : plateau c x = 0 := by
  rcases le_abs.1 h with h | h
  · rw [plateau, smoothStep_of_ge (by linarith) (by linarith),
      smoothStep_of_ge (by linarith) (by linarith), sub_self]
  · rw [plateau, smoothStep_of_le (by linarith) (by linarith),
      smoothStep_of_le (by linarith) (by linarith), sub_self]

theorem plateau_mem_Icc (c x : ℝ) : plateau c x ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt x c with h | h
  · rw [plateau, smoothStep_of_le (by linarith) (show x ≤ c + 1 / 10 by linarith), sub_zero]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · rw [plateau, smoothStep_of_ge (by linarith) (show c - 1 / 10 ≤ x by linarith)]
    exact ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

/-- The weight of the warp: the slot, near a slot. -/
def warpWeight (x : ℝ) : ℝ :=
  plateau 1 x + 3 * plateau 3 x

/-- The weight of the lift: the side, near a slot. -/
def liftWeight (x : ℝ) : ℝ :=
  plateau 1 x - plateau 3 x

theorem contDiff_warpWeight : ContDiff ℝ ∞ warpWeight :=
  (contDiff_plateau 1).add (contDiff_const.mul (contDiff_plateau 3))

theorem contDiff_liftWeight : ContDiff ℝ ∞ liftWeight :=
  (contDiff_plateau 1).sub (contDiff_plateau 3)

/-- Near a slot the weights are the slot and the side. -/
theorem columnWeights_of_near (above : Bool) {x : ℝ} (h : |x - columnSlot above| ≤ 1 / 10) :
    warpWeight x = columnSlot above ∧ liftWeight x = columnSide above := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  cases above
  · have e : plateau 1 x = 0 := plateau_eq_zero (le_abs.2 (Or.inl (by
      simp [columnSlot] at h1; linarith)))
    simp [warpWeight, liftWeight, columnSlot, columnSide, e,
      plateau_eq_one (c := 3) (x := x) (by simpa [columnSlot] using h)]
  · have e : plateau 3 x = 0 := plateau_eq_zero (le_abs.2 (Or.inr (by
      simp [columnSlot] at h2; linarith)))
    simp [warpWeight, liftWeight, columnSlot, columnSide, e,
      plateau_eq_one (c := 1) (x := x) (by simpa [columnSlot] using h)]

/-- Away from both slots the weights vanish. -/
theorem weights_of_far {x : ℝ} (h1 : 2 / 5 ≤ |x - 1|) (h3 : 2 / 5 ≤ |x - 3|) :
    warpWeight x = 0 ∧ liftWeight x = 0 := by
  simp [warpWeight, liftWeight, plateau_eq_zero h1, plateau_eq_zero h3]

theorem abs_liftWeight_le (x : ℝ) : |liftWeight x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := plateau_mem_Icc 1 x
  obtain ⟨h3, h4⟩ := plateau_mem_Icc 3 x
  exact abs_le.2 ⟨by simp [liftWeight]; linarith, by simp [liftWeight]; linarith⟩

/-- There is a small band in which the warp keeps the orders on the horizontals. -/
theorem exists_chartEps :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 1000 ∧ ∀ x, 16 * ε * |deriv warpWeight x| < 1 := by
  have hc : Continuous (deriv warpWeight) := contDiff_warpWeight.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    hc.continuousOn
  have hb : ∀ x, |deriv warpWeight x| ≤ |M| := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 4
    · exact (Real.norm_eq_abs _ ▸ hM x hx).trans (le_abs_self M)
    · have he : warpWeight =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
        simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hy
        refine (weights_of_far ?_ ?_).1 <;> rcases hy with hy | hy
        · exact le_abs.2 (Or.inr (by linarith))
        · exact le_abs.2 (Or.inl (by linarith))
        · exact le_abs.2 (Or.inr (by linarith))
        · exact le_abs.2 (Or.inl (by linarith))
      rw [he.deriv_eq, deriv_const, abs_zero]
      exact abs_nonneg M
  refine ⟨1 / (1000 * (|M| + 1)), by positivity, ?_, fun x => ?_⟩
  · exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith [abs_nonneg M])
  · calc 16 * (1 / (1000 * (|M| + 1))) * |deriv warpWeight x|
        ≤ 16 * (1 / (1000 * (|M| + 1))) * |M| := mul_le_mul_of_nonneg_left (hb x) (by positivity)
      _ < 1 := by
        rw [mul_one_div, div_mul_eq_mul_div, div_lt_one (by positivity)]
        nlinarith [abs_nonneg M]

/-- The width of the band. -/
def chartEps : ℝ :=
  Classical.choose exists_chartEps

theorem chartEps_pos : 0 < chartEps :=
  (Classical.choose_spec exists_chartEps).1

theorem chartEps_le : chartEps ≤ 1 / 1000 :=
  (Classical.choose_spec exists_chartEps).2.1

theorem chartEps_deriv_lt (x : ℝ) : 16 * chartEps * |deriv warpWeight x| < 1 :=
  (Classical.choose_spec exists_chartEps).2.2 x

/-- The gain of the warp: `y - 1` in the band, `0` away from it. -/
def warpGain (y : ℝ) : ℝ :=
  (y - 1) * (smoothStep (1 - 8 * chartEps) (1 - 7 * chartEps) y -
    smoothStep (1 - 5 / 2 * chartEps) (1 - 3 / 2 * chartEps) y)

theorem contDiff_warpGain : ContDiff ℝ ∞ warpGain :=
  (contDiff_id.sub contDiff_const).mul
    ((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _))

theorem warpGain_eq_sub {y : ℝ} (h₁ : 1 - 7 * chartEps ≤ y) (h₂ : y ≤ 1 - 5 / 2 * chartEps) :
    warpGain y = y - 1 := by
  have := chartEps_pos
  rw [warpGain, smoothStep_of_ge (by linarith) h₁, smoothStep_of_le (by linarith) h₂, sub_zero,
    mul_one]

theorem warpGain_eq_zero {y : ℝ} (h : y ≤ 1 - 8 * chartEps ∨ 1 - 3 / 2 * chartEps ≤ y) :
    warpGain y = 0 := by
  have := chartEps_pos
  rcases h with h | h
  · rw [warpGain, smoothStep_of_le (by linarith) h,
      smoothStep_of_le (by linarith) (by linarith), sub_self, mul_zero]
  · rw [warpGain, smoothStep_of_ge (by linarith) (by linarith),
      smoothStep_of_ge (by linarith) h, sub_self, mul_zero]

/-- The gain is between `y - 1` and `0`. -/
theorem warpGain_mem {y : ℝ} (hy : y ≤ 1) : warpGain y ∈ Icc (y - 1) 0 := by
  have := chartEps_pos
  set s := smoothStep (1 - 8 * chartEps) (1 - 7 * chartEps) y -
    smoothStep (1 - 5 / 2 * chartEps) (1 - 3 / 2 * chartEps) y
  have hs : 0 ≤ s ∧ s ≤ 1 := by
    rcases le_or_gt y (1 - 5 / 2 * chartEps) with h | h
    · simp only [s, smoothStep_of_le
        (show 1 - 5 / 2 * chartEps < 1 - 3 / 2 * chartEps by linarith) h,
        sub_zero]
      exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    · simp only [s, smoothStep_of_ge (show 1 - 8 * chartEps < 1 - 7 * chartEps by linarith)
        (show 1 - 7 * chartEps ≤ y by linarith), sub_nonneg, tsub_le_iff_right,
        le_add_iff_nonneg_right]
      exact ⟨smoothTransition.le_one _, smoothTransition.nonneg _⟩
  show (y - 1) * s ∈ _
  constructor <;> nlinarith

theorem abs_warpGain_le (y : ℝ) : |warpGain y| ≤ 8 * chartEps := by
  have := chartEps_pos
  rcases le_or_gt y (1 - 8 * chartEps) with h | h
  · rw [warpGain_eq_zero (Or.inl h), abs_zero]
    linarith
  rcases le_or_gt (1 - 3 / 2 * chartEps) y with h' | h'
  · rw [warpGain_eq_zero (Or.inr h'), abs_zero]
    linarith
  obtain ⟨h1, h2⟩ := warpGain_mem (show y ≤ 1 by linarith)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The warp.** -/
def warp (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + warpGain q.2 * warpWeight q.1, q.2)

theorem contDiff_warp : ContDiff ℝ ∞ warp :=
  (contDiff_fst.add ((contDiff_warpGain.comp contDiff_snd).mul
    (contDiff_warpWeight.comp contDiff_fst))).prodMk contDiff_snd

@[simp] theorem warp_snd (q : ℝ × ℝ) : (warp q).2 = q.2 :=
  rfl

theorem warp_of_gain {q : ℝ × ℝ} (h : warpGain q.2 = 0) : warp q = q := by
  simp [warp, h]

theorem warp_of_weight {q : ℝ × ℝ} (h : warpWeight q.1 = 0) : warp q = q := by
  simp [warp, h]

/-- The derivative of the warp along a horizontal is positive. -/
theorem hasDerivAt_warp (y x : ℝ) :
    ∃ d > (0 : ℝ), HasDerivAt (fun x => (warp (x, y)).1) d x := by
  refine ⟨1 + warpGain y * deriv warpWeight x, ?_, (hasDerivAt_id' x).add
    (((contDiff_warpWeight.differentiable (by simp)) x).hasDerivAt.const_mul (warpGain y))⟩
  have h1 := abs_warpGain_le y
  have h2 := chartEps_deriv_lt x
  have h3 : |warpGain y * deriv warpWeight x| ≤ 8 * chartEps * |deriv warpWeight x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  linarith [(abs_le.1 h3).1]

theorem strictMono_warp (y : ℝ) : StrictMono fun x => (warp (x, y)).1 :=
  strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, h⟩ := hasDerivAt_warp y x
    rwa [h.deriv]

/-- **The warp is injective.** -/
theorem warp_injective : Injective warp := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  simp only at h2
  subst h2
  exact Prod.ext ((strictMono_warp y).injective h1) rfl

/-- The time at which the standard vertical ribbons pass over the level `y`. -/
def columnTime (y : ℝ) : ℝ :=
  (1 + 1 / (1 - log y)) / 2

/-- The lift at the slots: from the level `1 / 4` on the height of the standard vertical ribbons
over the level, divided by their bound, and `0` below `1 / 8`. -/
def liftProfile (y : ℝ) : ℝ :=
  if y < 1 then smoothStep (1 / 8) (1 / 4) y * (expNegInvGlue (1 - columnTime y) / expNegInvGlue 1)
  else 0

theorem columnTime_mem {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : columnTime y ∈ Ioc (1 / 2 : ℝ) 1 := by
  have hl : log y ≤ 0 := log_nonpos h0.le h1
  have hp : 0 < 1 - log y := by linarith
  have : 1 / (1 - log y) ≤ 1 := (div_le_one hp).2 (by linarith)
  exact ⟨by rw [columnTime]; linarith [one_div_pos.2 hp], by rw [columnTime]; linarith⟩

/-- The vertical ribbons pass over the level at that time. -/
theorem columnProfile_columnTime {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    columnProfile (columnTime y) = y := by
  have hl : log y ≤ 0 := log_nonpos h0.le h1
  have hp : 0 < 1 - log y := by linarith
  have e : 2 * columnTime y - 1 = 1 / (1 - log y) := by
    rw [columnTime]
    ring
  rw [columnProfile, e, expNegInvGlue, expNegInvGlue,
    if_neg (not_le.2 (one_div_pos.2 hp)), if_neg (not_le.2 one_pos), inv_one, one_div, inv_inv,
    ← exp_sub, show -(1 - log y) - -1 = log y by ring, exp_log h0]

/-- The time of the level of a time. -/
theorem columnTime_columnProfile {s : ℝ} (hs : s ∈ Ioc (1 / 2 : ℝ) 1) :
    columnTime (columnProfile s) = s := by
  have h : 0 < 2 * s - 1 := by linarith [hs.1]
  have e : log (columnProfile s) = 1 - (2 * s - 1)⁻¹ := by
    rw [columnProfile, expNegInvGlue, expNegInvGlue, if_neg (not_le.2 h),
      if_neg (not_le.2 one_pos), inv_one, ← exp_sub, log_exp]
    ring
  rw [columnTime, e, sub_sub_cancel, one_div, inv_inv]
  ring

theorem columnProfile_mem {s : ℝ} (hs : s ∈ Ioc (1 / 2 : ℝ) 1) :
    columnProfile s ∈ Ioc (0 : ℝ) 1 := by
  have h : 0 < 2 * s - 1 := by linarith [hs.1]
  refine ⟨div_pos (expNegInvGlue.pos_of_pos h) (expNegInvGlue.pos_of_pos one_pos), ?_⟩
  rw [columnProfile, div_le_one (expNegInvGlue.pos_of_pos one_pos)]
  exact expNegInvGlue.monotone (by linarith [hs.2])

/-- **The lift follows the vertical ribbons.** -/
theorem liftProfile_columnProfile {s : ℝ} (hs : s ∈ Ioc (1 / 2 : ℝ) 1)
    (h4 : 1 / 4 ≤ columnProfile s) :
    liftProfile (columnProfile s) = expNegInvGlue (1 - s) / expNegInvGlue 1 := by
  rcases (columnProfile_mem hs).2.lt_or_eq with h | h
  · rw [liftProfile, if_pos h, columnTime_columnProfile hs,
      smoothStep_of_ge (by norm_num) h4, one_mul]
  · rw [liftProfile, if_neg h.not_lt]
    have e := columnTime_columnProfile hs
    rw [h, columnTime, log_one] at e
    norm_num at e
    simp [← e, expNegInvGlue.zero_of_nonpos]

theorem liftProfile_of_one_le {y : ℝ} (h : 1 ≤ y) : liftProfile y = 0 :=
  if_neg h.not_gt

theorem liftProfile_of_le {y : ℝ} (h : y ≤ 1 / 8) : liftProfile y = 0 := by
  rw [liftProfile, smoothStep_of_le (by norm_num) h, zero_mul, ite_self]

theorem liftProfile_pos {y : ℝ} (h0 : 1 / 4 ≤ y) (h1 : y < 1) : 0 < liftProfile y := by
  rw [liftProfile, if_pos h1, smoothStep_of_ge (by norm_num) h0, one_mul]
  refine div_pos (expNegInvGlue.pos_of_pos (sub_pos.2 ?_)) (expNegInvGlue.pos_of_pos one_pos)
  have h0' : 0 < y := by linarith
  refine (columnTime_mem h0' h1.le).2.lt_of_ne fun e => h1.ne ?_
  rw [← columnProfile_columnTime h0' h1.le, e]
  rw [columnProfile, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
    div_self (expNegInvGlue.pos_of_pos one_pos).ne']

theorem liftProfile_mem (y : ℝ) : liftProfile y ∈ Ico (0 : ℝ) (1 / 2) := by
  rcases lt_or_ge y 1 with h | h
  swap
  · rw [liftProfile_of_one_le h]
    norm_num
  rcases le_or_gt y (1 / 8) with h8 | h8
  · rw [liftProfile_of_le h8]
    norm_num
  set f := expNegInvGlue (1 - columnTime y) / expNegInvGlue 1
  have hf : 0 ≤ f := div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  rw [liftProfile, if_pos h]
  refine ⟨mul_nonneg (smoothTransition.nonneg _) hf,
    lt_of_le_of_lt (mul_le_of_le_one_left hf (smoothTransition.le_one _)) ?_⟩
  rw [div_lt_iff₀ (expNegInvGlue.pos_of_pos one_pos)]
  have hs := columnTime_mem (show 0 < y by linarith) h.le
  refine lt_of_le_of_lt (expNegInvGlue.monotone (show 1 - columnTime y ≤ 1 / 2 by
    linarith [hs.1])) ?_
  rw [expNegInvGlue, expNegInvGlue, if_neg (by norm_num), if_neg (by norm_num)]
  norm_num
  have h2 : exp (-2) = exp (-1) * exp (-1) := by rw [← exp_add]; norm_num
  rw [h2]
  have h3 : exp (-1) < 1 / 2 := by
    rw [exp_neg, one_div]
    exact inv_strictAnti₀ two_pos (by linarith [add_one_lt_exp (one_ne_zero (α := ℝ))])
  nlinarith [exp_pos (-1 : ℝ)]

theorem contDiff_liftProfile : ContDiff ℝ ∞ liftProfile := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases le_or_gt y 0 with h0 | h0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show y < 1 / 8 by linarith)] with x hx
    exact liftProfile_of_le (le_of_lt hx)
  rcases lt_or_ge y (exp 1) with h | h
  · have hlog : log y < 1 := by rw [← log_exp 1]; exact log_lt_log h0 h
    have hsm : ContDiffAt ℝ ∞ (fun y => smoothStep (1 / 8) (1 / 4) y *
        (expNegInvGlue (1 - columnTime y) / expNegInvGlue 1)) y := by
      refine (contDiff_smoothStep _ _).contDiffAt.mul
        (((expNegInvGlue.contDiff.contDiffAt.comp y (contDiffAt_const.sub
          ((contDiffAt_const.add (contDiffAt_const.div (contDiffAt_const.sub
            (contDiffAt_log.2 h0.ne')) (sub_ne_zero.2 hlog.ne'))).div_const _)))).div_const _)
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h0 h] with x hx
    by_cases hx1 : x < 1
    · rw [liftProfile, if_pos hx1]
    · rw [liftProfile, if_neg hx1]
      refine (mul_eq_zero.2 (Or.inr (div_eq_zero_iff.2
        (Or.inl (expNegInvGlue.zero_of_nonpos ?_))))).symm
      have hl : log x < 1 := by rw [← log_exp 1]; exact log_lt_log hx.1 hx.2
      have hl0 : 0 ≤ log x := log_nonneg (not_lt.1 hx1)
      have : 1 ≤ 1 / (1 - log x) := (one_le_div (by linarith)).2 (by linarith)
      rw [columnTime]
      linarith
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 1 < y by linarith [add_one_le_exp (1 : ℝ)])] with x hx
    exact liftProfile_of_one_le (le_of_lt hx)

/-- The levels of the chart: `1 - 6ε` at `0`, `top` at `1`, slowly beyond. -/
def chartLevel (top z : ℝ) : ℝ :=
  1 - 6 * chartEps + chartEps * z + (top - (1 - 5 * chartEps)) * smoothStep 0 1 z

theorem contDiff_chartLevel (top : ℝ) : ContDiff ℝ ∞ (chartLevel top) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (contDiff_smoothStep _ _))

theorem chartLevel_one (top : ℝ) : chartLevel top 1 = top := by
  rw [chartLevel, smoothStep_of_ge zero_lt_one le_rfl]
  ring

theorem chartLevel_of_nonpos (top : ℝ) {z : ℝ} (h : z ≤ 0) :
    chartLevel top z = 1 - 6 * chartEps + chartEps * z := by
  rw [chartLevel, smoothStep_of_le zero_lt_one h, mul_zero, add_zero]

theorem chartLevel_of_one_le (top : ℝ) {z : ℝ} (h : 1 ≤ z) :
    chartLevel top z = top + chartEps * (z - 1) := by
  rw [chartLevel, smoothStep_of_ge zero_lt_one h]
  ring

/-- The levels increase, with positive derivative. -/
theorem hasDerivAt_chartLevel {top : ℝ} (htop : 1 ≤ top) (z : ℝ) :
    ∃ d > (0 : ℝ), HasDerivAt (chartLevel top) d z := by
  refine ⟨chartEps + (top - (1 - 5 * chartEps)) * deriv (smoothStep 0 1) z, ?_, ?_⟩
  · have h1 : 0 ≤ deriv (smoothStep 0 1) z := (monotone_smoothStep zero_lt_one).deriv_nonneg
    have := chartEps_pos
    nlinarith
  · exact (((hasDerivAt_id' z).const_mul chartEps).const_add (1 - 6 * chartEps) |>.add
      (((contDiff_smoothStep 0 1).differentiable (by simp) z).hasDerivAt.const_mul _)).congr_deriv
        (by ring)

theorem strictMono_chartLevel {top : ℝ} (htop : 1 ≤ top) : StrictMono (chartLevel top) :=
  strictMono_of_deriv_pos fun z => by
    obtain ⟨d, hd, h⟩ := hasDerivAt_chartLevel htop z
    rwa [h.deriv]

theorem surjective_chartLevel (top : ℝ) : Surjective (chartLevel top) := by
  refine (contDiff_chartLevel top).continuous.surjective ?_ ?_
  · refine Filter.tendsto_atTop_mono' _ ?_
      (Filter.tendsto_atTop_add_const_left _ top ((Filter.tendsto_atTop_add_const_right _ (-1 : ℝ)
        Filter.tendsto_id).const_mul_atTop chartEps_pos))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with z hz
    rw [chartLevel_of_one_le top hz]
    simp [sub_eq_add_neg]
  · refine Filter.tendsto_atBot_mono' _ ?_
      (Filter.tendsto_atBot_add_const_left _ (1 - 6 * chartEps)
        (Filter.tendsto_id.const_mul_atBot chartEps_pos))
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with z hz
    rw [chartLevel_of_nonpos top hz]
    rfl

/-- The levels as a diffeomorphism of the line. -/
def chartLevelEquiv {top : ℝ} (htop : 1 ≤ top) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (strictMono_chartLevel htop) (surjective_chartLevel top)

end DefectTQFT.FRS

end
