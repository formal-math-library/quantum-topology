import Canon.Lemmas.AndersenKashaev.Parameter
import Mathlib.Analysis.Meromorphic.Basic

/-!
# The continuation of the quantum dilogarithm for a parameter with real `b + b⁻¹`

For a parameter `b` on the unit circle the continuation by the functional equation in the step
`β` is, on either half plane, the reciprocal of a holomorphic function or a holomorphic function.
Hence it is meromorphic, and it does not depend on the choice of `β` among `b` and `b⁻¹`.  For
`b > 0` this is known for Faddeev's function of a real parameter.

## Main results

* `AndersenKashaev.meromorphic_faddeevPhiC`
* `AndersenKashaev.faddeevPhiC_inv_apply`
-/

open Filter Topology Complex
open scoped Real

noncomputable section

namespace AndersenKashaev

/-- The reciprocal of the continuation by `n` downward steps. -/
def upperRecip (β : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (∏ j ∈ Finset.range n, (1 + exp (2 * π * β * (z - (j + 1 / 2) * β * I)))) *
    exp (-faddeevPhiLog β (z - n * β * I))

/-- The continuation by `n` upward steps. -/
def lowerValue (β : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  exp (faddeevPhiLog β (z + n * β * I)) *
    ∏ j ∈ Finset.range n, (1 + exp (2 * π * β * (z + (j + 1 / 2) * β * I)))

/-- A parameter on the unit circle and its inverse have one real part, which is half the width. -/
theorem inv_re_of_normSq_eq_one {β : ℂ} (hn : normSq β = 1) : β⁻¹.re = β.re := by
  rw [inv_re, hn, div_one]

variable {β : ℂ}

/-- One more downward step does not change the reciprocal when both land in the band. -/
theorem upperRecip_succ (hb : 0 < β.re) (hn : normSq β = 1) {n : ℕ} {z : ℂ}
    (h1 : |z.im - n * β.re| < β.re) (h2 : |z.im - (n + 1 : ℕ) * β.re| < β.re) :
    upperRecip β (n + 1) z = upperRecip β n z := by
  set u : ℂ := z - (n + 1 / 2) * β * I with hu
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  obtain ⟨a3, a4⟩ := abs_lt.1 h2
  push_cast at a3 a4
  have him : |u.im| < β⁻¹.re / 2 := by
    rw [inv_re_of_normSq_eq_one hn, hu, abs_lt]
    simp only [sub_im, mul_im, I_re, I_im, mul_one, mul_zero, add_zero, add_re, natCast_re,
      mul_re, add_im, natCast_im, div_ofNat_im, div_ofNat_re, one_re, one_im, zero_div, zero_mul,
      sub_zero]
    constructor <;> linarith
  have he := exp_faddeevPhiLog_sub_half hb him
  have hm : z - ((n + 1 : ℕ) : ℂ) * β * I = u - β / 2 * I := by rw [hu]; push_cast; ring
  have hp : z - (n : ℂ) * β * I = u + β / 2 * I := by rw [hu]; ring
  rw [upperRecip, upperRecip, Finset.prod_range_succ, hm, hp, ← hu, Complex.exp_neg,
    Complex.exp_neg, he, mul_inv, mul_assoc]
  have hne : 1 + exp (2 * π * β * u) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at he
    exact exp_ne_zero _ he
  rw [← mul_assoc (1 + _), mul_inv_cancel₀ hne, one_mul]

/-- One more upward step does not change the value when both land in the band. -/
theorem lowerValue_succ (hb : 0 < β.re) (hn : normSq β = 1) {n : ℕ} {z : ℂ}
    (h1 : |z.im + n * β.re| < β.re) (h2 : |z.im + (n + 1 : ℕ) * β.re| < β.re) :
    lowerValue β (n + 1) z = lowerValue β n z := by
  set u : ℂ := z + (n + 1 / 2) * β * I with hu
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  obtain ⟨a3, a4⟩ := abs_lt.1 h2
  push_cast at a3 a4
  have him : |u.im| < β⁻¹.re / 2 := by
    rw [inv_re_of_normSq_eq_one hn, hu, abs_lt]
    simp only [mul_im, I_re, I_im, mul_one, mul_zero, add_zero, add_re, natCast_re,
      mul_re, add_im, natCast_im, div_ofNat_im, div_ofNat_re, one_re, one_im, zero_div, zero_mul,
      sub_zero]
    constructor <;> linarith
  have he := exp_faddeevPhiLog_sub_half hb him
  have hm : z + ((n + 1 : ℕ) : ℂ) * β * I = u + β / 2 * I := by rw [hu]; push_cast; ring
  have hp : z + (n : ℂ) * β * I = u - β / 2 * I := by rw [hu]; ring
  rw [lowerValue, lowerValue, Finset.prod_range_succ, hm, hp, he, ← hu]
  ring

/-- The number of whole steps to a height lands in the band. -/
theorem abs_sub_floor_lt (hb : 0 < β.re) {y : ℝ} (hy : -β.re < y) :
    |y - ⌊y / β.re⌋₊ * β.re| < β.re := by
  rcases le_or_gt 0 y with h | h
  · have h1 := Nat.floor_le (by positivity : 0 ≤ y / β.re)
    have h2 := Nat.lt_floor_add_one (y / β.re)
    rw [le_div_iff₀ hb] at h1
    rw [div_lt_iff₀ hb] at h2
    rw [abs_lt]
    constructor <;> linarith
  · rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg h.le hb.le)]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    rw [abs_of_neg h]
    linarith

/-- All admissible numbers of downward steps give the same reciprocal. -/
theorem upperRecip_eq (hb : 0 < β.re) (hn : normSq β = 1) {n m : ℕ} {z : ℂ}
    (hnz : |z.im - n * β.re| < β.re) (hmz : |z.im - m * β.re| < β.re) :
    upperRecip β n z = upperRecip β m z := by
  refine StateIntegral.eq_of_admissible (F := fun k => upperRecip β k z)
    (p := fun k : ℕ => |z.im - k * β.re| < β.re) (fun i j k hij hjk hi hk => ?_)
    (fun i hi hi' => upperRecip_succ hb hn hi hi') hnz hmz
  rw [abs_lt] at hi hk ⊢
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
  have hjk' : (j : ℝ) ≤ k := Nat.cast_le.2 hjk
  constructor <;> nlinarith

/-- All admissible numbers of upward steps give the same value. -/
theorem lowerValue_eq (hb : 0 < β.re) (hn : normSq β = 1) {n m : ℕ} {z : ℂ}
    (hnz : |z.im + n * β.re| < β.re) (hmz : |z.im + m * β.re| < β.re) :
    lowerValue β n z = lowerValue β m z := by
  refine StateIntegral.eq_of_admissible (F := fun k => lowerValue β k z)
    (p := fun k : ℕ => |z.im + k * β.re| < β.re) (fun i j k hij hjk hi hk => ?_)
    (fun i hi hi' => lowerValue_succ hb hn hi hi') hnz hmz
  rw [abs_lt] at hi hk ⊢
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
  have hjk' : (j : ℝ) ≤ k := Nat.cast_le.2 hjk
  constructor <;> nlinarith

/-- The logarithm is holomorphic on the band. -/
theorem analyticAt_faddeevPhiLog (hb : 0 < β.re) (hn : normSq β = 1) {z : ℂ}
    (hz : |z.im| < β.re) : AnalyticAt ℂ (faddeevPhiLog β) z := by
  have hw : width β / 2 = β.re := by rw [width, inv_re_of_normSq_eq_one hn]; ring
  obtain ⟨d0, hd⟩ := isHeight_default hb
  refine DifferentiableOn.analyticAt (s := {u : ℂ | |u.im| < width β / 2}) (fun u hu =>
    (hasDerivAt_logPhi hb hd hu).differentiableAt.differentiableWithinAt)
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (show |z.im| < width β / 2 by rwa [hw]))

/-- The reciprocal of the upper continuation is holomorphic on the half plane `Im z > -Re β`. -/
theorem analyticOnNhd_upperRecip (hb : 0 < β.re) (hn : normSq β = 1) :
    AnalyticOnNhd ℂ (fun z => upperRecip β ⌊z.im / β.re⌋₊ z) {z | -β.re < z.im} := by
  intro z hz
  set n := ⌊z.im / β.re⌋₊ with hndef
  have hn0 : |z.im - n * β.re| < β.re := abs_sub_floor_lt hb hz
  have h : AnalyticAt ℂ (upperRecip β n) z := by
    unfold upperRecip
    refine AnalyticAt.mul (by fun_prop) (AnalyticAt.cexp (AnalyticAt.neg ?_))
    exact (analyticAt_faddeevPhiLog hb hn (by simpa using hn0)).comp
      (f := fun u : ℂ => u - n * β * I) (by fun_prop)
  refine h.congr ?_
  filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz,
    (isOpen_lt (f := fun u : ℂ => |u.im - n * β.re|) (by fun_prop) continuous_const).mem_nhds hn0]
    with u hu hu'
  exact upperRecip_eq hb hn hu' (abs_sub_floor_lt hb hu)

/-- The lower continuation is holomorphic on the half plane `Im z < Re β`. -/
theorem analyticOnNhd_lowerValue (hb : 0 < β.re) (hn : normSq β = 1) :
    AnalyticOnNhd ℂ (fun z => lowerValue β ⌊-z.im / β.re⌋₊ z) {z | z.im < β.re} := by
  intro z hz
  have key : ∀ u : ℂ, u.im < β.re → |u.im + ⌊-u.im / β.re⌋₊ * β.re| < β.re := fun u hu => by
    rw [← abs_neg, neg_add]
    exact abs_sub_floor_lt hb (neg_lt_neg hu)
  set n := ⌊-z.im / β.re⌋₊ with hndef
  have hn0 : |z.im + n * β.re| < β.re := key z hz
  have h : AnalyticAt ℂ (lowerValue β n) z := by
    unfold lowerValue
    refine AnalyticAt.mul (AnalyticAt.cexp ?_) (by fun_prop)
    exact (analyticAt_faddeevPhiLog hb hn (by simpa using hn0)).comp
      (f := fun u : ℂ => u + n * β * I) (by fun_prop)
  refine h.congr ?_
  filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hz,
    (isOpen_lt (f := fun u : ℂ => |u.im + n * β.re|) (by fun_prop) continuous_const).mem_nhds hn0]
    with u hu hu'
  exact lowerValue_eq hb hn hu' (key u hu)

/-- Both continuations are the exponential of the logarithm on the band. -/
theorem continuation_eq_of_abs_im_lt (hb : 0 < β.re) (hn : normSq β = 1) {z : ℂ}
    (hz : |z.im| < β.re) :
    upperRecip β ⌊z.im / β.re⌋₊ z = exp (-faddeevPhiLog β z) ∧
      lowerValue β ⌊-z.im / β.re⌋₊ z = exp (faddeevPhiLog β z) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  refine ⟨?_, ?_⟩
  · rw [upperRecip_eq hb hn (abs_sub_floor_lt hb h1) (m := 0) (by simpa using hz)]
    simp [upperRecip]
  · rw [lowerValue_eq hb hn (m := 0) ?_ (by simpa using hz)]
    · simp [lowerValue]
    · rw [← abs_neg, neg_add]
      exact abs_sub_floor_lt hb (neg_lt_neg h2)

/-- Either continuation does not depend on the step. -/
theorem continuation_inv {b : ℂ} (hb : 0 < b.re) (hn : normSq b = 1) (z : ℂ) :
    (-b.re < z.im → upperRecip b⁻¹ ⌊z.im / b.re⌋₊ z = upperRecip b ⌊z.im / b.re⌋₊ z) ∧
      (z.im < b.re → lowerValue b⁻¹ ⌊-z.im / b.re⌋₊ z = lowerValue b ⌊-z.im / b.re⌋₊ z) := by
  have hre := inv_re_of_normSq_eq_one hn
  have hb' : 0 < b⁻¹.re := inv_re_pos hb
  have hn' : normSq b⁻¹ = 1 := by simp [hn]
  have hband : ∀ᶠ u in 𝓝 (0 : ℂ), |u.im| < b.re :=
    (isOpen_lt (f := fun u : ℂ => |u.im|) (by fun_prop) continuous_const).mem_nhds
      (by simpa using hb)
  constructor <;> intro hz
  · have h := analyticOnNhd_upperRecip hb' hn'
    rw [hre] at h
    refine h.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_upperRecip hb hn)
      (convex_halfSpace_im_gt (-b.re)).isPreconnected (z₀ := 0) (by simpa using hb) ?_ hz
    filter_upwards [hband] with u hu
    rw [(continuation_eq_of_abs_im_lt hb hn hu).1]
    have h' := (continuation_eq_of_abs_im_lt hb' hn' (z := u) (by rwa [hre])).1
    rw [hre] at h'
    rw [h', faddeevPhiLog_inv]
  · have h := analyticOnNhd_lowerValue hb' hn'
    rw [hre] at h
    refine h.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_lowerValue hb hn)
      (convex_halfSpace_im_lt b.re).isPreconnected (z₀ := 0) (by simpa using hb) ?_ hz
    filter_upwards [hband] with u hu
    rw [(continuation_eq_of_abs_im_lt hb hn hu).2]
    have h' := (continuation_eq_of_abs_im_lt hb' hn' (z := u) (by rwa [hre])).2
    rw [hre] at h'
    rw [h', faddeevPhiLog_inv]

/-- On the unit circle the quantum dilogarithm is the reciprocal of the upper continuation above
the lower edge of the band, and the lower continuation below the upper edge. -/
theorem faddeevPhiC_eq_continuation {b : ℂ} (hb : 0 < b.re) (hn : normSq b = 1) (z : ℂ) :
    (-b.re < z.im → faddeevPhiC b z = (upperRecip b ⌊z.im / b.re⌋₊ z)⁻¹) ∧
      (z.im < b.re → faddeevPhiC b z = lowerValue b ⌊-z.im / b.re⌋₊ z) := by
  have hp : faddeevPeriod b = b := by
    rw [faddeevPeriod, if_pos (inv_re_of_normSq_eq_one hn).ge]
  have h0 : |z.im| < b.re → faddeevPhiC b z = exp (faddeevPhiLog b z) := fun h => by
    have : ⌊|z.im| / b.re⌋₊ = 0 := Nat.floor_eq_zero.2 (by rwa [div_lt_one hb])
    simp [faddeevPhiC, hp, this, hb.not_ge, hb.le.not_gt]
  constructor <;> intro hz
  · rcases lt_or_ge |z.im| b.re with h | h
    · rw [h0 h, (continuation_eq_of_abs_im_lt hb hn h).1, Complex.exp_neg, inv_inv]
    · have hz0 : 0 ≤ z.im := by
        by_contra hc
        rw [abs_of_neg (not_le.1 hc)] at h
        linarith
      simp only [faddeevPhiC, hp, hb.not_ge, hb.le.not_gt, if_false, if_pos hz0, abs_of_nonneg hz0,
          upperRecip,
        mul_inv_rev, Complex.exp_neg, inv_inv, div_eq_mul_inv]
  · rcases lt_or_ge |z.im| b.re with h | h
    · rw [h0 h, (continuation_eq_of_abs_im_lt hb hn h).2]
    · have hz0 : z.im < 0 := by
        by_contra hc
        rw [abs_of_nonneg (not_lt.1 hc)] at h
        linarith
      simp only [faddeevPhiC, hp, hb.not_ge, hb.le.not_gt, if_false, if_neg hz0.not_ge,
          abs_of_neg hz0,
        lowerValue]

/-- For real `b + b⁻¹ > 0` the quantum dilogarithm is meromorphic on the plane. -/
theorem meromorphic_faddeevPhiC {b : ℂ} (hb : 0 < b.re) (hr : b.im = 0 ∨ normSq b = 1) :
    Meromorphic (faddeevPhiC b) := by
  intro z
  rcases hr with him | hn
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = b := ⟨b.re, Complex.ext rfl (by simp [him])⟩
    have hr0 : 0 < r := by simpa using hb
    rw [funext (faddeevPhiC_ofReal hr0)]
    exact StateIntegral.meromorphicAt_faddeevPhi hr0 z
  · rcases lt_or_ge (-b.re) z.im with h | h
    · refine ((analyticOnNhd_upperRecip hb hn z h).meromorphicAt.inv).congr ?_
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_im).mem_nhds h)]
        with u hu
      exact ((faddeevPhiC_eq_continuation hb hn u).1 hu).symm
    · have h' : z.im < b.re := by linarith
      refine ((analyticOnNhd_lowerValue hb hn z h').meromorphicAt).congr ?_
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_im continuous_const).mem_nhds h')]
        with u hu
      exact ((faddeevPhiC_eq_continuation hb hn u).2 hu).symm

/-- For real `b + b⁻¹ > 0` the quantum dilogarithm is unchanged by inverting `b`. -/
theorem faddeevPhiC_inv_apply {b : ℂ} (hb : 0 < b.re) (hr : b.im = 0 ∨ normSq b = 1) (z : ℂ) :
    faddeevPhiC b⁻¹ z = faddeevPhiC b z := by
  have hb' : 0 < b⁻¹.re := inv_re_pos hb
  rcases hr with him | hn
  · have hp : faddeevPeriod b⁻¹ = faddeevPeriod b := by
      simp only [faddeevPeriod, inv_inv]
      split_ifs with h1 h2 h2
      · refine Complex.ext (le_antisymm h1 h2) ?_
        simp [inv_im, him]
      · rfl
      · rfl
      · exact absurd (le_of_not_ge h1) h2
    simp only [faddeevPhiC, hp, faddeevPhiLog_inv, hb.not_ge, hb'.not_ge, hb.le.not_gt,
      hb'.le.not_gt, if_false]
  · have hre := inv_re_of_normSq_eq_one hn
    have hn' : normSq b⁻¹ = 1 := by simp [hn]
    rcases lt_or_ge (-b.re) z.im with h | h
    · rw [(faddeevPhiC_eq_continuation hb hn z).1 h,
        (faddeevPhiC_eq_continuation hb' hn' z).1 (by rwa [hre]), hre,
        (continuation_inv hb hn z).1 h]
    · have h' : z.im < b.re := by linarith
      rw [(faddeevPhiC_eq_continuation hb hn z).2 h',
        (faddeevPhiC_eq_continuation hb' hn' z).2 (by rwa [hre]), hre,
        (continuation_inv hb hn z).2 h']

end AndersenKashaev
