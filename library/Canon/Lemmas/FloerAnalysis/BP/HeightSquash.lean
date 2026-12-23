/-
A change of height for the sites of band slides.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A change of height for the sites of band slides

A bounded increasing change of the coordinate across two parallel circles which keeps the height
near both circles and sends the two inner edges of their half planes strictly inside. It makes a
site of a band slide smaller, so that a marked point of its image can leave it.

## Main results

* `FloerAnalysis.exists_heightSquash`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace FloerAnalysis

/-- A smooth increasing bounded map of the line which is the identity on `[-4, 4]`. -/
private theorem exists_boundedLine : ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ y, 0 < deriv F y) ∧
    (∀ y ∈ Icc (-4 : ℝ) 4, F y = y) ∧ ∀ y, |F y| < 60 := by
  set σ : ℝ → ℝ := fun y => Real.smoothTransition ((y ^ 2 - 16) / 9)
  set f : ℝ → ℝ := fun y => (1 - σ y) + σ y * (1 / (1 + y ^ 2))
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hf : ContDiff ℝ ∞ f := (contDiff_const.sub hσ).add
    (hσ.mul (contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) fun y => by positivity))
  have hσ01 : ∀ y, 0 ≤ σ y ∧ σ y ≤ 1 := fun y =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hpos : ∀ y, 0 < f y := fun y => by
    rcases (hσ01 y).2.lt_or_eq with h | h
    · have := mul_nonneg (hσ01 y).1 (show (0 : ℝ) ≤ 1 / (1 + y ^ 2) by positivity)
      show 0 < (1 - σ y) + _
      linarith
    · show 0 < (1 - σ y) + _
      rw [h]
      simp
      positivity
  have hle : ∀ y, f y ≤ 26 / (1 + y ^ 2) := fun y => by
    have h1 : 1 / (1 + y ^ 2) ≤ 26 / (1 + y ^ 2) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    rcases le_or_gt (y ^ 2) 25 with h | h
    · have h2 : (1 : ℝ) ≤ 26 / (1 + y ^ 2) := (one_le_div (by positivity)).2 (by linarith)
      obtain ⟨ha, hb⟩ := hσ01 y
      show (1 - σ y) + σ y * _ ≤ _
      nlinarith
    · have : σ y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      show (1 - σ y) + σ y * _ ≤ _
      rw [this]
      linarith
  set F : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, f t
  have hFd : ∀ y, HasDerivAt F (f y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  have hFderiv : deriv F = f := funext fun y => (hFd y).deriv
  refine ⟨F, contDiff_infty_iff_deriv.2 ⟨fun y => (hFd y).differentiableAt, hFderiv ▸ hf⟩,
    fun y => hFderiv ▸ hpos y, fun y hy => ?_, fun y => ?_⟩
  · have hone : EqOn f (fun _ => 1) (uIcc 0 y) := fun t ht => by
      have ht' : t ∈ Icc (-4 : ℝ) 4 :=
        uIcc_subset_Icc (by norm_num) hy ht
      have : σ t = 0 := Real.smoothTransition.zero_of_nonpos (by
        rw [div_le_iff₀ (by norm_num)]
        nlinarith [ht'.1, ht'.2])
      show (1 - σ t) + σ t * _ = 1
      simp [this]
    show ∫ t in (0 : ℝ)..y, f t = y
    rw [intervalIntegral.integral_congr hone]
    simp
  · have hG : Monotone fun t => 26 * Real.arctan t - F t := monotone_of_hasDerivAt_nonneg
      (fun t => ((Real.hasDerivAt_arctan t).const_mul 26).sub (hFd t))
      fun t => by
        show (0 : ℝ) ≤ 26 * (1 / (1 + t ^ 2)) - f t
        rw [mul_one_div]
        linarith [hle t]
    have hF : Monotone F := monotone_of_hasDerivAt_nonneg hFd fun t => (hpos t).le
    have h0 : F 0 = 0 := intervalIntegral.integral_same
    have hπ := Real.pi_le_four
    have h1 := Real.arctan_lt_pi_div_two y
    have h2 := Real.neg_pi_div_two_lt_arctan y
    rcases le_total 0 y with hy | hy
    · have a := hG hy
      have b := hF hy
      simp only [Real.arctan_zero, h0] at a b
      rw [abs_lt]
      constructor <;> linarith
    · have a := hG hy
      have b := hF hy
      simp only [Real.arctan_zero, h0] at a b
      rw [abs_lt]
      constructor <;> linarith

/-- A bounded increasing change of height which keeps the height near `0` and near `3` and moves
the height `1` down and the height `2` up. -/
theorem exists_heightSquash : ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ y, 0 < deriv s y) ∧
    (∀ y, |y| ≤ 1 / 2 → s y = y) ∧ (∀ y, |y - 3| ≤ 1 / 2 → s y = y) ∧
    s 1 < 1 ∧ 2 < s 2 ∧ ∀ y, |s y| < 60 := by
  obtain ⟨F, hF, hF', hFid, hFb⟩ := exists_boundedLine
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := (b.contDiff (n := 1)).continuous_deriv le_rfl |>.bounded_above_of_compact_support
    b.hasCompactSupport.deriv
  set δ : ℝ := 1 / (4 * (|C| + 1))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := by
    show 1 / (4 * (|C| + 1)) ≤ 1 / 4
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [abs_nonneg C])
  have hδC : ∀ t, |δ * deriv b t| ≤ 1 / 4 := fun t => by
    rw [abs_mul, abs_of_pos hδ]
    have h := (Real.norm_eq_abs (deriv b t)) ▸ hC t
    calc δ * |deriv b t| ≤ δ * (|C| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) hδ.le
      _ = 1 / 4 := by simp only [δ]; field_simp
  set p : ℝ → ℝ := fun y => y - δ * b (y - 1) + δ * b (y - 2)
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hp : ContDiff ℝ ∞ p := (contDiff_id.sub (contDiff_const.mul
    (hb.comp (contDiff_id.sub contDiff_const)))).add (contDiff_const.mul
    (hb.comp (contDiff_id.sub contDiff_const)))
  have hpd : ∀ y, HasDerivAt p (1 - δ * deriv b (y - 1) + δ * deriv b (y - 2)) y := fun y => by
    have e : ∀ a : ℝ, HasDerivAt (fun x => δ * b (x - a)) (δ * deriv b (y - a)) y := fun a => by
      simpa using (((hb.differentiable (by simp) (y - a)).hasDerivAt.comp y
        ((hasDerivAt_id y).sub_const a)).const_mul δ)
    exact ((hasDerivAt_id y).sub (e 1)).add (e 2)
  have hpz : ∀ y : ℝ, 1 / 4 ≤ |y| → b y = 0 := fun y hy =>
    b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hy)
  have hbump : ∀ y, 0 ≤ b y ∧ b y ≤ 1 := fun y => ⟨b.nonneg, b.le_one⟩
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [b]))
  refine ⟨fun y => F (p y), hF.comp hp, fun y => ?_, fun y hy => ?_, fun y hy => ?_, ?_, ?_,
    fun y => hFb _⟩
  · have h := (hF.differentiable (by simp) (p y)).hasDerivAt.comp y (hpd y)
    rw [show (fun y => F (p y)) = F ∘ p from rfl, h.deriv]
    refine mul_pos (hF' _) ?_
    linarith [(abs_le.1 (hδC (y - 1))).2, (abs_le.1 (hδC (y - 2))).1]
  · obtain ⟨h1, h2⟩ := abs_le.1 hy
    have : p y = y := by
      simp only [p]
      rw [hpz (y - 1) (by rw [abs_sub_comm]; linarith [le_abs_self (1 - y)]),
        hpz (y - 2) (by rw [abs_sub_comm]; linarith [le_abs_self (2 - y)])]
      ring
    show F (p y) = y
    rw [this, hFid y ⟨by linarith, by linarith⟩]
  · obtain ⟨h1, h2⟩ := abs_le.1 hy
    have : p y = y := by
      simp only [p]
      rw [hpz (y - 1) (by linarith [le_abs_self (y - 1)]),
        hpz (y - 2) (by linarith [le_abs_self (y - 2)])]
      ring
    show F (p y) = y
    rw [this, hFid y ⟨by linarith, by linarith⟩]
  · have : p 1 = 1 - δ := by
      simp only [p, sub_self, hb0, hpz (1 - 2) (by norm_num)]
      ring
    show F (p 1) < 1
    rw [this, hFid _ ⟨by linarith, by linarith⟩]
    linarith
  · have : p 2 = 2 + δ := by
      simp only [p, sub_self, hb0, hpz (2 - 1) (by norm_num)]
      ring
    show 2 < F (p 2)
    rw [this, hFid _ ⟨by linarith, by linarith⟩]
    linarith

end FloerAnalysis

end
