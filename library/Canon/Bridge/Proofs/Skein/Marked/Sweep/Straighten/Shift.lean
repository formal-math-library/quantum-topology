/-
Small periodic shifts of the plane which straighten finitely many paths of points.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Radial shifts

Finitely many paths which start at distinct points of the annulus are straightened near their
start by a periodic family of small shifts of the plane, one for each time, which is zero at time
zero, at late times and outside the heights between zero and one.

## Main results

* `Skein.MarkedBridge.exists_radialShift`: the shifts.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Skein.MarkedBridge

/-- The square of a periodic distance to the origin. -/
def periodicGap (y : ℝ × ℝ) : ℝ := Real.sin (Real.pi * y.1) ^ 2 + y.2 ^ 2

theorem contDiff_periodicGap : ContDiff ℝ ∞ periodicGap :=
  ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).pow 2).add (contDiff_snd.pow 2)

theorem periodicGap_nonneg (y : ℝ × ℝ) : 0 ≤ periodicGap y := by
  unfold periodicGap
  positivity

theorem periodicGap_add_int (y : ℝ × ℝ) (k : ℤ) :
    periodicGap (y.1 + k, y.2) = periodicGap y := by
  simp only [periodicGap, mul_add]
  rw [show Real.pi * (k : ℝ) = k * Real.pi from mul_comm _ _, Real.sin_add_int_mul_pi]
  rcases Int.even_or_odd k with h | h <;> simp [h.neg_one_zpow]

/-- The gap vanishes only over the origin. -/
theorem exists_int_of_periodicGap_eq_zero {y : ℝ × ℝ} (h : periodicGap y = 0) :
    ∃ k : ℤ, y = ((k : ℝ), 0) := by
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  exact ⟨k, Prod.ext (mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -hk))
    (pow_eq_zero_iff two_ne_zero |>.1 h2)⟩

/-- A periodic bump has bounded differential. -/
theorem exists_norm_fderiv_le {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : ∀ (y : ℝ × ℝ) (k : ℤ), f (y.1 + k, y.2) = f y)
    (hzero : ∀ y : ℝ × ℝ, 1 < |y.2| → f y = 0) : ∃ C, ∀ y, ‖fderiv ℝ f y‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 0, fun y => ?_⟩
  by_cases hy : 1 < |y.2|
  · have h : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds hy] with z hz
      exact hzero z hz
    rw [h.fderiv_eq]
    simp
  · set k : ℤ := ⌊y.1⌋
    have e : f = fun z => f (z + (((-k : ℤ) : ℝ), (0 : ℝ))) := funext fun z => by
      rw [← hper z (-k)]
      exact congrArg f (Prod.ext (by simp) (by simp))
    rw [e, fderiv_comp_add_right]
    refine le_max_of_le_left (hC _ ⟨?_, ?_⟩)
    · simp only [Prod.fst_add, Int.cast_neg]
      exact ⟨by linarith [Int.floor_le y.1], by linarith [Int.lt_floor_add_one y.1]⟩
    · simp only [Prod.snd_add, add_zero]
      exact abs_le.1 (not_lt.1 hy)

/-- **The shifts.** -/
theorem exists_radialShift {ι : Type*} [Finite ι] {x : ι → ℝ × ℝ}
    (hx : ∀ p q (k : ℤ), x q = x p + ((k : ℝ), 0) → p = q)
    (hx01 : ∀ p, (x p).2 ∈ Ioo (0 : ℝ) 1) {X : ι → ℝ → ℝ × ℝ}
    (hX : ∀ p, ContDiff ℝ ∞ (X p)) (hX0 : ∀ p, X p 0 = x p) {R : ℝ} (hR : 0 < R) :
    ∃ (r₀ : ℝ) (V : (ℝ × ℝ) × ℝ → ℝ × ℝ), 0 < r₀ ∧ r₀ ≤ R ∧ ContDiff ℝ ∞ V ∧
      (∀ (y : ℝ × ℝ) r (k : ℤ), V ((y.1 + k, y.2), r) = V (y, r)) ∧
      (∀ y, V (y, 0) = 0) ∧ (∀ y r, 2 * r₀ ≤ r → V (y, r) = 0) ∧
      (∀ (y : ℝ × ℝ) r, y.2 ∉ Ioo (0 : ℝ) 1 → V (y, r) = 0) ∧
      (∀ y y' r, 0 ≤ r → ‖V (y, r) - V (y', r)‖ ≤ 2⁻¹ * ‖y - y'‖) ∧
      ∀ p, ∀ r ∈ Icc 0 r₀, V (X p r, r) = x p - X p r := by
  classical
  have := Fintype.ofFinite ι
  -- the radius of the bumps
  obtain ⟨a, ha, ha1, hagap, hah⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      (∀ p q, p ≠ q → a < periodicGap (x p - x q)) ∧
      ∀ p, a ≤ (x p).2 ^ 2 ∧ a ≤ (1 - (x p).2) ^ 2 := by
    have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p q, p ≠ q → a < periodicGap (x p - x q) :=
      eventually_all.2 fun p => eventually_all.2 fun q => by
        by_cases hpq : p = q
        · exact Eventually.of_forall fun _ h => absurd hpq h
        · have hpos : 0 < periodicGap (x p - x q) :=
            (periodicGap_nonneg _).lt_of_ne fun h => by
              obtain ⟨k, hk⟩ := exists_int_of_periodicGap_eq_zero h.symm
              exact hpq (hx q p k (by rw [← hk]; abel)).symm
          filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with a ha _ using ha
    have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p, a ≤ (x p).2 ^ 2 ∧ a ≤ (1 - (x p).2) ^ 2 :=
      eventually_all.2 fun p => by
        filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds (sq_pos_of_pos (hx01 p).1)),
          nhdsWithin_le_nhds (eventually_le_nhds (sq_pos_of_pos (sub_pos.2 (hx01 p).2)))]
          with a h h' using ⟨h, h'⟩
    have h3 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ≤ 1 := nhdsWithin_le_nhds (eventually_le_nhds one_pos)
    have h4 : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
    obtain ⟨a, ⟨⟨h1, h2⟩, ha1⟩, ha⟩ := (((h1.and h2).and h3).and h4).exists
    exact ⟨a, ha, ha1, h1, h2⟩
  let ψ : ℝ × ℝ → ℝ := fun y => 1 - SmoothReparam.step (a / 2) a (periodicGap y)
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_const.sub ((SmoothReparam.contDiff_step _ _).comp contDiff_periodicGap)
  have hψ0 : ∀ y, a ≤ periodicGap y → ψ y = 0 := fun y hy => by
    simp only [ψ, SmoothReparam.step_of_ge (half_lt_self ha) hy, sub_self]
  have hψ1 : ∀ y, periodicGap y ≤ a / 2 → ψ y = 1 := fun y hy => by
    simp only [ψ, SmoothReparam.step_of_le (half_lt_self ha) hy, sub_zero]
  obtain ⟨C, hC⟩ := exists_norm_fderiv_le hψ
    (fun y k => by simp only [ψ, periodicGap_add_int]) fun y hy => hψ0 y <| by
      have : (1 : ℝ) ≤ y.2 ^ 2 := by nlinarith [sq_abs y.2, abs_nonneg y.2]
      unfold periodicGap
      nlinarith [sq_nonneg (Real.sin (Real.pi * y.1))]
  have hLip : ∀ y y', |ψ y - ψ y'| ≤ C * ‖y - y'‖ := fun y y' =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hψ.differentiable (by simp)) z)
      (fun z _ => hC z) (mem_univ y') (mem_univ y)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- the time up to which the paths stay in their bumps
  set η : ℝ := 1 / (2 * ((Fintype.card ι : ℝ) + 1) * (C + 1))
  have hη : 0 < η := by positivity
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p, ‖x p - X p r‖ < η ∧ periodicGap (X p r - x p) < a / 2 ∧
      ∀ q, q ≠ p → a < periodicGap (X p r - x q) := by
    refine eventually_all.2 fun p => ?_
    have hc : Continuous (X p) := (hX p).continuous
    have hg : ∀ z, Continuous fun r => periodicGap (X p r - z) := fun z =>
      contDiff_periodicGap.continuous.comp (hc.sub continuous_const)
    refine (Tendsto.eventually_lt_const (v := ‖x p - X p 0‖)
      (by rw [hX0, sub_self, norm_zero]; exact hη) ((continuous_const.sub hc).norm.tendsto 0)).and
      ((Tendsto.eventually_lt_const (v := periodicGap (X p 0 - x p)) (by
          rw [hX0, sub_self]; simpa [periodicGap] using half_pos ha) ((hg _).tendsto 0)).and
        (eventually_all.2 fun q => ?_))
    by_cases hqp : q = p
    · exact Eventually.of_forall fun _ h => absurd hqp h
    · have h := Tendsto.eventually_const_lt (v := periodicGap (X p 0 - x q))
        (by rw [hX0]; exact hagap p q (Ne.symm hqp)) ((hg (x q)).tendsto 0)
      filter_upwards [h] with r hr _ using hr
  obtain ⟨e, he, hev⟩ := Metric.eventually_nhds_iff.1 hsmall
  set r₀ : ℝ := min R (e / 4)
  have hr₀ : 0 < r₀ := lt_min hR (by positivity)
  have hnear : ∀ r ∈ Icc 0 (2 * r₀), ∀ p, ‖x p - X p r‖ < η ∧
      periodicGap (X p r - x p) < a / 2 ∧ ∀ q, q ≠ p → a < periodicGap (X p r - x q) :=
    fun r hr => hev (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      linarith [hr.2, min_le_right R (e / 4)])
  let ρ : ℝ → ℝ := fun r => 1 - SmoothReparam.step r₀ (2 * r₀) r
  have hρ : ∀ r, ρ r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨by simp only [ρ]; linarith [SmoothReparam.step_le_one r₀ (2 * r₀) r],
      by simp only [ρ]; linarith [SmoothReparam.step_nonneg r₀ (2 * r₀) r]⟩
  have hρ0 : ∀ r, 2 * r₀ ≤ r → ρ r = 0 := fun r hr => by
    simp only [ρ, SmoothReparam.step_of_ge (by linarith : r₀ < 2 * r₀) hr, sub_self]
  have hρ1 : ∀ r, r ≤ r₀ → ρ r = 1 := fun r hr => by
    simp only [ρ, SmoothReparam.step_of_le (by linarith : r₀ < 2 * r₀) hr, sub_zero]
  refine ⟨r₀, fun z => ∑ p, (ρ z.2 * ψ (z.1 - x p)) • (x p - X p z.2), hr₀, min_le_left _ _,
    ContDiff.sum fun p _ => ((contDiff_const.sub ((SmoothReparam.contDiff_step _ _).comp
      contDiff_snd)).mul (hψ.comp (contDiff_fst.sub contDiff_const))).smul
        (contDiff_const.sub ((hX p).comp contDiff_snd)), fun y r k => ?_, fun y => ?_,
    fun y r hr => ?_, fun y r hy => ?_, fun y y' r hr => ?_, fun p r hr => ?_⟩
  · refine Finset.sum_congr rfl fun p _ => ?_
    have e' : ((y.1 + (k : ℝ), y.2) - x p : ℝ × ℝ) = ((y - x p).1 + k, (y - x p).2) :=
      Prod.ext (by simp; ring) (by simp)
    simp only [ψ, e', periodicGap_add_int]
  · simp [hX0]
  · simp [hρ0 r hr]
  · refine Finset.sum_eq_zero fun p _ => ?_
    have hp := hah p
    have hge : a ≤ periodicGap (y - x p) := by
      have h0 := hx01 p
      have hsq : a ≤ (y - x p).2 ^ 2 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hy
        simp only [Prod.snd_sub]
        rcases hy with hy | hy
        · nlinarith [hp.1, h0.1]
        · nlinarith [hp.2, h0.2]
      unfold periodicGap
      nlinarith [sq_nonneg (Real.sin (Real.pi * (y - x p).1))]
    simp [hψ0 _ hge]
  · by_cases hr2 : 2 * r₀ ≤ r
    · simp only [hρ0 r hr2, zero_mul, zero_smul, Finset.sum_const_zero, sub_self, norm_zero]
      positivity
    have hr' : r ∈ Icc 0 (2 * r₀) := ⟨hr, (not_le.1 hr2).le⟩
    simp only [← Finset.sum_sub_distrib, ← sub_smul, ← mul_sub]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_card_nsmul _ _ (C * ‖y - y'‖ * η) fun p _ => ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ r).1]
      have h1 : |ψ (y - x p) - ψ (y' - x p)| ≤ C * ‖y - y'‖ := by
        simpa using hLip (y - x p) (y' - x p)
      have h2 : ρ r * |ψ (y - x p) - ψ (y' - x p)| ≤ C * ‖y - y'‖ :=
        (mul_le_of_le_one_left (abs_nonneg _) (hρ r).2).trans h1
      exact mul_le_mul h2 (hnear r hr' p).1.le (norm_nonneg _) (by positivity)
    · rw [nsmul_eq_mul, Finset.card_univ]
      have h1 : (Fintype.card ι : ℝ) * C ≤ ((Fintype.card ι : ℝ) + 1) * (C + 1) := by
        nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
      have h2 : (Fintype.card ι : ℝ) * C * η ≤ 2⁻¹ := by
        rw [show η = 1 / (2 * ((Fintype.card ι : ℝ) + 1) * (C + 1)) from rfl, mul_one_div,
          div_le_iff₀ (by positivity)]
        linarith
      calc (Fintype.card ι : ℝ) * (C * ‖y - y'‖ * η)
          = (Fintype.card ι : ℝ) * C * η * ‖y - y'‖ := by ring
        _ ≤ 2⁻¹ * ‖y - y'‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  · have hr' : r ∈ Icc 0 (2 * r₀) := ⟨hr.1, hr.2.trans (by linarith)⟩
    obtain ⟨-, h1, h2⟩ := hnear r hr' p
    show ∑ q, _ = _
    rw [Finset.sum_eq_single p (fun q _ hq => ?_) (fun h => absurd (Finset.mem_univ p) h)]
    · simp only [hψ1 _ h1.le, hρ1 r hr.2, one_mul, one_smul]
    · simp only [hψ0 _ (h2 q hq).le, mul_zero, zero_smul]

end Skein.MarkedBridge
