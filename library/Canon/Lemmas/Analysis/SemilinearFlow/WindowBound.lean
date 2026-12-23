/-
Bounds for the solutions of a linear equation in a Hilbert space on windows of the time.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LocalBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.PathPlancherel

/-!
# Bounds on windows

Let `v' + D v + B v = f`, where `D` is a diagonal operator and `D + B` is bounded below on the
imaginary axis.  At the middle of a long interval `v` is as small as `f` on the interval, up to an
error that is small compared with `v` on the interval.  So bounded solutions are bounded by the
right hand side.

## Main results

* `SemilinearFlow.exists_norm_sq_le_window`: the bound in the middle of an interval.
* `SemilinearFlow.exists_norm_solution_le`: the bound for bounded solutions.
-/

open MeasureTheory Set
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace SemilinearFlow

/-- A function of the time which is one near `t₀` and zero far from it. -/
private theorem exists_window (t₀ : ℝ) {R : ℝ} (hR : 2 ≤ R) : ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧
    (∀ t, R ≤ |t - t₀| → φ t = 0) ∧ (∀ t, |t - t₀| ≤ 1 → φ t = 1) ∧
      (∀ t, |φ t| ≤ 1) ∧ ∀ t, |deriv φ t| ≤ 8 / R := by
  have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hR0 : 0 < R := by linarith
  have hd (x : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (hσ.differentiable one_ne_zero x).hasDerivAt
  have h0 (x : ℝ) : 0 ≤ deriv Real.smoothTransition x := Real.smoothTransition.monotone.deriv_nonneg
  refine ⟨fun t => Real.smoothTransition (2 - 2 / R * (t - t₀)) *
    Real.smoothTransition (2 + 2 / R * (t - t₀)), ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_,
      fun t => ?_⟩
  · exact (hσ.comp (by fun_prop)).mul (hσ.comp (by fun_prop))
  · have h1 : 2 ≤ 2 / R * |t - t₀| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR0]
      linarith
    beta_reduce
    obtain h2 | h2 := abs_cases (t - t₀) <;> rw [h2.1] at h1
    · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - _) (by linarith), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := 2 + _) (by linarith), mul_zero]
  · have h1 : |2 / R * (t - t₀)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (div_pos two_pos hR0), div_mul_eq_mul_div, div_le_one hR0]
      linarith
    have h2 := abs_le.1 h1
    beta_reduce
    rw [Real.smoothTransition.one_of_one_le (x := 2 - _) (by linarith [h2.2]),
      Real.smoothTransition.one_of_one_le (x := 2 + _) (by linarith [h2.1]), one_mul]
  · rw [abs_of_nonneg
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · have e1 := (hd (2 - 2 / R * (t - t₀))).comp t
      ((((hasDerivAt_id t).sub_const t₀).const_mul (2 / R)).const_sub 2)
    have e2 := (hd (2 + 2 / R * (t - t₀))).comp t
      ((((hasDerivAt_id t).sub_const t₀).const_mul (2 / R)).const_add 2)
    have e3 := (e1.mul e2).deriv
    have e4 : deriv (fun t => Real.smoothTransition (2 - 2 / R * (t - t₀)) *
        Real.smoothTransition (2 + 2 / R * (t - t₀))) t = _ := e3
    rw [e4]
    have h1 := mul_le_mul (Real.deriv_smoothTransition_le_two (2 - 2 / R * (t - t₀)))
      (Real.smoothTransition.le_one (2 + 2 / R * (t - t₀))) (Real.smoothTransition.nonneg _)
      zero_le_two
    have h2 := mul_le_mul (Real.deriv_smoothTransition_le_two (2 + 2 / R * (t - t₀)))
      (Real.smoothTransition.le_one (2 - 2 / R * (t - t₀))) (Real.smoothTransition.nonneg _)
      zero_le_two
    have h3 := mul_nonneg (h0 (2 - 2 / R * (t - t₀)))
      (Real.smoothTransition.nonneg (2 + 2 / R * (t - t₀)))
    have h4 := mul_nonneg (h0 (2 + 2 / R * (t - t₀)))
      (Real.smoothTransition.nonneg (2 - 2 / R * (t - t₀)))
    have h5 : 0 < 2 / R := by positivity
    simp only [Function.comp_apply, id, mul_one]
    rw [show (8 : ℝ) / R = 2 / R * 4 by ring, abs_le]
    constructor <;> nlinarith

variable {ι H : Type*} [Countable ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {B : H →L[ℝ] H} {c : ℝ}

/-- **The bound on a window** of the length `2 R` around `t₀`. -/
theorem exists_norm_sq_le_window (h : IsClear b lam B c) (hc : 0 < c) :
    ∃ K > 0, ∀ {f v : ℝ → H}, Continuous f → Continuous v →
      IsSolution b lam (fun t => f t - B (v t)) v → ∀ {t₀ R η V : ℝ}, 2 ≤ R →
        (∀ t, |t - t₀| ≤ R → ‖f t‖ ≤ η) → (∀ t, |t - t₀| ≤ R → ‖v t‖ ≤ V) →
          ‖v t₀‖ ^ 2 ≤ K * (R * η ^ 2 + V ^ 2 / R) := by
  refine ⟨(2 + 2 * ‖B‖ ^ 2) * (256 / c ^ 2) + 2, by positivity,
    fun {f v} hf hv hs {t₀ R η V} hR hη hV => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨φ, hφ, hφ0, hφ1, hφn, hφ'⟩ := exists_window t₀ hR
  have hφd (t : ℝ) : HasDerivAt φ (deriv φ t) t := (hφ.differentiable one_ne_zero t).hasDerivAt
  have hφc := hφ.continuous
  have hφc' := hφ.continuous_deriv le_rfl
  have hφs : HasCompactSupport φ := .intro (isCompact_Icc (a := t₀ - R) (b := t₀ + R))
    fun t ht => hφ0 t (le_of_not_gt fun h1 => ht
      ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩)
  set g : ℝ → H := fun t => φ t • f t + deriv φ t • v t
  have hw : IsSolution b lam (fun t => g t - B (φ t • v t)) fun t => φ t • v t := fun k t => by
    simp only [inner_smul_right]
    refine ((hφd t).mul (hs k t)).congr_deriv ?_
    simp only [g, inner_sub_right, inner_add_right, inner_smul_right, map_smul]
    ring
  have h1 := h.mul_integral_norm_sq_le hw (by fun_prop) (by fun_prop) hφs.smul_right
  have hη0 := (norm_nonneg _).trans (hη t₀ (by simp [hR0.le]))
  have hV0 := (norm_nonneg _).trans (hV t₀ (by simp [hR0.le]))
  have h2 (t : ℝ) : ‖g t‖ ^ 2 ≤ (Icc (t₀ - R) (t₀ + R)).indicator
      (fun _ => 2 * η ^ 2 + 128 * (V ^ 2 / R ^ 2)) t := by
    by_cases ht : t ∈ Icc (t₀ - R) (t₀ + R)
    · have ht' : |t - t₀| ≤ R := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have e1 : ‖g t‖ ≤ η + 8 / R * V := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hφn t)).trans (hη t ht')
        · rw [norm_smul]
          exact mul_le_mul (hφ' t) (hV t ht') (norm_nonneg _) (by positivity)
      rw [indicator_of_mem ht]
      refine (pow_le_pow_left₀ (norm_nonneg _) e1 2).trans ?_
      have e2 : (8 / R * V) ^ 2 = 64 * (V ^ 2 / R ^ 2) := by ring
      nlinarith [sq_nonneg (η - 8 / R * V)]
    · have ht' : R < |t - t₀| := not_le.1 fun h' => ht
        ⟨by linarith [(abs_le.1 h').1], by linarith [(abs_le.1 h').2]⟩
      have e1 : φ =ᶠ[nhds t] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun s : ℝ =>
          |s - t₀|)).mem_nhds ht'] with s hs using hφ0 s (le_of_lt hs)
      rw [indicator_of_notMem ht]
      simp [g, e1.deriv_eq, e1.eq_of_nhds]
  have h3 : ∫ t, ‖g t‖ ^ 2 ≤ 2 * R * (2 * η ^ 2 + 128 * (V ^ 2 / R ^ 2)) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
      (continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc)
        (ae_of_all _ h2)).trans_eq ?_
    rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
      smul_eq_mul]
    ring
  have h4 : ∫ t in (t₀ - 1)..(t₀ + 1), ‖v t‖ ^ 2 ≤ ∫ t, ‖φ t • v t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_fun measurableSet_Ioc
      fun t ht => by
        rw [← one_smul ℝ (v t), ← hφ1 t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]]
    exact setIntegral_le_integral (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hφs.smul_right.comp_left (g := fun x : H => ‖x‖ ^ 2) (by simp)))
      (ae_of_all _ fun t => sq_nonneg _)
  have h5 := norm_sq_le_integral hs (by fun_prop) hv t₀
  have h6 : ∫ t in (t₀ - 1)..(t₀ + 1), (2 * ‖v t‖ ^ 2 + ‖f t - B (v t)‖ ^ 2) ≤
      (2 + 2 * ‖B‖ ^ 2) * (∫ t in (t₀ - 1)..(t₀ + 1), ‖v t‖ ^ 2) + 4 * η ^ 2 := by
    have e1 : (2 + 2 * ‖B‖ ^ 2) * (∫ t in (t₀ - 1)..(t₀ + 1), ‖v t‖ ^ 2) + 4 * η ^ 2 =
        ∫ t in (t₀ - 1)..(t₀ + 1), ((2 + 2 * ‖B‖ ^ 2) * ‖v t‖ ^ 2 + 2 * η ^ 2) := by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [e1]
    refine intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have e2 := hη t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have e3 := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le (f t) (B (v t))).trans (add_le_add e2 (B.le_opNorm (v t)))) 2
    nlinarith [sq_nonneg (η - ‖B‖ * ‖v t‖)]
  have h7 : ∫ t in (t₀ - 1)..(t₀ + 1), ‖v t‖ ^ 2 ≤
      2 * R * (2 * η ^ 2 + 128 * (V ^ 2 / R ^ 2)) / c ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_left h4 (sq_nonneg c)).trans (h1.trans h3)
  have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 + 2 * ‖B‖ ^ 2 by positivity)
  refine (h5.trans (h6.trans (add_le_add_left h8 _))).trans ?_
  have h9 : 2 * R * (2 * η ^ 2 + 128 * (V ^ 2 / R ^ 2)) / c ^ 2 =
      (4 * R * η ^ 2 + 256 * (V ^ 2 / R)) / c ^ 2 := by
    field_simp
    ring
  have hX : 2 * η ^ 2 ≤ R * η ^ 2 := mul_le_mul_of_nonneg_right hR (sq_nonneg η)
  have hY : 0 ≤ V ^ 2 / R := by positivity
  have hA : 0 ≤ (2 + 2 * ‖B‖ ^ 2) / c ^ 2 * (R * η ^ 2) := by positivity
  have e1 : (2 + 2 * ‖B‖ ^ 2) * ((4 * R * η ^ 2 + 256 * (V ^ 2 / R)) / c ^ 2) =
      4 * ((2 + 2 * ‖B‖ ^ 2) / c ^ 2 * (R * η ^ 2)) +
        256 * ((2 + 2 * ‖B‖ ^ 2) / c ^ 2 * (V ^ 2 / R)) := by ring
  have e2 : ((2 + 2 * ‖B‖ ^ 2) * (256 / c ^ 2) + 2) * (R * η ^ 2 + V ^ 2 / R) =
      256 * ((2 + 2 * ‖B‖ ^ 2) / c ^ 2 * (R * η ^ 2)) +
        256 * ((2 + 2 * ‖B‖ ^ 2) / c ^ 2 * (V ^ 2 / R)) + 2 * (R * η ^ 2) + 2 * (V ^ 2 / R) := by
    ring
  rw [h9, e1, e2]
  linarith

/-- **Bounded solutions** are bounded by the right hand side. -/
theorem exists_norm_solution_le (h : IsClear b lam B c) (hc : 0 < c) : ∃ C, 0 ≤ C ∧ ∀ f v : ℝ →ᵇ H,
    IsSolution b lam (fun t => f t - B (v t)) v → ‖v‖ ≤ C * ‖f‖ := by
  obtain ⟨K, hK, hKb⟩ := exists_norm_sq_le_window h hc
  set R := max 2 (2 * K)
  have hR : 0 < R := two_pos.trans_le (le_max_left _ _)
  refine ⟨√(2 * K * R), Real.sqrt_nonneg _, fun f v hs => ?_⟩
  have h1 (t : ℝ) : ‖v t‖ ≤ √(K * R * ‖f‖ ^ 2 + ‖v‖ ^ 2 / 2) := by
    refine Real.le_sqrt_of_sq_le ((hKb f.continuous v.continuous hs (le_max_left 2 (2 * K))
      (fun s _ => f.norm_coe_le_norm s) fun s _ => v.norm_coe_le_norm s).trans ?_)
    have h2 : K * (‖v‖ ^ 2 / R) ≤ ‖v‖ ^ 2 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hR two_pos]
      nlinarith [le_max_right 2 (2 * K), sq_nonneg ‖v‖]
    linarith
  have h2 := pow_le_pow_left₀ (norm_nonneg v)
    ((BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)).2 h1) 2
  rw [Real.sq_sqrt (by positivity)] at h2
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

end SemilinearFlow
