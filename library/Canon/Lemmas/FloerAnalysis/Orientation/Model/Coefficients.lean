/-
The coefficients of the crossing of two lines and of the bigon.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.StripInverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two coefficients

At a crossing of two lines at a right angle the coefficient is the constant `π/2`; along the bigon
it is `π/2 tanh (π t / 2)`, whose constant mode has the kernel `1 / cosh (π t / 2)`.

## Main definitions

* `FloerAnalysis.Orientation.crossingCoefficient`, `FloerAnalysis.Orientation.bigonCoefficient`.
-/

open Set MeasureTheory Filter
open scoped ContDiff Real

noncomputable section

namespace FloerAnalysis.Orientation

/-- The coefficient `π/2`. -/
def crossingCoefficient : Coefficient where
  toFun _ := π / 2
  bound := 1
  bound_nonneg := zero_le_one
  smooth := contDiff_const
  abs_le_pi t := by simp [abs_of_pos Real.pi_div_two_pos]
  bounded i := ⟨π / 2, fun t => by
    rw [iteratedDeriv_const]
    split_ifs <;> simp [abs_of_pos Real.pi_div_two_pos, Real.pi_div_two_pos.le]⟩
  exists_zeroMode g K δ hg hδ hδ' hK := by
    have h1 : 1 ≤ π / 2 - δ := by linarith [Real.pi_gt_three]
    obtain ⟨c, hc, hb⟩ := exists_modeSolution (κ := fun _ => π / 2) continuous_const
      (Or.inl fun _ => le_rfl) hδ.le (by linarith) hg hK
    refine ⟨c, hc, fun t => (hb t).trans ?_⟩
    rw [one_mul]
    have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
    exact mul_le_mul_of_nonneg_right (div_le_self hK0 h1) (Real.exp_nonneg _)

/-- The function `π/2 tanh (π t / 2)`. -/
def bigonFun (t : ℝ) : ℝ := π / 2 * Real.tanh (π / 2 * t)

theorem hasDerivAt_tanh_mul (t : ℝ) :
    HasDerivAt (fun x => Real.tanh (π / 2 * x)) (π / 2 * (1 - Real.tanh (π / 2 * t) ^ 2)) t := by
  have h : HasDerivAt (fun x => Real.sinh (π / 2 * x) / Real.cosh (π / 2 * x))
      (π / 2 * (1 - Real.tanh (π / 2 * t) ^ 2)) t := by
    have hx : HasDerivAt (fun x : ℝ => π / 2 * x) (π / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (π / 2)
    refine (hx.sinh.div hx.cosh (Real.cosh_pos _).ne').congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    have := (Real.cosh_pos (π / 2 * t)).ne'
    field_simp
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun x => Real.tanh_eq_sinh_div_cosh _)

theorem contDiff_bigonFun : ContDiff ℝ ∞ bigonFun := by
  have e : bigonFun = fun t => π / 2 * (Real.sinh (π / 2 * t) / Real.cosh (π / 2 * t)) :=
    funext fun t => by rw [bigonFun, Real.tanh_eq_sinh_div_cosh]
  rw [e]
  exact contDiff_const.mul ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)) fun t => (Real.cosh_pos _).ne')

theorem exists_iteratedDeriv_bigonFun (i : ℕ) :
    ∃ P : Polynomial ℝ, iteratedDeriv i bigonFun = fun t => P.eval (Real.tanh (π / 2 * t)) := by
  induction i with
  | zero => exact ⟨Polynomial.C (π / 2) * Polynomial.X, funext fun t => by simp [bigonFun]⟩
  | succ i ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P.derivative * (Polynomial.C (π / 2) * (1 - Polynomial.X ^ 2)), funext fun t => ?_⟩
    rw [iteratedDeriv_succ, hP]
    refine ((Polynomial.hasDerivAt P _).comp t (hasDerivAt_tanh_mul t)).deriv.trans ?_
    simp

/-- The exponential solution of the bigon's constant mode is `1 / cosh (π t / 2)`. -/
theorem hasDerivAt_inv_cosh (t : ℝ) :
    HasDerivAt (fun x => (Real.cosh (π / 2 * x))⁻¹) (-(bigonFun t * (Real.cosh (π / 2 * t))⁻¹))
      t := by
  have hx : HasDerivAt (fun x : ℝ => π / 2 * x) (π / 2) t := by
    simpa using (hasDerivAt_id t).const_mul (π / 2)
  refine (hx.cosh.inv (Real.cosh_pos _).ne').congr_deriv ?_
  rw [bigonFun, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- The coefficient `π/2 tanh (π t / 2)`. -/
def bigonCoefficient : Coefficient where
  toFun := bigonFun
  bound := 2
  bound_nonneg := by norm_num
  smooth := contDiff_bigonFun
  abs_le_pi t := by
    rw [bigonFun, abs_mul, abs_of_pos Real.pi_div_two_pos]
    exact mul_le_of_le_one_right Real.pi_div_two_pos.le (Real.abs_tanh_lt_one _).le
  bounded i := by
    obtain ⟨P, hP⟩ := exists_iteratedDeriv_bigonFun i
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      P.continuousOn
    refine ⟨C, fun t => ?_⟩
    rw [hP, ← Real.norm_eq_abs]
    exact hC _ ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
  exists_zeroMode g K δ hg hδ hδ' hK := by
    have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
    set F : ℝ → ℝ := fun τ => g τ * Real.cosh (π / 2 * τ)
    have hF : Continuous F := hg.mul (Real.continuous_cosh.comp (by fun_prop))
    have h1 : 1 ≤ π / 2 - δ := by linarith [Real.pi_gt_three]
    refine ⟨fun t => (Real.cosh (π / 2 * t))⁻¹ * ∫ τ in (0 : ℝ)..t, F τ, fun t => ?_, fun t => ?_⟩
    · refine ((hasDerivAt_inv_cosh t).mul
        (hF.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv ?_
      have := (Real.cosh_pos (π / 2 * t)).ne'
      simp only [F]
      field_simp
      ring
    · have hI : |∫ τ in (0 : ℝ)..t, F τ| ≤ K * Real.exp ((π / 2 - δ) * |t|) := by
        have key : ∀ τ, |τ| ≤ |t| → |F τ| ≤ K * Real.exp ((π / 2 - δ) * |τ|) := fun τ _ => by
          rw [abs_mul, abs_of_pos (Real.cosh_pos _)]
          refine (mul_le_mul (hK τ) (show Real.cosh (π / 2 * τ) ≤ Real.exp (π / 2 * |τ|) from ?_)
            (Real.cosh_pos _).le (by positivity)).trans_eq ?_
          · rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_div_two_pos, Real.cosh_eq]
            have := Real.exp_le_exp.2 (show -(π / 2 * |τ|) ≤ π / 2 * |τ| by
              nlinarith [abs_nonneg τ, Real.pi_pos])
            linarith
          · rw [mul_assoc, ← Real.exp_add]
            ring_nf
        have hpos : ∀ {u : ℝ}, 0 ≤ u → u = |t| → ∀ {G : ℝ → ℝ}, Continuous G →
            (∀ τ ∈ Icc 0 u, |G τ| ≤ K * Real.exp ((π / 2 - δ) * τ)) →
            |∫ τ in (0 : ℝ)..u, G τ| ≤ K * Real.exp ((π / 2 - δ) * |t|) := by
          intro u hu hut G hG hb
          refine (intervalIntegral.abs_integral_le_integral_abs hu).trans ?_
          have hc : Continuous fun τ => K * Real.exp ((π / 2 - δ) * τ) := by fun_prop
          refine (intervalIntegral.integral_mono_on hu (hG.abs.intervalIntegrable _ _)
            (hc.intervalIntegrable _ _) hb).trans ?_
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_mul_left Real.exp (by linarith : π / 2 - δ ≠ 0),
            integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, hut]
          refine mul_le_mul_of_nonneg_left ?_ hK0
          refine (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)).trans ?_
          exact mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ h1)
        rcases le_total 0 t with ht | ht
        · refine hpos ht (abs_of_nonneg ht).symm hF fun τ hτ => ?_
          have := key τ (by rw [abs_of_nonneg hτ.1, abs_of_nonneg ht]; exact hτ.2)
          rwa [abs_of_nonneg hτ.1] at this
        · have e : ∫ τ in (0 : ℝ)..t, F τ = -∫ τ in (0 : ℝ)..(-t), F (-τ) := by
            rw [intervalIntegral.integral_comp_neg F, neg_neg, neg_zero,
              intervalIntegral.integral_symm]
          rw [e, abs_neg]
          refine hpos (neg_nonneg.2 ht) (abs_of_nonpos ht).symm (hF.comp continuous_neg)
            fun τ hτ => ?_
          have := key (-τ) (by rw [abs_neg, abs_of_nonneg hτ.1, abs_of_nonpos ht]; exact hτ.2)
          rwa [abs_neg, abs_of_nonneg hτ.1] at this
      rw [abs_mul, abs_of_pos (inv_pos.2 (Real.cosh_pos _))]
      have hcosh : (Real.cosh (π / 2 * t))⁻¹ ≤ 2 * Real.exp (-(π / 2) * |t|) := by
        rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_div_two_pos, Real.cosh_eq, inv_div,
          div_le_iff₀ (by positivity), mul_assoc, mul_add, ← Real.exp_add,
          show -(π / 2) * |t| + π / 2 * |t| = 0 by ring, Real.exp_zero]
        nlinarith [mul_pos (Real.exp_pos (-(π / 2) * |t|)) (Real.exp_pos (-(π / 2 * |t|)))]
      refine (mul_le_mul hcosh hI (abs_nonneg _) (by positivity)).trans_eq ?_
      calc 2 * Real.exp (-(π / 2) * |t|) * (K * Real.exp ((π / 2 - δ) * |t|))
          = 2 * K * (Real.exp (-(π / 2) * |t|) * Real.exp ((π / 2 - δ) * |t|)) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf

/-- At a crossing the constant mode has no bounded solution but zero. -/
theorem crossingCoefficient_eq_zero {c : ℝ → ℝ} {C : ℝ}
    (hc : ∀ t, HasDerivAt c (-(crossingCoefficient.toFun t * c t)) t) (hC : ∀ t, |c t| ≤ C) :
    c = 0 :=
  eq_zero_of_modeEquation (κ := fun _ => π / 2) continuous_const (Or.inl fun _ => le_rfl)
    Real.pi_div_two_pos hc hC

/-- On the bigon the constant mode is spanned by `1 / cosh (π t / 2)`. -/
theorem bigonCoefficient_eq_mul {c : ℝ → ℝ}
    (hc : ∀ t, HasDerivAt c (-(bigonCoefficient.toFun t * c t)) t) (t : ℝ) :
    c t = c 0 * (Real.cosh (π / 2 * t))⁻¹ := by
  have hd : ∀ x, HasDerivAt (fun y => c y * Real.cosh (π / 2 * y)) 0 x := fun x => by
    have hx : HasDerivAt (fun x : ℝ => π / 2 * x) (π / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (π / 2)
    refine ((hc x).mul hx.cosh).congr_deriv ?_
    show -(bigonFun x * c x) * _ + _ = (0 : ℝ)
    rw [bigonFun, Real.tanh_eq_sinh_div_cosh]
    have := (Real.cosh_pos (π / 2 * x)).ne'
    field_simp
    ring
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  simp only [mul_zero, Real.cosh_zero, mul_one] at h
  rw [← h, mul_assoc, mul_inv_cancel₀ (Real.cosh_pos _).ne', mul_one]

end FloerAnalysis.Orientation
