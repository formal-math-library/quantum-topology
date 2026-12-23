/-
Decaying solutions of the equation of one mode with a coefficient of constant sign.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModeODE
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# One mode with a coefficient of constant sign

For `κ` with `m ≤ |κ|` of constant sign the equation `c' + κ c = g` has one bounded solution; it
decays like `g`, with the constant divided by `m - δ`.

## Main results

* `FloerAnalysis.Orientation.exists_modeSolution`: the solution with its bound.
* `FloerAnalysis.Orientation.eq_zero_of_modeEquation`: a bounded homogeneous solution is zero.
-/

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {κ g : ℝ → ℝ} {m δ K : ℝ}

/-- The quotient of two values of the exponential solution. -/
theorem modeExp_mul_neg_le (hκ : Continuous κ) (hm : ∀ t, m ≤ κ t) {τ t : ℝ} (h : τ ≤ t) :
    modeExp κ t * modeExp (fun x => -κ x) τ ≤ Real.exp (-m * (t - τ)) := by
  simp only [modeExp, intervalIntegral.integral_neg, neg_neg, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hκ.intervalIntegrable 0 τ)
    (hκ.intervalIntegrable (μ := volume) τ t)
  have h2 := intervalIntegral.integral_mono_on h intervalIntegrable_const
    (hκ.intervalIntegrable (μ := volume) τ t) fun x _ => hm x
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

/-- The solution decaying at both ends for a positive coefficient. -/
theorem exists_modeSolution_of_pos (hκ : Continuous κ) (hm : ∀ t, m ≤ κ t) (hδ : 0 ≤ δ)
    (hδm : δ < m) (hg : Continuous g) (hK : ∀ t, |g t| ≤ K * Real.exp (-δ * |t|)) :
    ∃ c : ℝ → ℝ, (∀ t, HasDerivAt c (g t - κ t * c t) t) ∧
      ∀ t, |c t| ≤ K / (m - δ) * Real.exp (-δ * |t|) := by
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 0)
    simpa using this
  set F : ℝ → ℝ := fun t => g t * modeExp (fun x => -κ x) t
  have hF : Continuous F := hg.mul (continuous_modeExp (κ := fun x => -κ x) hκ.neg)
  have hb : ∀ t, ∀ τ ≤ t, |modeExp κ t * F τ| ≤
      K * Real.exp (-δ * |t|) * Real.exp (-(m - δ) * t) * Real.exp ((m - δ) * τ) := fun t τ hτ => by
    have hpos : 0 ≤ modeExp κ t * modeExp (fun x => -κ x) τ :=
      mul_nonneg (modeExp_pos _ _).le (modeExp_pos _ _).le
    have e : |modeExp κ t * F τ| = |g τ| * (modeExp κ t * modeExp (fun x => -κ x) τ) := by
      rw [show modeExp κ t * F τ = g τ * (modeExp κ t * modeExp (fun x => -κ x) τ) by
        simp only [F]; ring, abs_mul, abs_of_nonneg hpos]
    rw [e]
    refine (mul_le_mul (hK τ) (modeExp_mul_neg_le hκ hm hτ) hpos
      (mul_nonneg hK0 (Real.exp_pos _).le)).trans ?_
    simp only [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0
    have h1 : |t| - |τ| ≤ t - τ := (abs_sub_abs_le_abs_sub t τ).trans
      (le_of_eq (abs_of_nonneg (by linarith)))
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ]
  have hint : ∀ t, IntegrableOn F (Iic t) := fun t => by
    have h2 : IntegrableOn (fun τ => modeExp κ t * F τ) (Iic t) :=
      Integrable.mono' ((integrableOn_exp_mul_Iic (sub_pos.2 hδm) t).const_mul
        (K * Real.exp (-δ * |t|) * Real.exp (-(m - δ) * t)))
        ((continuous_const.mul hF).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Iic).mono fun τ hτ => hb t τ hτ)
    have h3 := h2.const_mul (modeExp κ t)⁻¹
    refine h3.congr (Eventually.of_forall fun τ => ?_)
    show (modeExp κ t)⁻¹ * (modeExp κ t * F τ) = F τ
    rw [← mul_assoc, inv_mul_cancel₀ (modeExp_pos κ t).ne', one_mul]
  refine ⟨fun t => modeExp κ t * ((∫ τ in Iic (0 : ℝ), F τ) + ∫ τ in (0 : ℝ)..t, F τ),
    fun t => ?_, fun t => ?_⟩
  · have h' := (hasDerivAt_modeExp hκ t).mul
      ((hF.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (∫ τ in Iic (0 : ℝ), F τ))
    refine h'.congr_deriv ?_
    have h1 : modeExp κ t * modeExp (fun x => -κ x) t = 1 := by
      rw [modeExp_neg, mul_inv_cancel₀ (modeExp_pos κ t).ne']
    simp only [F]
    linear_combination g t * h1
  · have hsum : (∫ τ in Iic (0 : ℝ), F τ) + (∫ τ in (0 : ℝ)..t, F τ) = ∫ τ in Iic t, F τ := by
      rw [← intervalIntegral.integral_Iic_sub_Iic (hint 0) (hint t)]
      ring
    simp only
    rw [hsum, ← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic (sub_pos.2 hδm) t).const_mul
      (K * Real.exp (-δ * |t|) * Real.exp (-(m - δ) * t)))
      ((ae_restrict_mem measurableSet_Iic).mono fun τ hτ =>
        (Real.norm_eq_abs _).trans_le (hb t τ hτ))).trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Iic (sub_pos.2 hδm) t, ← mul_div_assoc,
      mul_assoc (K * _), ← Real.exp_add]
    ring_nf
    simp [Real.exp_zero, mul_comm]

/-- The solution decaying at both ends for a coefficient of constant sign. -/
theorem exists_modeSolution (hκ : Continuous κ) (hm : (∀ t, m ≤ κ t) ∨ ∀ t, κ t ≤ -m)
    (hδ : 0 ≤ δ) (hδm : δ < m) (hg : Continuous g)
    (hK : ∀ t, |g t| ≤ K * Real.exp (-δ * |t|)) :
    ∃ c : ℝ → ℝ, (∀ t, HasDerivAt c (g t - κ t * c t) t) ∧
      ∀ t, |c t| ≤ K / (m - δ) * Real.exp (-δ * |t|) := by
  rcases hm with hm | hm
  · exact exists_modeSolution_of_pos hκ hm hδ hδm hg hK
  · obtain ⟨c, hc, hcb⟩ := exists_modeSolution_of_pos (κ := fun t => -κ (-t))
      (g := fun t => -g (-t)) (hκ.comp continuous_neg).neg (fun t => by linarith [hm (-t)]) hδ hδm
      (hg.comp continuous_neg).neg fun t => by simpa [abs_neg] using hK (-t)
    refine ⟨fun t => c (-t), fun t => ?_, fun t => by simpa [abs_neg] using hcb (-t)⟩
    have h := (hc (-t)).comp t (hasDerivAt_neg t)
    refine h.congr_deriv ?_
    simp only [neg_neg]
    ring

/-- A bounded solution of the homogeneous equation is zero. -/
theorem eq_zero_of_modeEquation (hκ : Continuous κ) (hm : (∀ t, m ≤ κ t) ∨ ∀ t, κ t ≤ -m)
    (hm0 : 0 < m) {c : ℝ → ℝ} {C : ℝ} (hc : ∀ t, HasDerivAt c (-(κ t * c t)) t)
    (hC : ∀ t, |c t| ≤ C) : c = 0 := by
  have pos : ∀ {κ c : ℝ → ℝ}, Continuous κ → (∀ t, m ≤ κ t) →
      (∀ t, HasDerivAt c (-(κ t * c t)) t) → (∀ t, |c t| ≤ C) → c = 0 := by
    intro κ c hκ hm hc hC
    have hd : ∀ x, HasDerivAt (fun y => c y * modeExp (fun z => -κ z) y) 0 x := fun x =>
      ((hc x).mul (hasDerivAt_modeExp (κ := fun z => -κ z) hκ.neg x)).congr_deriv (by ring)
    have hcon := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) fun x => (hd x).deriv
    funext t
    refine abs_nonpos_iff.1 (ge_of_tendsto (f := fun τ => C * Real.exp (-m * (t - τ)))
      (x := atBot) ?_ ((eventually_le_atBot t).mono fun τ hτ => ?_))
    · have h1 : Tendsto (fun τ => -m * (t - τ)) atBot atBot :=
        ((tendsto_id.const_mul_atBot hm0).atBot_add (tendsto_const_nhds (x := -m * t))).congr
          fun τ => by simp only [id]; ring
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
    · have h1 : c t = c τ * (modeExp κ t * modeExp (fun z => -κ z) τ) := by
        have := hcon t τ
        rw [modeExp_neg κ t] at this
        have ht := (modeExp_pos κ t).ne'
        field_simp at this
        linear_combination this
      rw [h1, abs_mul]
      refine mul_le_mul (hC τ) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hC 0))
      rw [abs_of_nonneg (mul_nonneg (modeExp_pos _ _).le (modeExp_pos _ _).le)]
      exact modeExp_mul_neg_le hκ hm hτ
  rcases hm with hm | hm
  · exact pos hκ hm hc hC
  · have := pos (κ := fun t => -κ (-t)) (c := fun t => c (-t)) (hκ.comp continuous_neg).neg
      (fun t => by linarith [hm (-t)])
      (fun t => ((hc (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)) fun t => hC (-t)
    funext t
    simpa using congrFun this (-t)

end FloerAnalysis.Orientation
