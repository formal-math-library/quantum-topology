/-
Gaussian moments and scaling limits for heat parametrices.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian moments and scaling limits

The moments up to degree two of the Gaussian `exp (-|w|²/4)` and of its square, integrability of
polynomials times the Gaussian, and the limit of the integral of a scaled Gaussian term against a
bounded function that is continuous at the origin.
-/

open Finset MeasureTheory Filter AddMonoidAlgebra
open scoped Topology

noncomputable section

namespace HeatParametrix

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d : ℕ}

/-- The Gaussian as a product over the coordinates. -/
theorem gauss_eq_prod (w : Fin d → ℝ) : gauss w = ∏ i, Real.exp (-(1 / 4) * w i ^ 2) := by
  rw [gauss, ← Real.exp_sum, ← mul_sum]
  ring_nf

/-- The squared Gaussian as a product over the coordinates. -/
theorem gauss_sq_eq_prod (w : Fin d → ℝ) :
    gauss w ^ 2 = ∏ i, Real.exp (-(1 / 2) * w i ^ 2) := by
  rw [gauss, ← Real.exp_nat_mul, ← Real.exp_sum, ← mul_sum]
  ring_nf

/-- The Gaussian is integrable. -/
theorem integrable_gauss : Integrable (gauss (d := d)) := by
  simp only [funext gauss_eq_prod]
  exact Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (by norm_num)

/-- The integral of the Gaussian. -/
theorem integral_gauss : ∫ w : Fin d → ℝ, gauss w = Real.sqrt (4 * Real.pi) ^ d := by
  simp only [gauss_eq_prod]
  rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-(1 / 4) * x ^ 2)),
    integral_gaussian, Fintype.card_fin]
  congr 2
  ring

/-- The integral of the squared Gaussian. -/
theorem integral_gauss_sq : ∫ w : Fin d → ℝ, gauss w ^ 2 = Real.sqrt (2 * Real.pi) ^ d := by
  simp only [gauss_sq_eq_prod]
  rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)),
    integral_gaussian, Fintype.card_fin]
  congr 2
  ring

/-- The first moment of the standard Gaussian on the line vanishes. -/
theorem integral_id_mul_exp_neg_half :
    ∫ x : ℝ, x * Real.exp (-(1 / 2) * x ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x * Real.exp (-(1 / 2) * x ^ 2)) volume
  simp only [neg_sq, neg_mul, integral_neg] at h ⊢
  linarith

/-- The second moment of the standard Gaussian on the line. -/
theorem integral_sq_mul_exp_neg_half :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(1 / 2) * x ^ 2) = Real.sqrt (2 * Real.pi) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => -Real.exp (-(1 / 2) * x ^ 2))
      (x * Real.exp (-(1 / 2) * x ^ 2)) x := by
    intro x
    exact (((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).exp).fun_neg.congr_deriv
      (by push_cast; ring)
  have h2 : Integrable fun x : ℝ => x ^ 2 * Real.exp (-(1 / 2) * x ^ 2) := by
    refine (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 2)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.rpow_two]
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := id) (u' := fun _ => 1)
    (v := fun x : ℝ => -Real.exp (-(1 / 2) * x ^ 2))
    (v' := fun x => x * Real.exp (-(1 / 2) * x ^ 2))
    (fun x _ => hasDerivAt_id x) (fun x _ => hd x)
    (h2.congr (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply, id_eq]; ring))
    (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).neg).congr
      (Filter.Eventually.of_forall fun x => by simp))
    ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).neg.congr
      (Filter.Eventually.of_forall fun x => by simp))
  rw [show (fun x : ℝ => x ^ 2 * Real.exp (-(1 / 2) * x ^ 2))
    = fun x => id x * (x * Real.exp (-(1 / 2) * x ^ 2)) from funext fun x => by
      simp only [id_eq]; ring, h]
  simp only [one_mul, integral_neg, neg_neg, integral_gaussian]
  congr 1
  ring

/-- The second moments of the squared Gaussian. -/
theorem integral_mul_mul_gauss_sq (i j : Fin d) :
    ∫ w : Fin d → ℝ, w i * w j * gauss w ^ 2
      = if i = j then Real.sqrt (2 * Real.pi) ^ d else 0 := by
  have e : ∀ w : Fin d → ℝ, w i * w j * gauss w ^ 2 = ∏ k,
      (w k ^ ((if k = i then 1 else 0) + if k = j then 1 else 0)
        * Real.exp (-(1 / 2) * w k ^ 2)) := by
    intro w
    rw [prod_mul_distrib, ← gauss_sq_eq_prod]
    congr 1
    simp only [pow_add, prod_mul_distrib, pow_ite, pow_one, pow_zero, prod_ite_eq', mem_univ,
      if_true]
  simp only [e]
  rw [integral_fintype_prod_volume_eq_prod (fun k (x : ℝ) =>
    x ^ ((if k = i then 1 else 0) + if k = j then 1 else 0) * Real.exp (-(1 / 2) * x ^ 2))]
  split
  · subst j
    calc ∏ k, ∫ x : ℝ, x ^ ((if k = i then 1 else 0) + if k = i then 1 else 0)
          * Real.exp (-(1 / 2) * x ^ 2) = ∏ _k : Fin d, Real.sqrt (2 * Real.pi) := by
          refine prod_congr rfl fun k _ => ?_
          split
          · exact integral_sq_mul_exp_neg_half
          · simp only [add_zero, pow_zero, one_mul, integral_gaussian]
            congr 1
            ring
      _ = _ := by simp
  · rename_i hij
    refine prod_eq_zero (mem_univ i) ?_
    simp only [if_true, hij, if_false, add_zero, pow_one]
    exact integral_id_mul_exp_neg_half

/-- A power of `1 + ‖w‖` times the Gaussian is integrable. -/
theorem integrable_pow_mul_gauss (n : ℕ) :
    Integrable fun w : Fin d → ℝ => (1 + ‖w‖) ^ n * gauss w := by
  have hg : Continuous (gauss (d := d)) := (contDiff_gauss 0).continuous
  set r : ℝ := Real.sqrt 2
  have hr : 0 < r := by positivity
  obtain ⟨K, hK, hb⟩ := exists_pow_mul_gauss_le (d := d) n
  refine Integrable.mono' ((integrable_gauss.comp_smul (inv_ne_zero hr.ne')).const_mul
    (r ^ n * K)) (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
  set v := r⁻¹ • w
  have hgv : gauss w = gauss v * gauss v := by
    rw [gauss, gauss, ← Real.exp_add]
    congr 1
    have : ∀ i, v i ^ 2 = w i ^ 2 / 2 := fun i => by
      simp only [v, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, r,
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      ring
    simp only [this, ← Finset.sum_div]
    ring
  have hn : 1 + ‖w‖ ≤ r * (1 + ‖v‖) := by
    have : ‖w‖ = r * ‖v‖ := by
      simp only [v, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr]
      field_simp
    nlinarith [Real.one_lt_sqrt_two, norm_nonneg v]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (gauss_pos w).le)]
  calc (1 + ‖w‖) ^ n * gauss w ≤ (r * (1 + ‖v‖)) ^ n * (gauss v * gauss v) := by
        rw [hgv]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn n)
          (mul_self_nonneg _)
    _ = r ^ n * ((1 + ‖v‖) ^ n * gauss v) * gauss v := by rw [mul_pow]; ring
    _ ≤ r ^ n * K * gauss v := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hb v).trans ?_)
          (by positivity)) (gauss_pos v).le
        exact mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖v‖]))

/-- A polynomial times the Gaussian is integrable. -/
theorem integrable_gaussEval (p : Poly A d) : Integrable (gaussEval p) := by
  obtain ⟨K, n, hK, hp⟩ := exists_norm_evalAt_le p
  refine Integrable.mono' ((integrable_pow_mul_gauss n).const_mul K)
    (contDiff_gaussEval p 0).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [gaussEval, norm_smul, Real.norm_eq_abs, abs_of_pos (gauss_pos w)]
  calc gauss w * ‖evalAt w p‖ ≤ gauss w * (K * (1 + ‖w‖) ^ n) :=
        mul_le_mul_of_nonneg_left (hp w) (gauss_pos w).le
    _ = _ := by ring

/-- A polynomial times the Gaussian is bounded. -/
theorem exists_norm_gaussEval_le (p : Poly A d) : ∃ K, 0 ≤ K ∧ ∀ w, ‖gaussEval p w‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_norm_pow_mul_term_le 0 p 0
  exact ⟨K, hK, fun w => by simpa [term] using h 1 one_pos w⟩

/-- The scaling limit: an integrable function paired with a bounded function of the scaled
variable that is continuous at the origin. -/
theorem tendsto_integral_bilinear_smul {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : E →L[ℝ] F →L[ℝ] V) {f : (Fin d → ℝ) → E} (hf : Integrable f)
    {g : (Fin d → ℝ) → F} (hg : StronglyMeasurable g) {M : ℝ} (hM : ∀ z, ‖g z‖ ≤ M)
    (hg0 : ContinuousAt g 0) :
    Tendsto (fun s : ℝ => ∫ w, L (f w) (g (s • w))) (𝓝[>] 0) (𝓝 (∫ w, L (f w) (g 0))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖L‖ * ‖f w‖ * M)
    (Filter.Eventually.of_forall fun s => ?_) (Filter.Eventually.of_forall fun s =>
      Filter.Eventually.of_forall fun w => ?_) ((hf.norm.const_mul _).mul_const _)
    (Filter.Eventually.of_forall fun w => ?_)
  · exact L.aestronglyMeasurable_comp₂ hf.aestronglyMeasurable
      (hg.comp_measurable (measurable_const_smul s)).aestronglyMeasurable
  · exact ((L (f w)).le_opNorm _).trans (mul_le_mul (L.le_opNorm _) (hM _) (norm_nonneg _)
      (by positivity))
  · refine ((L (f w)).continuous.tendsto (g 0)).comp (hg0.tendsto.comp ?_)
    have : Tendsto (fun s : ℝ => s • w) (𝓝 0) (𝓝 ((0 : ℝ) • w)) :=
      tendsto_id.smul tendsto_const_nhds
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds

end HeatParametrix
