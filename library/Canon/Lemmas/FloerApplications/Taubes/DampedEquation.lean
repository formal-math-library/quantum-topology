/-
Bounded solutions of the linear equation of first order with bounded right-hand side, and a
uniform bound for sums of such solutions.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The equation `w' = a w + g`

For `a ≠ 0` and a bounded continuous `g` the equation has the bounded solution `response a g`, of
norm at most `∫ exp (-|a| x) ‖g (s ± x)‖ dx`.

## Main results

* `FarFloer.Taubes.hasDerivAt_response`: the equation.
* `FarFloer.Taubes.sum_norm_response_le`: a bound for finite sums under a bound on the sum of
  squares.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarFloer.Taubes

/-- `-∫ exp (-μ x) g (s + x) dx` over the positive numbers. -/
def forwardResponse (μ : ℝ) (g : ℝ → ℂ) (s : ℝ) : ℂ :=
  -∫ x in Ioi (0 : ℝ), Real.exp (-μ * x) • g (s + x)

/-- The bounded solution of `w' = a w + g`. -/
def response (a : ℝ) (g : ℝ → ℂ) (s : ℝ) : ℂ :=
  if 0 < a then forwardResponse a g s else forwardResponse (-a) (fun r => -g (-r)) (-s)

/-- The direction from which the bounded solution draws: forward for positive `a`. -/
def responseSign (a : ℝ) : ℝ :=
  if 0 < a then 1 else -1

variable {a μ M : ℝ} {g : ℝ → ℂ}

theorem integrableOn_exp_smul (hμ : 0 < μ) (hg : Continuous g) (hb : ∀ s, ‖g s‖ ≤ M) (s c : ℝ) :
    IntegrableOn (fun x => Real.exp (-μ * x) • g (c * x + s)) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hμ).mul_const M)
    (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le

theorem integrableOn_forward (hμ : 0 < μ) (hg : Continuous g) (hb : ∀ s, ‖g s‖ ≤ M) (s : ℝ) :
    IntegrableOn (fun x => Real.exp (-μ * x) • g (x + s)) (Ioi 0) := by
  simpa using integrableOn_exp_smul hμ hg hb s 1

theorem integrableOn_tail (hμ : 0 < μ) (hg : Continuous g) (hb : ∀ s, ‖g s‖ ≤ M) (s : ℝ) :
    IntegrableOn (fun x => Real.exp (-μ * x) • g x) (Ioi s) := by
  have h := integrableOn_forward hμ hg hb s
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi s hμ).mul_const M) (by fun_prop)
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le

theorem forwardResponse_eq (hμ : 0 < μ) (hg : Continuous g) (hb : ∀ s, ‖g s‖ ≤ M) (s : ℝ) :
    forwardResponse μ g s = -(Real.exp (μ * s) •
      ((∫ x in Ioi (0 : ℝ), Real.exp (-μ * x) • g x) -
        ∫ x in (0 : ℝ)..s, Real.exp (-μ * x) • g x)) := by
  rw [← intervalIntegral.integral_interval_add_Ioi (integrableOn_tail hμ hg hb 0)
      (integrableOn_tail hμ hg hb s), add_sub_cancel_left, ← integral_smul, forwardResponse,
    ← (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (MeasurableEquiv.addRight s).measurableEmbedding _ (Ioi s)]
  simp only [preimage_add_const_Ioi, sub_self]
  refine congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_)
  simp only [add_comm s x, smul_smul, ← Real.exp_add]
  congr 2
  ring

theorem hasDerivAt_forwardResponse (hμ : 0 < μ) (hg : Continuous g) (hb : ∀ s, ‖g s‖ ≤ M)
    (s : ℝ) : HasDerivAt (forwardResponse μ g) ((μ : ℂ) * forwardResponse μ g s + g s) s := by
  rw [funext (forwardResponse_eq hμ hg hb)]
  have hc : Continuous fun x => Real.exp (-μ * x) • g x := by fun_prop
  have h := ((((hasDerivAt_id s).const_mul μ).exp).smul
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub
        (∫ x in Ioi (0 : ℝ), Real.exp (-μ * x) • g x))).neg
  refine h.congr_deriv ?_
  rw [show Real.exp (μ * id s) • -(Real.exp (-μ * s) • g s) = -g s by
    rw [smul_neg, smul_smul, ← Real.exp_add, id]; ring_nf; simp]
  simp only [id, Complex.real_smul]
  push_cast
  ring

/-- The response solves the equation. -/
theorem hasDerivAt_response (ha : a ≠ 0) (hg : Continuous g) (hb : ∀ s, ‖g s‖ ≤ M) (s : ℝ) :
    HasDerivAt (response a g) ((a : ℂ) * response a g s + g s) s := by
  rcases ha.lt_or_gt with h | h
  · have h' : ¬ (0 : ℝ) < a := not_lt.2 h.le
    simp only [funext fun r => show response a g r = _ from if_neg h']
    refine ((hasDerivAt_forwardResponse (neg_pos.2 h) (g := fun r => -g (-r)) (by fun_prop)
      (fun r => by simpa using hb (-r)) (-s)).scomp s (hasDerivAt_neg s)).congr_deriv ?_
    rw [neg_one_smul]
    simp only [neg_neg]
    push_cast
    ring
  · simp only [funext fun r => show response a g r = _ from if_pos h]
    exact hasDerivAt_forwardResponse h hg hb s

/-- The bound of the response. -/
theorem norm_response_le (ha : a ≠ 0) (g : ℝ → ℂ) (s : ℝ) :
    ‖response a g s‖ ≤
      ∫ x in Ioi (0 : ℝ), Real.exp (-|a| * x) * ‖g (responseSign a * x + s)‖ := by
  rcases ha.lt_or_gt with h | h
  · rw [response, if_neg (not_lt.2 h.le), responseSign, if_neg (not_lt.2 h.le), abs_of_neg h,
      forwardResponse, norm_neg]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    simp [add_comm, -Complex.ofReal_exp]
  · rw [response, if_pos h, responseSign, if_pos h, abs_of_pos h, forwardResponse, norm_neg]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    simp [add_comm, -Complex.ofReal_exp]

/-- The response is bounded by an integrable bound of the right-hand side. -/
theorem norm_response_le_of_le (ha : a ≠ 0) (hg : Continuous g) (hb : ∀ s, ‖g s‖ ≤ M) {s : ℝ}
    {B : ℝ → ℝ} (hB : IntegrableOn B (Ioi 0))
    (h : ∀ x > 0, Real.exp (-|a| * x) * ‖g (responseSign a * x + s)‖ ≤ B x) :
    ‖response a g s‖ ≤ ∫ x in Ioi (0 : ℝ), B x := by
  refine (norm_response_le ha g s).trans (setIntegral_mono_on ?_ hB measurableSet_Ioi fun x hx =>
    h x hx)
  exact (integrableOn_exp_smul (abs_pos.2 ha) hg hb s (responseSign a)).norm.congr
      (Eventually.of_forall fun x => by simp only [norm_smul, Real.norm_eq_abs, Real.abs_exp])

/-- The response of a smooth function is smooth. -/
theorem contDiff_response (ha : a ≠ 0) (hg : ContDiff ℝ ∞ g) (hb : ∀ s, ‖g s‖ ≤ M) :
    ContDiff ℝ ∞ (response a g) := by
  refine contDiff_infty.2 fun k => ?_
  have hd := fun s => hasDerivAt_response ha hg.continuous hb s
  induction k with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hd s).continuousAt)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hd s).differentiableAt, by simp, ?_⟩
    rw [funext fun s => (hd s).deriv]
    exact (contDiff_const.mul ih).add (hg.of_le (by exact_mod_cast le_top))

/-- Finite sums of responses are bounded uniformly, if the exponents are bounded below by `ε`,
their powers `-3/2` summable and the squares of the right-hand sides bounded by `M²`. -/
theorem sum_norm_response_le {ι : Type*} {F : Finset ι} {c : ι → ℝ} {G : ι → ℝ → ℂ} {ε M K : ℝ}
    (hε : 0 < ε) (hc : ∀ i ∈ F, ε ≤ |c i|) (hG : ∀ i ∈ F, Continuous (G i))
    (hM : ∀ r, ∑ i ∈ F, ‖G i r‖ ^ 2 ≤ M ^ 2)
    (hK : ∑ i ∈ F, |c i| ^ (-(3 / 2) : ℝ) ≤ K) (s : ℝ) :
    ∑ i ∈ F, ‖response (c i) (G i) s‖ ≤
      K * Real.Gamma (3 / 2) + M ^ 2 * ((1 / ε) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) := by
  have hpos : ∀ i ∈ F, 0 < |c i| := fun i hi => hε.trans_le (hc i hi)
  have hGle : ∀ i ∈ F, ∀ r, ‖G i r‖ ≤ |M| := fun i hi r => by
    have h := (Finset.single_le_sum (fun j _ => sq_nonneg ‖G j r‖) hi).trans (hM r)
    simpa using sq_le_sq.1 h
  let P : ℝ → ℝ → ℝ := fun r x => x ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(r * x))
  let Q : ℝ → ℝ := fun x => x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(ε * x))
  have hP : ∀ r : ℝ, 0 < r → IntegrableOn (P r) (Ioi 0) := fun r hr => by
    refine Integrable.of_integral_ne_zero ?_
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
    exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.Gamma_pos_of_pos (by norm_num))).ne'
  have hQ : IntegrableOn Q (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hε]
    exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.Gamma_pos_of_pos (by norm_num))).ne'
  let u : ι → ℝ → ℂ := fun i x => G i (responseSign (c i) * x + s)
  have hQu : ∀ i ∈ F, IntegrableOn (fun x => (1 / 2) * ‖u i x‖ ^ 2 * Q x) (Ioi 0) := fun i hi => by
    refine hQ.bdd_mul (c := (1 / 2) * M ^ 2) ?_ (Eventually.of_forall fun x => ?_)
    · have := hG i hi
      fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (Finset.single_le_sum (fun j _ => sq_nonneg ‖G j _‖) hi).trans (hM _)
  have key : ∀ i ∈ F, ‖response (c i) (G i) s‖ ≤
      ∫ x in Ioi (0 : ℝ), (1 / 2) * P |c i| x + (1 / 2) * ‖u i x‖ ^ 2 * Q x := fun i hi => by
    refine norm_response_le_of_le (abs_pos.1 (hpos i hi)) (hG i hi) (hGle i hi)
      (((hP _ (hpos i hi)).const_mul _).add (hQu i hi)) fun x hx => ?_
    have hsq : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    have h1 : P |c i| x = Real.sqrt x * Real.exp (-|c i| * x) := by
      simp only [P, Real.sqrt_eq_rpow, neg_mul]; norm_num
    have h2 : Q x = (Real.sqrt x)⁻¹ * Real.exp (-(ε * x)) := by
      simp only [Q, Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le]; norm_num
    have h3 : Real.exp (-|c i| * x) ≤ Real.exp (-(ε * x)) :=
      Real.exp_le_exp.2 (by nlinarith [hc i hi, hx])
    rw [h1, h2]
    have h4 : 0 ≤ (Real.sqrt x)⁻¹ * Real.exp (-|c i| * x) * (Real.sqrt x - ‖u i x‖) ^ 2 := by
      positivity
    have h5 : (Real.sqrt x)⁻¹ * Real.exp (-|c i| * x) * (Real.sqrt x - ‖u i x‖) ^ 2 =
        Real.sqrt x * Real.exp (-|c i| * x) - 2 * (Real.exp (-|c i| * x) * ‖u i x‖) +
          (Real.sqrt x)⁻¹ * Real.exp (-|c i| * x) * ‖u i x‖ ^ 2 := by
      field_simp; ring
    have h6 : (Real.sqrt x)⁻¹ * Real.exp (-|c i| * x) * ‖u i x‖ ^ 2 ≤
        (Real.sqrt x)⁻¹ * Real.exp (-(ε * x)) * ‖u i x‖ ^ 2 := by
      gcongr
    simp only [u] at h4 h5 h6 ⊢
    linarith
  refine (Finset.sum_le_sum key).trans ?_
  have hterm : ∀ i ∈ F, IntegrableOn
      (fun x => (1 / 2) * P |c i| x + (1 / 2) * ‖u i x‖ ^ 2 * Q x) (Ioi 0) := fun i hi =>
    ((hP _ (hpos i hi)).const_mul _).add (hQu i hi)
  rw [← integral_finsetSum _ hterm]
  have hint : IntegrableOn (fun x => ∑ i ∈ F, P |c i| x) (Ioi 0) :=
    integrable_finsetSum _ fun i hi => hP _ (hpos i hi)
  refine (setIntegral_mono_on (integrable_finsetSum _ hterm) (hint.add (hQ.const_mul (M ^ 2)))
    measurableSet_Ioi fun x hx => ?_).trans ?_
  · have e : ∑ i ∈ F, ((1 / 2) * P |c i| x + (1 / 2) * ‖u i x‖ ^ 2 * Q x) =
        (1 / 2) * (∑ i ∈ F, P |c i| x) + (1 / 2) * (∑ i ∈ F, ‖u i x‖ ^ 2) * Q x := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [e, Pi.add_apply]
    have hP0 : 0 ≤ ∑ i ∈ F, P |c i| x := Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
    have hQ0 : 0 ≤ Q x := mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
    have h2 : ∑ i ∈ F, ‖u i x‖ ^ 2 ≤ 2 * M ^ 2 := by
      refine (Finset.sum_le_sum fun i _ => ?_).trans
        ((Finset.sum_add_distrib (s := F) (f := fun i => ‖G i (x + s)‖ ^ 2)
          (g := fun i => ‖G i (-x + s)‖ ^ 2)).trans_le ?_)
      · simp only [u, responseSign]
        split_ifs <;> simp
      · linarith [hM (x + s), hM (-x + s)]
    have h3 := mul_le_mul_of_nonneg_right h2 hQ0
    linarith
  · rw [integral_add' hint (hQ.const_mul _), integral_const_mul,
      integral_finsetSum _ fun i hi => hP _ (hpos i hi),
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hε]
    refine add_le_add (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_right hK (Real.Gamma_pos_of_pos (by norm_num)).le)) le_rfl
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (hpos i hi), one_div,
      Real.inv_rpow (hpos i hi).le, Real.rpow_neg (hpos i hi).le]

end FarFloer.Taubes

end
