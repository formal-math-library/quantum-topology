/-
The spectrum of the generator of a periodic unitary group.
-/
import Canon.Lemmas.Analysis.UnitaryGroup.GeneratorGraph
import Canon.Published3.Analysis.CompactResolvent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic unitary groups

The generator of a unitary group of period `2 π` has a bounded resolvent at every number that is no
integer: up to a factor the average of the group over one period against an exponential.

* `ComparisonTheorems.BulkGap.exists_isResolvent_of_periodic`: the resolvent.
* `ComparisonTheorems.BulkGap.apply_eigenvector`: eigenvectors turn with a phase.
-/

open Complex MeasureTheory

namespace ComparisonTheorems.BulkGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

/-- The generator of a unitary group of period `2 π` has a resolvent at every number that is no
integer. -/
theorem exists_isResolvent_of_periodic (hU : UnitaryGroup U) (hper : U (2 * Real.pi) = 1) {c : ℂ}
    (hc : ∀ n : ℤ, c ≠ n) :
    ∃ R : H →L[ℂ] H, Published3.IsResolvent (UnitaryGroup.generator U) c R := by
  set T : ℝ := 2 * Real.pi with hT
  let e : ℝ → ℂ := fun t => cexp (-(I * c * t))
  have he : Continuous e := by fun_prop
  have hw : ∀ v, Continuous fun t => e t • U t v := fun v => he.smul (hU.continuous v)
  have hne : e T - 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h)
    refine hc (-n) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
    rw [hT] at hn
    push_cast at hn ⊢
    linear_combination -hn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    he.continuousOn
  have hT0 : 0 ≤ T := by positivity
  let J₀ : H →ₗ[ℂ] H :=
    { toFun := fun v => ∫ t in (0 : ℝ)..T, e t • U t v
      map_add' := fun v w => by
        simp only [map_add, smul_add]
        exact intervalIntegral.integral_add ((hw v).intervalIntegrable _ _)
          ((hw w).intervalIntegrable _ _)
      map_smul' := fun z v => by
        simp only [map_smul, RingHom.id_apply, smul_comm _ z]
        exact intervalIntegral.integral_smul _ _ }
  let J : H →L[ℂ] H := J₀.mkContinuous (C * |T - 0|) fun v => by
    rw [mul_right_comm]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le hT0] at ht
    rw [norm_smul, hU.norm_map]
    exact mul_le_mul_of_nonneg_right (hC t ⟨ht.1.le, ht.2⟩) (norm_nonneg v)
  have hJ : ∀ v, J v = ∫ t in (0 : ℝ)..T, e t • U t v := fun v => rfl
  -- the average lies in the domain
  have hd : ∀ v, HasDerivAt (fun s => U s (J v)) (I • (c • J v + (-I * (e T - 1)) • v)) 0 :=
    fun v => by
    have hshift : ∀ s : ℝ, U s (J v) = cexp (I * c * s) •
        ((∫ r in (0 : ℝ)..T + s, e r • U r v) - ∫ r in (0 : ℝ)..0 + s, e r • U r v) := fun s => by
      rw [intervalIntegral.integral_interval_sub_left ((hw v).intervalIntegrable _ _)
        ((hw v).intervalIntegrable _ _), ← intervalIntegral.integral_comp_add_right,
        ← intervalIntegral.integral_smul, hJ,
        ← (U s).intervalIntegral_comp_comm ((hw v).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [map_smul, hU.apply_apply, smul_smul, ← Complex.exp_add, e, add_comm s t]
      congr 2
      push_cast
      ring
    have hG : ∀ a, HasDerivAt (fun s => ∫ r in (0 : ℝ)..a + s, e r • U r v) (e a • U a v) 0 :=
      fun a => by
      have h := ((hw v).integral_hasStrictDerivAt 0 (a + 0)).hasDerivAt.comp_const_add a 0
      rwa [add_zero] at h
    have hexp : HasDerivAt (fun s : ℝ => cexp (I * c * s)) (I * c) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (I * c)).cexp
    have h := hexp.smul ((hG T).sub (hG 0))
    refine (h.congr_of_eventuallyEq (.of_forall hshift)).congr_deriv ?_
    have he0 : e 0 = 1 := by simp [e]
    simp only [Pi.sub_apply, add_zero, ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
      intervalIntegral.integral_same, sub_zero, hper, he0, hU.map_zero, one_apply_eq_self, ← hJ]
    rw [smul_add, smul_smul, smul_smul, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, sub_smul,
      one_smul, add_comm]
  -- and the generator can be moved under the integral
  have hx : ∀ x : (UnitaryGroup.generator U).domain,
      J (UnitaryGroup.generator U x - c • (x : H)) = (-I * (e T - 1)) • (x : H) := fun x => by
    have hd : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun t : ℝ => e t • U t (x : H))
        (I • e t • U t (UnitaryGroup.generator U x - c • (x : H))) t := fun t _ => by
      have h1 : HasDerivAt e (-(I * c) * e t) t := by
        refine ((((hasDerivAt_id t).ofReal_comp).const_mul (I * c)).neg.cexp).congr_deriv ?_
        simp only [ofReal_one, mul_one, mul_comm (-(I * c))]
        rfl
      refine (h1.smul (hU.hasDerivAt_apply (UnitaryGroup.hasDerivAt_generator x) t)).congr_deriv ?_
      simp only [map_sub, map_smul]
      module
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((hw _).const_smul I).intervalIntegrable _ _)
    rw [intervalIntegral.integral_smul, ← hJ, hper, hU.zero_apply] at h
    have he0 : e 0 = 1 := by simp [e]
    rw [he0, one_smul, one_apply_eq_self] at h
    rw [mul_smul, sub_smul, one_smul, ← h, neg_smul, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  have hκ : (-I * (e T - 1)) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hne
  refine ⟨(-I * (e T - 1))⁻¹ • J, fun y => ?_, fun x => ?_⟩
  · obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff _).1
      ((UnitaryGroup.mem_graph_generator _ _).2 (hd ((-I * (e T - 1))⁻¹ • y)))
    simp only at hz1 hz2
    have hy : ((-I * (e T - 1))⁻¹ • J) y = z := by
      rw [hz1, smul_apply, map_smul]
    refine ⟨hy ▸ z.2, ?_⟩
    have : (⟨((-I * (e T - 1))⁻¹ • J) y, hy ▸ z.2⟩ : (UnitaryGroup.generator U).domain) = z :=
      Subtype.ext hy
    rw [this, hz2, smul_apply, map_smul, smul_inv_smul₀ hκ, add_sub_cancel_left]
  · rw [smul_apply, hx, smul_smul, inv_mul_cancel₀ hκ, one_smul]

omit [CompleteSpace H] in
/-- An eigenvector of the generator turns with a phase. -/
theorem apply_eigenvector (hU : UnitaryGroup U) {x : H} {z : ℂ}
    (h : HasDerivAt (fun t => U t x) (I • z • x) 0) (t : ℝ) : U t x = cexp (I * z * t) • x := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => cexp (-(I * z * s)) • U s x) 0 s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => cexp (-(I * z * s))) (-(I * z) * cexp (-(I * z * s))) s := by
      refine ((((hasDerivAt_id s).ofReal_comp).const_mul (I * z)).neg.cexp).congr_deriv ?_
      simp only [ofReal_one, mul_one, mul_comm (-(I * z))]
      rfl
    refine (h1.smul (hU.hasDerivAt_apply h s)).congr_deriv ?_
    simp only [map_smul]
    module
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t
    0
  simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul, hU.zero_apply] at hc
  conv_rhs => rw [← hc, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

end ComparisonTheorems.BulkGap
