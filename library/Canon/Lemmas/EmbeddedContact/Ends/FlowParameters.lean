/-
Linear flows in the plane and their turns depend continuously on parameters.
-/
import Canon.Lemmas.Analysis.LinearEquationParameter
import Canon.Lemmas.EmbeddedContact.Ends.PlaneFlow
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Linear flows with parameters

A continuous family of linear equations on the line is one equation with values in the continuous
functions of the parameter, over every compact set of parameters.  So the flows of a continuous
family of loops of symmetric endomorphisms depend continuously on the parameter.  The turns of a
vector are an integral along the flow, and they depend continuously on the parameter and the vector.

## Main results

* `EmbeddedContact.Ends.exists_linearFlow`, `EmbeddedContact.Ends.continuous_linearFlow`: the flows.
* `EmbeddedContact.Ends.turns_eq_integral`, `EmbeddedContact.Ends.continuous_turns`: the turns.
-/

open Complex Manifold3 MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

variable {S : ℝ → ℂ →L[ℝ] ℂ} {Φ : ℝ → ℂ →L[ℝ] ℂ}

/-- The linear flow of a continuous family of endomorphisms exists. -/
theorem exists_linearFlow (hS : Continuous S) : ∃ Φ : ℝ → ℂ →L[ℝ] ℂ,
    Φ 0 = ContinuousLinearMap.id ℝ ℂ ∧ ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t :=
  LinearEquationLine.exists_solution (hS.const_smul I)

/-- The linear flow of a loop of symmetric endomorphisms is unique. -/
theorem linearFlow_unique (hS : IsSymmetricLoop S) {Ψ : ℝ → ℂ →L[ℝ] ℂ} (h : Φ 0 = Ψ 0)
    (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t)
    (hΨ : ∀ t, HasDerivAt Ψ (I • (S t).comp (Ψ t)) t) : Φ = Ψ := by
  funext t
  ext1 z
  refine sub_eq_zero.1 (congrFun (eq_zero_of_apply_eq_zero (x := fun t => Φ t z - Ψ t z) (μ := 0) hS
    (fun s => ((hasDerivAt_flow_apply hΦ z s).fun_sub
      (hasDerivAt_flow_apply hΨ z s)).congr_deriv ?_) (t := 0) (by simp [h])) t)
  simp [mul_sub]

/-- The turns of a vector are an integral along the flow. -/
theorem turns_eq_integral (hS : IsSymmetricLoop S) (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t) {v : ℂ} (hv : v ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    turns Φ T v = (∫ t in 0..T, I * S t (Φ t v) / Φ t v).im / (2 * Real.pi) := by
  have hne (t : ℝ) : Φ t v ≠ 0 := fun h =>
    hv (injective_flow hS h0 hΦ t (h.trans (map_zero _).symm))
  have hd (t : ℝ) : HasDerivAt (fun t => Φ t v) (I * S t (Φ t v)) t := by
    simpa using hasDerivAt_flow_apply hΦ v t
  have hc : Continuous fun t => I * S t (Φ t v) / Φ t v :=
    (continuous_const.mul (hS.contDiff.continuous.clm_apply (continuous_iff_continuousAt.2 fun t =>
      (hd t).continuousAt))).div (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt) hne
  let h (t : ℝ) : ℂ := ∫ s in 0..t, I * S s (Φ s v) / Φ s v
  have hh (t : ℝ) : HasDerivAt h (I * S t (Φ t v) / Φ t v) t := hc.integral_hasStrictDerivAt 0 t
    |>.hasDerivAt
  have key (t : ℝ) : Φ t v = v * exp (h t) := by
    have h1 (t : ℝ) : HasDerivAt (fun t => Φ t v * exp (-h t)) 0 t := by
      refine ((hd t).mul (hh t).neg.cexp).congr_deriv ?_
      field_simp [hne t]
      ring
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) t 0
    have h3 : h 0 = 0 := intervalIntegral.integral_same
    simp only [h0, h3, neg_zero, exp_zero, mul_one, ContinuousLinearMap.id_apply] at h2
    nth_rw 2 [← h2]
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [turns_eq hT (φ := fun t => arg v + (h t).im) ?_ fun t _ => ⟨‖v‖ * Real.exp (h t).re, ?_, ?_⟩]
  · simp [h]
  · exact (continuous_const.add (continuous_im.comp (continuous_iff_continuousAt.2 fun t =>
      (hh t).continuousAt))).continuousOn
  · exact mul_pos (norm_pos_iff.2 hv) (Real.exp_pos _)
  · rw [key]
    nth_rw 1 [← norm_mul_exp_arg_mul_I v, ← re_add_im (h t)]
    rw [ofReal_add, add_mul, exp_add, exp_add, ofReal_mul, ofReal_exp]
    exact mul_mul_mul_comm _ _ _ _

section Parameter

variable {P : Type*} [TopologicalSpace P] {S : P → ℝ → ℂ →L[ℝ] ℂ} {Φ : P → ℝ → ℂ →L[ℝ] ℂ}
  (hS : ∀ p, IsSymmetricLoop (S p)) (hc : Continuous fun q : P × ℝ => S q.1 q.2)
  (h0 : ∀ p, Φ p 0 = ContinuousLinearMap.id ℝ ℂ)
  (hΦ : ∀ p t, HasDerivAt (Φ p) (I • (S p t).comp (Φ p t)) t)
include hS hc h0 hΦ

/-- **Linear flows depend continuously on parameters.** -/
theorem continuous_linearFlow [WeaklyLocallyCompactSpace P] :
    Continuous fun q : P × ℝ => Φ q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨p₀, t₀⟩ => ?_
  obtain ⟨K, hK, hp⟩ := exists_compact_mem_nhds p₀
  have := isCompact_iff_compactSpace.1 hK
  obtain ⟨G, hGc, hG⟩ := LinearEquationLine.exists_continuous_solution
    (A := fun (p : K) t => I • S p t) (by fun_prop)
  refine ContinuousOn.continuousAt (s := K ×ˢ univ) (continuousOn_iff_continuous_domRestrict.2 ?_)
    (prod_mem_nhds hp Filter.univ_mem)
  have h1 : (K ×ˢ univ).domRestrict (fun q : P × ℝ => Φ q.1 q.2) =
      fun q => G ⟨q.1.1, q.2.1⟩ q.1.2 := funext fun q => congrFun (linearFlow_unique (hS q.1.1)
    ((h0 _).trans (hG ⟨q.1.1, q.2.1⟩).1.symm) (hΦ _) (hG ⟨q.1.1, q.2.1⟩).2) q.1.2
  rw [h1]
  exact hGc.comp (f := fun q : ↑(K ×ˢ univ : Set (P × ℝ)) => (⟨q.1.1, q.2.1⟩, q.1.2)) (by fun_prop)

/-- **The turns of a vector depend continuously** on parameters and on the vector. -/
theorem continuous_turns [WeaklyLocallyCompactSpace P] :
    Continuous fun q : P × Metric.sphere (0 : ℂ) 1 => turns (Φ q.1) 1 q.2 := by
  have h1 (q : P × Metric.sphere (0 : ℂ) 1) := turns_eq_integral (hS q.1) (h0 q.1) (hΦ q.1)
    (ne_zero_of_mem_unit_sphere q.2) zero_le_one
  simp only [h1]
  refine (continuous_im.comp
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1)).div_const _
  have h2 := continuous_linearFlow hS hc h0 hΦ
  have h3 : Continuous fun q : (P × Metric.sphere (0 : ℂ) 1) × ℝ => Φ q.1.1 q.2 q.1.2 :=
    (h2.comp (f := fun q : (P × Metric.sphere (0 : ℂ) 1) × ℝ => (q.1.1, q.2))
      (by fun_prop)).clm_apply (by fun_prop)
  refine (continuous_const.mul ((hc.comp
    (f := fun q : (P × Metric.sphere (0 : ℂ) 1) × ℝ => (q.1.1, q.2)) (by fun_prop)).clm_apply
      h3)).div h3 fun q h => ne_zero_of_mem_unit_sphere q.1.2 ?_
  exact injective_flow (hS q.1.1) (h0 q.1.1) (hΦ q.1.1) q.2 (h.trans (map_zero _).symm)

end Parameter

end EmbeddedContact.Ends
