import Canon.Lemmas.Analysis.UnitaryGroup.GeneratorGraph
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Invariant dense domains are cores

If an operator lies inside the generator of a unitary group and its domain contains a dense set
which the group preserves, its closure is the generator.

## Main results

* `UnitaryGroup.hasDerivAt_of_inner`: a weak derivative along the group is a derivative.
* `UnitaryGroup.closure_eq_generator_of_invariant`
-/

open scoped LinearPMap Topology InnerProductSpace
open Filter Complex

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

namespace UnitaryGroup

omit [CompleteSpace H] in
/-- For `a = A x` one has `‖x‖ ≤ ‖a - i x‖`. -/
theorem norm_le_norm_sub_I_smul (hU : UnitaryGroup U) {x a : H}
    (ha : HasDerivAt (fun t => U t x) (I • a) 0) : ‖x‖ ≤ ‖a - I • x‖ := by
  have hsym := hU.inner_deriv_symm ha ha
  have hre : (⟪a, I • x⟫_ℂ).re = 0 := by
    have him : (⟪a, x⟫_ℂ).im = 0 := by
      have h := congrArg Complex.im (inner_conj_symm a x)
      rw [← hsym] at h
      simp only [conj_im] at h
      linarith
    rw [inner_smul_right, I_mul_re, him, neg_zero]
  have h := @norm_sub_sq ℂ H _ _ _ a (I • x)
  simp only [RCLike.re_to_complex, hre, mul_zero, sub_zero, norm_smul, norm_I, one_mul] at h
  nlinarith [norm_nonneg x, norm_nonneg (a - I • x), sq_nonneg ‖a‖]

/-- A vector whose orbit has, against a dense set, the derivative of the orbit of `z` is
differentiable along the group, with derivative `z` at `0`. -/
theorem hasDerivAt_of_inner (hU : UnitaryGroup U) {D : Set H} (hD : Dense D) {x z : H}
    (h : ∀ y ∈ D, ∀ s, HasDerivAt (fun s => ⟪y, U s x⟫_ℂ) ⟪y, U s z⟫_ℂ s) :
    HasDerivAt (fun t => U t x) z 0 := by
  have hint : ∀ t, U t x - x = ∫ s in (0 : ℝ)..t, U s z := fun t => by
    refine hD.eq_of_inner_right ℂ fun y hy => ?_
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => h y hy s) ((hU.continuous_inner y z).intervalIntegrable _ _)
    rw [hU.zero_apply] at h1
    rw [inner_sub_right, ← h1]
    exact (innerSL ℂ y).intervalIntegral_comp_comm ((hU.continuous z).intervalIntegrable 0 t)
  have h2 := (intervalIntegral.integral_hasDerivAt_right
    ((hU.continuous z).intervalIntegrable 0 0) ((hU.continuous _).stronglyMeasurableAtFilter _ _)
    (hU.continuous z).continuousAt).add_const x
  rw [hU.zero_apply] at h2
  refine h2.congr_of_eventuallyEq (.of_forall fun t => ?_)
  dsimp only
  rw [← hint t, sub_add_cancel]

/-- **Invariant cores.** An operator inside the generator, defined on a dense set which the group
preserves, is closable with the generator as closure. -/
theorem closure_eq_generator_of_invariant (hU : UnitaryGroup U) {T : H →ₗ.[ℂ] H}
    (hle : ∀ x : T.domain, HasDerivAt (fun t => U t (x : H)) (I • T x) 0) {D : Set H}
    (hD : Dense D) (hsub : D ⊆ T.domain) (hinv : ∀ t, ∀ x ∈ D, U t x ∈ D) :
    T.IsClosable ∧ T.closure = generator U := by
  set R : Submodule ℂ H := LinearMap.range (T.toFun - I • T.domain.subtype) with hR
  have hdense : Dense (R : Set H) := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top.symm,
      Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    refine hD.eq_zero_of_inner_right ℂ (fun x hx => ?_)
    set φ : ℝ → ℂ := fun t => ⟪y, U t x⟫_ℂ with hφ
    have hd : ∀ t : ℝ, HasDerivAt φ (-φ t) t := fun t => by
      have h1 : HasDerivAt (fun s => U s x) (U t (I • T ⟨x, hsub hx⟩)) t :=
        hU.hasDerivAt_apply (hle ⟨x, hsub hx⟩) t
      have hmem : U t x ∈ T.domain := hsub (hinv t x hx)
      have h2 : I • T ⟨U t x, hmem⟩ = U t (I • T ⟨x, hsub hx⟩) := by
        refine (hle ⟨U t x, hmem⟩).unique ?_
        have h3 : HasDerivAt (fun s => U s (U t x)) (U t (I • T ⟨x, hsub hx⟩)) 0 := by
          simp only [hU.apply_apply]
          have h4 := (show HasDerivAt (fun s => U s x) (U t (I • T ⟨x, hsub hx⟩)) (0 + t) by
            rwa [zero_add]).comp_add_const 0 t
          simpa using h4
        exact h3
      have h5 := (hasDerivAt_const t y).inner ℂ h1
      have horth : ⟪y, T ⟨U t x, hmem⟩ - I • U t x⟫_ℂ = 0 :=
        Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range.2 ⟨⟨U t x, hmem⟩, rfl⟩) hy
      rw [inner_sub_right, inner_smul_right, sub_eq_zero] at horth
      refine (h5.congr_deriv ?_ : HasDerivAt φ (-φ t) t)
      rw [inner_zero_left, add_zero, ← h2, inner_smul_right, horth, ← mul_assoc, I_mul_I,
        neg_one_mul]
    have hconst : ∀ t : ℝ, φ t * Complex.exp (t : ℂ) = φ 0 := fun t => by
      have h0 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => φ s * Complex.exp (s : ℂ)) 0 s := fun s => by
        have he : HasDerivAt (fun s : ℝ => Complex.exp (s : ℂ)) (Complex.exp (s : ℂ)) s := by
          simpa using ((hasDerivAt_id s).ofReal_comp).cexp
        exact ((hd s).mul he).congr_deriv (by ring)
      have := is_const_of_deriv_eq_zero (fun s => (h0 s).differentiableAt) (fun s => (h0 s).deriv)
        t 0
      simpa using this
    have hlim : Tendsto (fun t : ℝ => ‖φ t * Complex.exp (t : ℂ)‖) atBot (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
        (by simpa using Real.tendsto_exp_atBot.const_mul (‖y‖ * ‖x‖))
      rw [norm_mul, Complex.norm_exp, ofReal_re]
      refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (Real.exp_nonneg _)
      rw [hU.norm_map]
    simp only [hconst] at hlim
    have h0 : φ 0 = 0 := norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hlim)
    simp only [hφ, hU.zero_apply] at h0
    exact inner_eq_zero_symm.1 h0
  refine hU.closure_eq_generator hle fun x z hz => ?_
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 (hdense (z - I • x))
  choose u hu using fun n => LinearMap.mem_range.1 (hw n)
  have hdiff : ∀ n, HasDerivAt (fun t => U t ((u n : H) - x)) (I • (T (u n) - z)) 0 := fun n => by
    simpa only [map_sub, smul_sub] using! (hle (u n)).sub hz
  have hwu : ∀ n, (T (u n) - z) - I • ((u n : H) - x) = w n - (z - I • x) := fun n => by
    rw [← hu n]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
      LinearPMap.toFun_eq_coe, smul_sub]
    abel
  have h0 : Tendsto (fun n => w n - (z - I • x)) atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.2 hlim
  have h1 : Tendsto (fun n => (u n : H) - x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using h0.norm)
    exact (hwu n) ▸ hU.norm_le_norm_sub_I_smul (hdiff n)
  have h2 : Tendsto (fun n => T (u n) - z) atTop (𝓝 0) := by
    have h := h0.add (h1.const_smul I)
    simp only [smul_zero, add_zero] at h
    refine h.congr fun n => ?_
    rw [← hwu n, sub_add_cancel]
  exact ⟨u, tendsto_sub_nhds_zero_iff.1 h1, tendsto_sub_nhds_zero_iff.1 h2⟩

end UnitaryGroup
