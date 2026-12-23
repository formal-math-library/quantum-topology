/-
Functions with several values and weak derivatives, on circles.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.CirclePrimitive
import Canon.Lemmas.EmbeddedContact.ManyValued.Limit
import Canon.Lemmas.EmbeddedContact.ManyValued.Polar
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak curves on circles

A weak curve has several values without order, and weak derivatives. On almost every circle a smooth
function of the values is a primitive of the expected derivative, so the values move along the
circle like those of continuous functions.

## Main results

* `EmbeddedContact.IsWeakCurve.integral_div_mul_add`: weak derivatives of functions of the values.
* `EmbeddedContact.IsWeakCurve.ae_exists_ae_eq`: functions of the values on circles.
-/

open Complex MeasureTheory Metric Real Set
open scoped ContDiff ComplexConjugate

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {R : ℝ} {N : ℕ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

/-- Symmetric functions of the values and derivatives are integrable if they grow at most
quadratically in the derivatives. -/
theorem IsWeakCurve.integrableOn_sum (h : IsWeakCurve J R y y') {g : ℂ → (ℂ →L[ℝ] ℂ) → ℝ}
    (hg : Continuous fun p : ℂ × (ℂ →L[ℝ] ℂ) => g p.1 p.2) {C : ℝ}
    (hC : ∀ z A, ‖z‖ ≤ 1 → |g z A| ≤ C * (1 + ‖A‖ ^ 2)) :
    IntegrableOn (fun x => ∑ i, g (y x i) (y' x i)) (ball 0 2) := by
  have h1 : AEStronglyMeasurable (fun x => ∑ i, g (y x i) (y' x i))
      (volume.restrict (ball 0 2)) := by
    have h2 := h.measurable (fun z A => (g z A : ℂ)) (continuous_ofReal.comp hg)
    refine (continuous_re.comp_aestronglyMeasurable h2).congr (.of_forall fun x => ?_)
    simp
  have h2 : IntegrableOn (fun x => C * (N + ∑ i, ‖y' x i‖ ^ 2)) (ball 0 2) :=
    ((integrableOn_const measure_ball_lt_top.ne).add h.integrableOn).const_mul C
  refine h2.mono' h1 (.of_forall fun x => (Finset.abs_sum_le_sum_abs _ _).trans ?_)
  calc ∑ i, |g (y x i) (y' x i)| ≤ ∑ i, C * (1 + ‖y' x i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hC _ _ (h.norm_le_one x i)
    _ = C * (N + ∑ i, ‖y' x i‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp

/-- A continuous one-form on the plane, evaluated on the derivatives. -/
theorem IsWeakCurve.integrableOn_sum_apply (h : IsWeakCurve J R y y') {G : ℂ → ℂ →L[ℝ] ℝ}
    (hG : Continuous G) (v : ℂ) :
    IntegrableOn (fun x => ∑ i, G (y x i) (y' x i v)) (ball 0 2) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hG.continuousOn
  refine h.integrableOn_sum (g := fun z A => G z (A v)) (C := C * ‖v‖) (by fun_prop)
    fun z A hz => ?_
  have h1 := hC z (by simpa using hz)
  have h2 : 0 ≤ C := (norm_nonneg _).trans h1
  calc |G z (A v)| ≤ ‖G z‖ * ‖A v‖ := (G z).le_opNorm _
    _ ≤ C * (‖A‖ * ‖v‖) := by
      gcongr
      exact A.le_opNorm v
    _ ≤ C * ‖v‖ * (1 + ‖A‖ ^ 2) := by
      have h3 : ‖A‖ ≤ 1 + ‖A‖ ^ 2 := by nlinarith [sq_nonneg (‖A‖ - 1), norm_nonneg A]
      calc C * (‖A‖ * ‖v‖) = C * ‖v‖ * ‖A‖ := by ring
        _ ≤ _ := by gcongr

/-- A continuous function of the values. -/
theorem IsWeakCurve.integrableOn_sum_comp (h : IsWeakCurve J R y y') {F : ℂ → ℝ}
    (hF : Continuous F) : IntegrableOn (fun x => ∑ i, F (y x i)) (ball 0 2) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF.continuousOn
  refine h.integrableOn_sum (g := fun z _ => F z) (C := C) (by fun_prop) fun z A hz => ?_
  have h1 := hC z (by simpa using hz)
  have h2 : 0 ≤ C := (norm_nonneg _).trans h1
  exact h1.trans (le_mul_of_one_le_right h2 (by nlinarith [sq_nonneg ‖A‖]))

/-- Functions of the values have the expected weak derivatives. -/
theorem IsWeakCurve.integral_fderiv_mul_add (h : IsWeakCurve J R y y') {χ : ℂ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (h2 : tsupport χ ⊆ ball 0 2) {F : ℂ → ℝ}
    (hF : ContDiff ℝ ∞ F) (v : ℂ) :
    ∫ x in ball 0 2, (fderiv ℝ χ x v * (∑ i, F (y x i) : ℝ) +
      χ x * (∑ i, fderiv ℝ F (y x i) (y' x i v) : ℝ)) = 0 := by
  set κ : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩ with hκ
  set f : ℂ × ℂ → ℂ := fun p => χ p.1 * ((κ p.2 * F p.2 : ℝ) : ℂ) with hf
  have hfc : ContDiff ℝ ∞ f := by
    refine (hχ.comp contDiff_fst).mul ?_
    exact ofRealCLM.contDiff.comp ((κ.contDiff.comp contDiff_snd).mul (hF.comp contDiff_snd))
  have hts : tsupport f ⊆ tsupport χ ×ˢ closedBall 0 3 := by
    refine closure_minimal (fun p hp => ?_) ((isClosed_tsupport _).prod isClosed_closedBall)
    rw [Function.mem_support] at hp
    refine ⟨subset_tsupport _ fun h0 => hp (by simp [hf, h0]), ?_⟩
    by_contra h3
    refine hp ?_
    rw [mem_closedBall, not_le] at h3
    simp [hf, κ.zero_of_le_dist h3.le]
  have h1 := h.integral_eq_zero f hfc (.of_isClosed_subset (hc.isCompact.prod
    (isCompact_closedBall _ _)) (isClosed_tsupport _) hts)
    (hts.trans (prod_mono h2 (subset_univ _))) v
  rw [← h1]
  congr with x
  rw [ofReal_sum, ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : HasFDerivAt (fun z => ((κ z * F z : ℝ) : ℂ)) (ofRealCLM.comp (fderiv ℝ F (y x i)))
      (y x i) := by
    refine (ofRealCLM.hasFDerivAt.comp (y x i)
      (hF.differentiable (by simp)).differentiableAt.hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [closedBall_mem_nhds_of_mem (show y x i ∈ ball (0 : ℂ) 2 by
      rw [mem_ball_zero_iff]; linarith [h.norm_le_one x i])] with z hz
    simp [κ.one_of_mem_closedBall hz]
  have h4 : HasFDerivAt (fun p : ℂ × ℂ => χ p.1) ((fderiv ℝ χ x).comp (.fst ℝ ℂ ℂ)) (x, y x i) :=
    (hχ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp (x, y x i) hasFDerivAt_fst
  have h6 : HasFDerivAt (fun p : ℂ × ℂ => ((κ p.2 * F p.2 : ℝ) : ℂ))
      ((ofRealCLM.comp (fderiv ℝ F (y x i))).comp (.snd ℝ ℂ ℂ)) (x, y x i) :=
    HasFDerivAt.comp (g := fun z => ((κ z * F z : ℝ) : ℂ)) (x, y x i) h3 hasFDerivAt_snd
  have h7 : HasFDerivAt f _ (x, y x i) := h4.mul h6
  rw [h7.fderiv]
  have h5 : κ (y x i) = 1 := κ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]; exact (h.norm_le_one x i).trans (by norm_num))
  simp [h5]
  ring

/-- Products with a continuous function with compact support. -/
theorem integrableOn_mul_ofReal {χ : ℂ → ℂ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {g : ℂ → ℝ} {s : Set ℂ} (hg : IntegrableOn g s) :
    IntegrableOn (fun x => χ x * (g x : ℂ)) s := by
  obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hc
  exact (Integrable.ofReal hg).bdd_mul hχ.aestronglyMeasurable (.of_forall hC)

/-- Vector fields with compact support and functions of the values. -/
theorem IsWeakCurve.integral_div_mul_add (h : IsWeakCurve J R y y') {V W : ℂ → ℂ}
    (hV : ContDiff ℝ ∞ V) (hVc : HasCompactSupport V) (hV2 : tsupport V ⊆ ball 0 2)
    (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) (hW2 : tsupport W ⊆ ball 0 2) {F : ℂ → ℝ}
    (hF : ContDiff ℝ ∞ F) :
    ∫ x in ball 0 2, ((fderiv ℝ V x 1 + fderiv ℝ W x I) * (∑ i, F (y x i) : ℝ) +
      (V x * (∑ i, fderiv ℝ F (y x i) (y' x i 1) : ℝ) +
        W x * (∑ i, fderiv ℝ F (y x i) (y' x i I) : ℝ))) = 0 := by
  have h1 {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (v : ℂ) :
      IntegrableOn (fun x => fderiv ℝ χ x v * (∑ i, F (y x i) : ℝ) +
        χ x * (∑ i, fderiv ℝ F (y x i) (y' x i v) : ℝ)) (ball 0 2) := by
    exact (integrableOn_mul_ofReal ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ v) (h.integrableOn_sum_comp hF.continuous)).add
        (integrableOn_mul_ofReal hχ.continuous hc
          (h.integrableOn_sum_apply (hF.continuous_fderiv (by simp)) v))
  have h2 := integral_add (h1 hV hVc 1) (h1 hW hWc I)
  rw [h.integral_fderiv_mul_add hV hVc hV2 hF, h.integral_fderiv_mul_add hW hWc hW2 hF,
    add_zero] at h2
  rw [← h2]
  congr with x
  ring

/-- A smooth function of the distance. -/
theorem contDiff_comp_norm_sub {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) {r : ℝ}
    (hr : tsupport α ⊆ Ioo 0 r) (x₀ : ℂ) : ContDiff ℝ ∞ fun x => α ‖x - x₀‖ := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x x₀ with rfl | hx
  · have h1 : ∀ᶠ s in nhds (0 : ℝ), α s = 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h => lt_irrefl _ (hr h).1
    have h2 : Filter.Tendsto (fun z => ‖z - x‖) (nhds x) (nhds 0) := by
      have h3 : Continuous fun z => ‖z - x‖ := by fun_prop
      simpa using h3.tendsto x
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h2.eventually h1)
  · exact hα.contDiffAt.comp x ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hx))

/-- Derivatives of `α |x - x₀| (x - x₀) ^ k` along circles. -/
theorem fderiv_mul_pow_apply {α : ℝ → ℝ} {x₀ : ℂ} (hα : ContDiff ℝ ∞ fun x => α ‖x - x₀‖) (k : ℕ)
    (x : ℂ) : fderiv ℝ (fun x => (α ‖x - x₀‖ : ℂ) * (x - x₀) ^ k) x ((x - x₀) * I) =
      k * I * ((α ‖x - x₀‖ : ℂ) * (x - x₀) ^ k) := by
  set χ : ℂ → ℂ := fun x => (α ‖x - x₀‖ : ℂ) * (x - x₀) ^ k with hχ
  have h1 : ContDiff ℝ ∞ χ :=
    (ofRealCLM.contDiff.comp hα).mul ((contDiff_id.sub contDiff_const).pow k)
  have h2 : HasDerivAt (fun t : ℝ => x₀ + (x - x₀) * exp (t * I)) ((x - x₀) * I) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => exp (t * I)) I 0 := by
      have h4 := ((ofRealCLM.hasDerivAt (x := 0)).mul_const I).cexp
      simpa using h4
    exact (h3.const_mul (x - x₀)).const_add x₀
  have h5 : HasDerivAt (fun t : ℝ => χ (x₀ + (x - x₀) * exp (t * I)))
      (fderiv ℝ χ x ((x - x₀) * I)) 0 := by
    have h6 : HasFDerivAt χ (fderiv ℝ χ x) (x₀ + (x - x₀) * exp ((0 : ℝ) * I)) := by
      simpa using (h1.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact h6.comp_hasDerivAt 0 h2
  have h7 : HasDerivAt (fun t : ℝ => χ (x₀ + (x - x₀) * exp (t * I))) (k * I * χ x) 0 := by
    have h8 (t : ℝ) : χ (x₀ + (x - x₀) * exp (t * I)) = exp (t * (k * I)) * χ x := by
      have h9 : exp (t * (k * I)) = exp (t * I) ^ k := by
        rw [← Complex.exp_nat_mul]
        ring_nf
      simp only [hχ, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, h9, mul_pow]
      ring
    simp only [h8]
    have h4 := ((ofRealCLM.hasDerivAt (x := 0)).mul_const (k * I)).cexp.mul_const (χ x)
    simpa using h4
  exact h5.unique h7

/-- Functions of the values and rotations about a point. -/
theorem IsWeakCurve.integral_rotation (h : IsWeakCurve J R y y') {x₀ : ℂ} {r : ℝ}
    (hr : ball x₀ r ⊆ ball 0 2) {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) {α : ℝ → ℝ}
    (hα : ContDiff ℝ ∞ α) (hαr : tsupport α ⊆ Ioo 0 r) (k : ℕ) :
    ∫ x in ball x₀ r, (α ‖x - x₀‖ : ℂ) * ((x - x₀) ^ k * (k * I * (∑ i, F (y x i) : ℝ) +
      (∑ i, fderiv ℝ F (y x i) (y' x i ((x - x₀) * I)) : ℝ))) = 0 := by
  have h1 := contDiff_comp_norm_sub hα hαr x₀
  set χ : ℂ → ℂ := fun x => (α ‖x - x₀‖ : ℂ) * (x - x₀) ^ k with hχ
  have h2 : ContDiff ℝ ∞ χ :=
    (ofRealCLM.contDiff.comp h1).mul ((contDiff_id.sub contDiff_const).pow k)
  have h3 : tsupport χ ⊆ (fun x => ‖x - x₀‖) ⁻¹' tsupport α := by
    refine closure_minimal (fun x hx => subset_tsupport α fun h0 => hx ?_)
      ((isClosed_tsupport α).preimage (by fun_prop))
    simp [hχ, h0]
  have h4 : tsupport χ ⊆ ball x₀ r := fun x hx => by
    rw [mem_ball, dist_eq_norm]
    exact (hαr (h3 hx)).2
  have h5 : HasCompactSupport χ := (isCompact_closedBall x₀ r).of_isClosed_subset
    (isClosed_tsupport χ) (h4.trans ball_subset_closedBall)
  have h6 {L : ℂ → ℝ} (hL : ContDiff ℝ ∞ L) : ContDiff ℝ ∞ (fun x => (L x : ℂ) * χ x) ∧
      HasCompactSupport (fun x => (L x : ℂ) * χ x) ∧
      tsupport (fun x => (L x : ℂ) * χ x) ⊆ ball 0 2 :=
    ⟨(ofRealCLM.contDiff.comp hL).mul h2, h5.mul_left,
      (tsupport_mul_subset_right.trans h4).trans hr⟩
  have h7 : ContDiff ℝ ∞ fun x : ℂ => -(x - x₀).im :=
    (imCLM.contDiff.comp (contDiff_id.sub contDiff_const)).neg
  have h8 : ContDiff ℝ ∞ fun x : ℂ => (x - x₀).re :=
    reCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  have h9 := h.integral_div_mul_add (h6 h7).1 (h6 h7).2.1 (h6 h7).2.2 (h6 h8).1 (h6 h8).2.1
    (h6 h8).2.2 hF
  rw [← h9, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hr]
  · congr with x
    have e1 : HasFDerivAt (fun x : ℂ => ((-(x - x₀).im : ℝ) : ℂ)) (ofRealCLM.comp (-imCLM)) x :=
      ofRealCLM.hasFDerivAt.comp x (imCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).neg
    have e2 : HasFDerivAt (fun x : ℂ => (((x - x₀).re : ℝ) : ℂ)) (ofRealCLM.comp reCLM) x :=
      ofRealCLM.hasFDerivAt.comp x (reCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀))
    have e3 : HasFDerivAt χ (fderiv ℝ χ x) x :=
      (h2.differentiable (by simp)).differentiableAt.hasFDerivAt
    have e4 : HasFDerivAt (fun x : ℂ => ((-(x - x₀).im : ℝ) : ℂ) * χ x) _ x := e1.mul e3
    have e5 : HasFDerivAt (fun x : ℂ => (((x - x₀).re : ℝ) : ℂ) * χ x) _ x := e2.mul e3
    have e6 : (x - x₀) * I = (-(x - x₀).im) • (1 : ℂ) + (x - x₀).re • I := by
      apply Complex.ext <;> simp
    have e7 := fderiv_mul_pow_apply h1 k x
    rw [← hχ, e6, map_add, map_smul, map_smul] at e7
    have e8 (G : ℂ → ℂ →L[ℝ] ℝ) : ∑ i, G (y x i) (y' x i ((x - x₀) * I)) =
        -(x - x₀).im * ∑ i, G (y x i) (y' x i 1) + (x - x₀).re * ∑ i, G (y x i) (y' x i I) := by
      simp only [e6, map_add, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]
    rw [e4.fderiv, e5.fderiv, e8 (fderiv ℝ F)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, neg_apply,
      ofRealCLM_apply, imCLM_apply, reCLM_apply, one_im, I_re, neg_zero, ofReal_zero, mul_zero,
      add_zero, real_smul] at e7 ⊢
    push_cast at e7 ⊢
    linear_combination (-(∑ i, (F (y x i) : ℂ))) * e7
  · intro x hx
    have e1 : α ‖x - x₀‖ = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h0 => hx.2 ?_
      rw [mem_ball, dist_eq_norm]
      exact (hαr h0).2
    simp [e1]

/-- A one-form on the plane, evaluated on the derivatives in the direction of a rotation. -/
theorem IsWeakCurve.integrableOn_sum_apply_mul (h : IsWeakCurve J R y y') {G : ℂ → ℂ →L[ℝ] ℝ}
    (hG : Continuous G) (x₀ : ℂ) :
    IntegrableOn (fun x => ∑ i, G (y x i) (y' x i ((x - x₀) * I))) (ball 0 2) := by
  have h1 (x : ℂ) : ∑ i, G (y x i) (y' x i ((x - x₀) * I)) =
      -(x - x₀).im * ∑ i, G (y x i) (y' x i 1) + (x - x₀).re * ∑ i, G (y x i) (y' x i I) := by
    have e6 : (x - x₀) * I = (-(x - x₀).im) • (1 : ℂ) + (x - x₀).re • I := by
      apply Complex.ext <;> simp
    simp only [e6, map_add, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]
  have h2 {L : ℂ → ℝ} (hL : Continuous L) (v : ℂ) :
      IntegrableOn (fun x => L x * ∑ i, G (y x i) (y' x i v)) (ball 0 2) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn hL.continuousOn
    refine (h.integrableOn_sum_apply hG v).bdd_mul hL.aestronglyMeasurable (c := C) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx)
  simp only [h1]
  exact (h2 (by fun_prop) 1).add (h2 (by fun_prop) I)

/-- **Functions of the values on circles.**  On almost every circle a smooth function of the values
is a primitive of the expected derivative. -/
theorem IsWeakCurve.ae_exists_ae_eq (h : IsWeakCurve J R y y') {x₀ : ℂ} {r : ℝ}
    (hr : ball x₀ r ⊆ ball 0 2) {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ∀ᵐ s, s ∈ Ioo 0 r → (∫ t in (-π)..π, ∑ i, fderiv ℝ F (y (circleMap x₀ s t) i)
        (y' (circleMap x₀ s t) i (circleMap 0 s t * I)) = 0) ∧
      ∃ c : ℝ, ∀ᵐ t ∂(volume.restrict (Ioc (-π) π)), ∑ i, F (y (circleMap x₀ s t) i) =
        c + ∫ u in (-π)..t, ∑ i, fderiv ℝ F (y (circleMap x₀ s u) i)
          (y' (circleMap x₀ s u) i (circleMap 0 s u * I)) := by
  have hF' : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have h1 := (h.integrableOn_sum_comp hF.continuous).mono_set hr
  have h2 := (h.integrableOn_sum_apply_mul hF' x₀).mono_set hr
  set g : ℕ → ℂ → ℂ := fun k x => (x - x₀) ^ k * (k * I * (∑ i, F (y x i) : ℝ) +
      (∑ i, fderiv ℝ F (y x i) (y' x i ((x - x₀) * I)) : ℝ)) with hg
  have h0 {f χ : ℂ → ℂ} (hf : IntegrableOn f (ball x₀ r)) (hχ : Continuous χ) :
      IntegrableOn (fun x => χ x * f x) (ball x₀ r) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hχ.continuousOn
    refine hf.bdd_mul hχ.aestronglyMeasurable (c := C) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx)
  have h3 (k : ℕ) : IntegrableOn (g k) (ball x₀ r) :=
    h0 ((Integrable.const_mul (Integrable.ofReal h1) _).add (Integrable.ofReal h2)) (by fun_prop)
  have h4 (k : ℕ) : ∀ᵐ s, s ∈ Ioo 0 r → s • ∫ t in (-π)..π, g k (circleMap x₀ s t) = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (integrableOn_integral_circleMap (h3 k)).locallyIntegrableOn fun α hα _ hαr => ?_
    have h5 := (setIntegral_ball_eq (h0 (h3 k) (χ := fun x => (α ‖x - x₀‖ : ℂ))
      (continuous_ofReal.comp (hα.continuous.comp (by fun_prop))))).symm.trans
      (h.integral_rotation hr hF hα hαr k)
    rw [← h5, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 r)]
    · refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      simp only [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hs.1,
        intervalIntegral.integral_const_mul, real_smul]
      ring
    · intro s hs
      rw [image_eq_zero_of_notMem_tsupport fun h0 => hs (hαr h0), zero_smul]
  filter_upwards [ae_all_iff.2 h4, ae_intervalIntegrable_circleMap h1,
    ae_intervalIntegrable_circleMap h2] with s hs hs1 hs2 hsr
  specialize hs1 hsr
  specialize hs2 hsr
  simp only [circleMap_sub_center] at hs2
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have h5 (k : ℕ) : ∫ t in (-π)..π, exp (k * t * I) * (k * I * (∑ i, F (y (circleMap x₀ s t) i) : ℝ)
      + (∑ i, fderiv ℝ F (y (circleMap x₀ s t) i)
        (y' (circleMap x₀ s t) i (circleMap 0 s t * I)) : ℝ)) = 0 := by
    have h6 := hs k hsr
    rw [smul_eq_zero, or_iff_right hsr.1.ne'] at h6
    have h7 (t : ℝ) : circleMap 0 s t ^ k = s ^ k * exp (k * t * I) := by
      rw [circleMap_zero, mul_pow, ← Complex.exp_nat_mul, mul_assoc]
    simp only [hg, circleMap_sub_center, h7, mul_assoc, intervalIntegral.integral_const_mul] at h6
    rw [mul_eq_zero, or_iff_right (pow_ne_zero k (ofReal_ne_zero.2 hsr.1.ne'))] at h6
    simpa only [mul_assoc] using h6
  refine ⟨?_, exists_ae_eq_add_primitive hs1.1.aestronglyMeasurable (M := N * C) (fun t => ?_)
    hs2 h5⟩
  · have h6 := h5 0
    simp only [Nat.cast_zero, zero_mul, Complex.exp_zero, zero_add, one_mul,
      intervalIntegral.integral_ofReal] at h6
    exact_mod_cast h6
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun i _ =>
      hC _ (by simpa using h.norm_le_one _ i)).trans (by simp))

end EmbeddedContact
