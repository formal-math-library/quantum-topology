/-
Closed two-forms over a disc which vanish far away in the fibres.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Fibre
import Canon.Lemmas.EmbeddedContact.ThickCurve.Norm
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Closed forms over discs

A closed two-form on the product of a disc and the plane vanishes far away in the fibres. Its
integral over the fibres is constant. If it is nearly of type `(1, 1)`, then its first moment in
the fibres is a nearly holomorphic function on the disc. The energy of its slope is an integral over
the border of a cut-off function.

## Main definitions

* `EmbeddedContact.IsStripForm`: these forms.
* `EmbeddedContact.fibreMoment`: the first moment.

## Main results

* `EmbeddedContact.IsStripForm.norm_wirtingerBar_fibreMoment_le`: the moment is nearly holomorphic.
* `EmbeddedContact.IsStripForm.integral_energy_eq`: the energy of the slope.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

open StableMappingClass.Moduli

/-- Values of a two-form at a point. -/
theorem abs_twoForm_le (T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (x y : ℂ × ℂ) :
    |T ![x, y]| ≤ ‖T‖ * ‖x‖ * ‖y‖ := by
  have := T.le_opNorm ![x, y]
  rwa [Fin.prod_univ_two, ← mul_assoc] at this

/-- Integrals over the fibres of a strip. -/
theorem setIntegral_strip {e : ℂ × ℂ → ℝ} {S : Set ℂ} (he : IntegrableOn e (S ×ˢ univ)) :
    (∀ᵐ w ∂volume.restrict S, Integrable fun z => e (w, z)) ∧
      IntegrableOn (fun w => ∫ z, e (w, z)) S ∧
        ∫ p in S ×ˢ univ, e p = ∫ w in S, ∫ z, e (w, z) := by
  have h1 : Integrable e ((volume.restrict S).prod (volume : Measure ℂ)) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at he
  refine ⟨h1.prod_right_ae, h1.integral_prod_left, ?_⟩
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ h1]

/-- The first moment of a two-form in the fibres. -/
def fibreMoment (τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (w : ℂ) : ℂ :=
  ∫ z, (τ (w, z) ![(0, 1), (0, I)] : ℂ) * z

/-- A closed two-form over a disc which vanishes far away in the fibres. -/
structure IsStripForm (τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (r δ : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ τ (ball 0 r ×ˢ univ)
  extDeriv_eq_zero {p : ℂ × ℂ} (hp : p.1 ∈ ball 0 r) : extDeriv τ p = 0
  eq_zero {p : ℂ × ℂ} (hp : δ < ‖p.2‖) : τ p = 0

namespace IsStripForm

variable {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {r δ : ℝ}

/-- The derivative of the moments. -/
theorem hasFDerivAt_moment (hτ : IsStripForm τ r δ) {w : ℂ} (hw : w ∈ ball 0 r) {h : ℂ → ℂ}
    (hh : ContDiff ℝ ∞ h) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w => ∫ z, (τ (w, z) ![(0, 1), (0, I)] : ℂ) * h z) D w ∧
      ∀ b, D b = ∫ z, ((τ (w, z) ![(0, I), (b, 0)] : ℂ) * fderiv ℝ h z 1 +
        (τ (w, z) ![(b, 0), (0, 1)] : ℂ) * fderiv ℝ h z I) :=
  hasFDerivAt_integral_of_extDeriv isOpen_ball hτ.contDiffOn
    (fun _ hp => hτ.extDeriv_eq_zero hp.1) (R := δ) (fun _ _ hz => hτ.eq_zero hz) hh hw

/-- **The integral over the fibres** is constant. -/
theorem integral_fibre_eq (hτ : IsStripForm τ r δ) {w : ℂ} (hw : w ∈ ball 0 r) :
    ∫ z, τ (w, z) ![(0, 1), (0, I)] = ∫ z, τ (0, z) ![(0, 1), (0, I)] := by
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self (pos_of_mem_ball hw)
  have h1 : ∀ w ∈ ball (0 : ℂ) r,
      HasFDerivAt (fun w => ∫ z, (τ (w, z) ![(0, 1), (0, I)] : ℂ) * 1) (0 : ℂ →L[ℝ] ℂ) w := by
    intro w hw
    obtain ⟨D, hD, hD'⟩ := hτ.hasFDerivAt_moment hw (h := fun _ => 1) contDiff_const
    convert hD
    ext b
    all_goals simp [hD']
  have h2 := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
    (fun w hw => (h1 w hw).differentiableAt.differentiableWithinAt) (fun w hw => (h1 w hw).fderiv)
    hw h0
  simp only [mul_one, integral_complex_ofReal] at h2
  exact_mod_cast h2

/-- The values of the form on one fibre. -/
theorem integrable_apply (hτ : IsStripForm τ r δ) {w : ℂ} (hw : w ∈ ball 0 r) (x y : ℂ × ℂ) :
    Integrable fun z => τ (w, z) ![x, y] := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro
    (isCompact_closedBall (0 : ℂ) δ) fun z hz => by rw [hτ.eq_zero (by simpa using hz)]; rfl)
  exact (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).continuous.comp
    (hτ.contDiffOn.continuousOn.comp_continuous (by fun_prop) fun z => ⟨hw, mem_univ z⟩)

/-- The form is integrable over smaller discs. -/
theorem integrableOn (hτ : IsStripForm τ r δ) {s : ℝ} (hs : s < r) :
    IntegrableOn τ (ball 0 s ×ˢ univ) := by
  have h1 : IntegrableOn τ (closedBall 0 s ×ˢ closedBall 0 δ) :=
    (hτ.contDiffOn.continuousOn.mono (prod_mono (closedBall_subset_ball hs)
      (subset_univ _))).integrableOn_compact ((isCompact_closedBall _ _).prod
        (isCompact_closedBall _ _))
  have h2 : ∀ p ∈ (ball (0 : ℂ) s ×ˢ (univ : Set ℂ)) \ (ball 0 s ×ˢ closedBall 0 δ), τ p = 0 :=
    fun p hp => hτ.eq_zero (not_le.1 fun h => hp.2 ⟨hp.1.1, mem_closedBall_zero_iff.2 h⟩)
  exact IntegrableOn.of_forall_sdiff_eq_zero (f := τ)
    (h1.mono_set (prod_mono ball_subset_closedBall subset_rfl)) (measurableSet_ball.prod .univ) h2

/-- The values of the form are integrable over smaller discs. -/
theorem integrableOn_apply (hτ : IsStripForm τ r δ) {s : ℝ} (hs : s < r) (x y : ℂ × ℂ) :
    IntegrableOn (fun p => τ p ![x, y]) (ball 0 s ×ˢ univ) :=
  (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).integrable_comp (hτ.integrableOn hs)

/-- The first moment is smooth. -/
theorem contDiffOn_fibreMoment (hτ : IsStripForm τ r δ) :
    ContDiffOn ℝ 1 (fibreMoment τ) (ball 0 r) := by
  have h1 (w : ℂ) : fibreMoment τ w =
      ∫ z in closedBall 0 δ, (1 : ℝ) • ((τ (w, z) ![(0, 1), (0, I)] : ℂ) * z) := by
    simp only [one_smul]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [hτ.eq_zero (by simpa using hz)]
    simp
  rw [show fibreMoment τ = _ from funext h1]
  have h2 : ContDiffOn ℝ ∞ (fun p => (τ p ![(0, 1), (0, I)] : ℂ) * p.2) (ball 0 r ×ˢ univ) :=
    (ofRealCLM.contDiff.comp_contDiffOn ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ
      ![(0, 1), (0, I)]).contDiff.comp_contDiffOn hτ.contDiffOn)).mul contDiff_snd.contDiffOn
  exact (ParametricSetIntegral.contDiffOn_setIntegral isOpen_ball uniqueDiffOn_univ
    (isCompact_closedBall 0 δ) (subset_univ _) continuousOn_const h2).of_le (by simp)

/-- **The first moment is nearly holomorphic** if the form is nearly of type `(1, 1)`. -/
theorem norm_wirtingerBar_fibreMoment_le (hτ : IsStripForm τ r δ) {w : ℂ} (hw : w ∈ ball 0 r)
    {e : ℂ → ℝ} (he : Integrable e)
    (h : ∀ z x y, |τ (w, z) ![I • x, I • y] - τ (w, z) ![x, y]| ≤ e z * ‖x‖ * ‖y‖) :
    ‖wirtingerBar (fibreMoment τ) w‖ ≤ ∫ z, e z := by
  obtain ⟨D, hD, hD'⟩ := hτ.hasFDerivAt_moment hw (h := fun z => z) contDiff_id
  have hi (x y : ℂ × ℂ) : Integrable fun z => (τ (w, z) ![x, y] : ℂ) :=
    (hτ.integrable_apply hw x y).ofReal
  have hb (b : ℂ) : Integrable fun z => (τ (w, z) ![(0, I), (b, 0)] : ℂ) +
      (τ (w, z) ![(b, 0), (0, 1)] : ℂ) * I := (hi _ _).add ((hi _ _).mul_const I)
  have h1 : wirtingerBar (fibreMoment τ) w = ∫ z, ((τ (w, z) ![(0, I), (1, 0)] : ℂ) +
      (τ (w, z) ![(1, 0), (0, 1)] : ℂ) * I + I * ((τ (w, z) ![(0, I), (I, 0)] : ℂ) +
        (τ (w, z) ![(I, 0), (0, 1)] : ℂ) * I)) / 2 := by
    rw [wirtingerBar, show fderiv ℝ (fibreMoment τ) w = D from hD.fderiv, hD', hD', integral_div,
      integral_add (hb 1) ((hb I).const_mul I), integral_const_mul]
    simp
  rw [h1]
  refine norm_integral_le_of_norm_le he (.of_forall fun z => ?_)
  have h2 := h z (0, I) (1, 0)
  have h3 := h z (0, 1) (1, 0)
  simp only [← twoForm_apply, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, I_mul_I, Prod.norm_mk,
    norm_I, norm_one, norm_zero] at h2 h3 ⊢
  set T := twoForm (τ (w, z))
  have h4 : T (0, -1) (I, 0) = T (I, 0) (0, 1) := by
    rw [show ((0 : ℂ), (-1 : ℂ)) = -(0, 1) by simp, map_neg, LinearMap.neg_apply, twoForm_swap,
      neg_neg]
  have h5 : T (0, 1) (1, 0) = -T (1, 0) (0, 1) := twoForm_swap _ _ _
  rw [h4] at h2
  rw [h5] at h3
  norm_num at h2 h3
  have h6 : ((T (0, I) (1, 0) : ℂ) + (T (1, 0) (0, 1) : ℂ) * I + I * ((T (0, I) (I, 0) : ℂ) +
      (T (I, 0) (0, 1) : ℂ) * I)) / 2 = (((T (0, I) (1, 0) - T (I, 0) (0, 1) : ℝ) : ℂ) +
        ((T (0, I) (I, 0) + T (1, 0) (0, 1) : ℝ) : ℂ) * I) / 2 := by
    push_cast
    linear_combination (T (I, 0) (0, 1) : ℂ) / 2 * I_mul_I
  rw [h6, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_sub_comm]
  linarith

/-- The form against a continuous function with compact support. -/
theorem integrable_mul_apply (hτ : IsStripForm τ r δ) {g : ℂ × ℂ → ℝ} (hg : Continuous g)
    {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ ball 0 r) (h0 : ∀ p, p.1 ∉ K → g p = 0)
    (x y : ℂ × ℂ) : Integrable fun p => g p * τ p ![x, y] := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun p => ?_)
    (HasCompactSupport.intro (hK.prod (isCompact_closedBall 0 δ)) fun p hp => ?_)
  · by_cases hp : p.1 ∈ K
    · have hO : IsOpen (ball (0 : ℂ) r ×ˢ (univ : Set ℂ)) := isOpen_ball.prod isOpen_univ
      exact hg.continuousAt.mul ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ
        ![x, y]).continuous.continuousAt.comp (hτ.contDiffOn.continuousOn.continuousAt
          (hO.mem_nhds ⟨hKr hp, mem_univ _⟩)))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually
        (hK.isClosed.isOpen_compl.eventually_mem hp)] with q hq
      rw [h0 q hq, zero_mul]
  · by_cases h1 : p.1 ∈ K
    · have h2 : δ < ‖p.2‖ := not_le.1 fun h => hp ⟨h1, mem_closedBall_zero_iff.2 h⟩
      simp [hτ.eq_zero h2]
    · rw [h0 p h1, zero_mul]

/-- **The energy of the slope** is an integral over the border of a cut-off function. -/
theorem integral_energy_eq (hτ : IsStripForm τ r δ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hs : tsupport χ ⊆ ball 0 r) (hc : HasCompactSupport χ) (c : ℂ) :
    ∫ p : ℂ × ℂ, χ p.1 * τ p ![(1, 0), (I, 0)] =
      ∫ p : ℂ × ℂ, (p.2 - c).re * (fderiv ℝ χ p.1 I * τ p ![(1, 0), (0, 1)] -
        fderiv ℝ χ p.1 1 * τ p ![(I, 0), (0, 1)]) := by
  let G (x y : ℂ × ℂ) (p : ℂ × ℂ) : ℝ := χ p.1 * (p.2 - c).re * τ p ![x, y]
  have hO : IsOpen (ball (0 : ℂ) r ×ˢ (univ : Set ℂ)) := isOpen_ball.prod isOpen_univ
  have hev (x y : ℂ × ℂ) : ContDiffOn ℝ 1 (fun p => τ p ![x, y]) (ball 0 r ×ˢ univ) :=
    ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).contDiff.comp_contDiffOn
      hτ.contDiffOn).of_le (by simp)
  have hre : ContDiff ℝ 1 fun p : ℂ × ℂ => (p.2 - c).re :=
    Complex.reCLM.contDiff.comp (contDiff_snd.sub contDiff_const)
  have hzero {p : ℂ × ℂ} (hp : p.1 ∉ ball 0 r) (x y : ℂ × ℂ) : G x y =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.1 fun h => hp (hs h))] with q hq
    simp [G, show χ q.1 = 0 from hq]
  have hG (x y : ℂ × ℂ) : ContDiff ℝ 1 (G x y) := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p.1 ∈ ball 0 r
    · exact ((hχ.comp contDiff_fst).mul hre).contDiffAt.mul
        ((hev x y).contDiffAt (hO.mem_nhds ⟨hp, mem_univ _⟩))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero hp x y)
  have hGc (x y : ℂ × ℂ) : HasCompactSupport (G x y) := by
    refine HasCompactSupport.intro (hc.isCompact.prod (isCompact_closedBall 0 δ)) fun p hp => ?_
    by_cases h1 : p.1 ∈ tsupport χ
    · have h2 : δ < ‖p.2‖ := not_le.1 fun h => hp ⟨h1, mem_closedBall_zero_iff.2 h⟩
      simp [G, hτ.eq_zero h2]
    · simp [G, image_eq_zero_of_notMem_tsupport h1]
  have hGi (x y v : ℂ × ℂ) : Integrable fun p => fderiv ℝ (G x y) p v :=
    (((hG x y).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hGc x y).fderiv_apply ℝ v)
  have h0 (x y v : ℂ × ℂ) : ∫ p, fderiv ℝ (G x y) p v = 0 := by
    have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : ℂ × ℂ => (1 : ℝ)) (g := G x y) (v := v) (by simp) (by simpa using hGi x y v)
      (by simpa using (hG x y).continuous.integrable_of_hasCompactSupport (hGc x y))
      (fun _ _ => differentiableAt_const _) fun p _ => (hG x y).differentiable one_ne_zero p
  -- the derivatives in the three directions
  have hd (p : ℂ × ℂ) : fderiv ℝ (G (1, 0) (I, 0)) p (0, 1) - fderiv ℝ (G (1, 0) (0, 1)) p (I, 0) +
      fderiv ℝ (G (I, 0) (0, 1)) p (1, 0) = χ p.1 * τ p ![(1, 0), (I, 0)] -
        (p.2 - c).re * (fderiv ℝ χ p.1 I * τ p ![(1, 0), (0, 1)] -
          fderiv ℝ χ p.1 1 * τ p ![(I, 0), (0, 1)]) := by
    by_cases hp : p.1 ∈ ball 0 r
    swap
    · have h1 : p.1 ∉ tsupport χ := fun h => hp (hs h)
      rw [(hzero hp _ _).fderiv_eq, (hzero hp _ _).fderiv_eq, (hzero hp _ _).fderiv_eq,
        image_eq_zero_of_notMem_tsupport h1, fderiv_of_notMem_tsupport ℝ h1]
      simp
    have hτp : DifferentiableAt ℝ τ p :=
      (hτ.contDiffOn.differentiableOn (by simp)).differentiableAt (hO.mem_nhds ⟨hp, mem_univ _⟩)
    have h1 (x y v : ℂ × ℂ) : fderiv ℝ (G x y) p v = (fderiv ℝ χ p.1 v.1 * (p.2 - c).re +
        χ p.1 * v.2.re) * τ p ![x, y] + χ p.1 * (p.2 - c).re * fderiv ℝ τ p v ![x, y] := by
      have h2 : HasFDerivAt (fun p : ℂ × ℂ => χ p.1)
          ((fderiv ℝ χ p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
        (hχ.differentiable one_ne_zero p.1).hasFDerivAt.comp p hasFDerivAt_fst
      have h3 : HasFDerivAt (fun p : ℂ × ℂ => (p.2 - c).re)
          (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
        Complex.reCLM.hasFDerivAt.comp p (hasFDerivAt_snd.sub_const c)
      have h4 : HasFDerivAt (fun p => τ p ![x, y])
          ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).comp (fderiv ℝ τ p)) p :=
        (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).hasFDerivAt.comp p hτp.hasFDerivAt
      rw [show fderiv ℝ (G x y) p = _ from ((h2.mul h3).mul h4).fderiv]
      simp
      ring
    have h2 := fderiv_apply_of_extDeriv (hτ.extDeriv_eq_zero hp) (0, 1) (1, 0) (I, 0)
    have h3 := twoForm_swap (fderiv ℝ τ p (1, 0)) (I, 0) (0, 1)
    have h4 := twoForm_swap (fderiv ℝ τ p (I, 0)) (1, 0) (0, 1)
    simp only [twoForm_apply] at h3 h4
    rw [h1, h1, h1, h2, h3, h4]
    simp
    ring
  have h1 : ∫ p, (fderiv ℝ (G (1, 0) (I, 0)) p (0, 1) - fderiv ℝ (G (1, 0) (0, 1)) p (I, 0) +
      fderiv ℝ (G (I, 0) (0, 1)) p (1, 0)) = 0 := by
    have h2 : Integrable fun p => fderiv ℝ (G (1, 0) (I, 0)) p (0, 1) -
        fderiv ℝ (G (1, 0) (0, 1)) p (I, 0) := (hGi _ _ _).sub (hGi _ _ _)
    rw [integral_add h2 (hGi _ _ _), integral_sub (hGi _ _ _) (hGi _ _ _), h0, h0, h0, sub_zero,
      add_zero]
  have h2 (v : ℂ) (x y : ℂ × ℂ) :
      Integrable fun p => (p.2 - c).re * fderiv ℝ χ p.1 v * τ p ![x, y] :=
    hτ.integrable_mul_apply (g := fun p => (p.2 - c).re * fderiv ℝ χ p.1 v)
      (hre.continuous.mul (((hχ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
        continuous_const)) hc.isCompact hs (fun p hp => by
          rw [fderiv_of_notMem_tsupport ℝ hp]; simp) x y
  simp only [hd] at h1
  rwa [integral_sub (hτ.integrable_mul_apply (g := fun p => χ p.1)
    (hχ.continuous.comp continuous_fst) hc.isCompact hs (fun p hp =>
      image_eq_zero_of_notMem_tsupport hp) _ _) (((h2 I (1, 0) (0, 1)).sub
        (h2 1 (I, 0) (0, 1))).congr (.of_forall fun p => by simp only [Pi.sub_apply]; ring)),
    sub_eq_zero] at h1

end IsStripForm

end EmbeddedContact
