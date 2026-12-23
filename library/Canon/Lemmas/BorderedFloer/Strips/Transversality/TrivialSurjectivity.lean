/-
The equation of a constant strip in one fibre is solvable up to small errors.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Frames
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelFredholm
import Canon.Lemmas.FloerAnalysis.TR.TurnedBijective
import Canon.Lemmas.FloerAnalysis.TRI.StripTransfer
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The operator of a constant strip

Along a constant component the linearised equation is `∂_s + J(s) ∂_t` on maps of the strip that
are imaginary on the left edge and real on the right one.  The frame turns the two lines into the
real one and the operator into one with a rotation of speed `-π/2` as term of order zero, which is
bijective.  As smooth maps with compact support are dense in its domain, their images are dense.
Holomorphic changes of coordinates are bounded in `L^p` on compact sets.

## Main results

* `BorderedFloer.Strips.exists_approx_constantStrip`: the dense range.
* `BorderedFloer.Strips.exists_eLpNorm_comp_le`: changes of coordinates.
-/

open scoped ContDiff Topology ENNReal NNReal ComplexConjugate
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

/-- **A holomorphic change of coordinates is bounded in `L^p` on a compact set of the strip.** -/
theorem exists_eLpNorm_comp_le {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : DifferentiableOn ℂ T T.source) (hS : DifferentiableOn ℂ T.symm T.target)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ Complex.equivRealProdCLM.symm ⁻¹' T.source ∩ strip)
    (hTm : MapsTo (holoMap T) K strip) {p : ℝ≥0∞} (hp' : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] (f : ℝ × ℝ → E),
      AEStronglyMeasurable f (volume.restrict strip) →
        eLpNorm (K.indicator (f ∘ holoMap T)) p (volume.restrict strip) ≤
          C * eLpNorm f p (volume.restrict strip) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  set e := Complex.equivRealProdCLM
  set Φ := holoMap T with hΦ
  set D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun x => e.toContinuousLinearMap.comp
    (((ContinuousLinearMap.toSpanSingleton ℂ (deriv T (e.symm x))).restrictScalars ℝ).comp
      e.symm.toContinuousLinearMap) with hD
  have hd : ∀ x ∈ K, HasFDerivWithinAt Φ (D x) K x := fun x hx => by
    have h : HasFDerivAt (T : ℂ → ℂ)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv T (e.symm x))).restrictScalars ℝ)
        (e.symm x) :=
      ((((hT _ (hKs hx).1).differentiableAt (T.open_source.mem_nhds (hKs hx).1))
        ).hasDerivAt.hasFDerivAt).restrictScalars ℝ
    exact ((e.hasFDerivAt.comp x (h.comp x e.symm.hasFDerivAt))).hasFDerivWithinAt
  have hdet : ∀ x, (D x).det = Complex.normSq (deriv T (e.symm x)) := fun x => by
    rw [← det_mul_complex]
    exact LinearMap.det_conj _ e.toLinearEquiv
  have hinj : InjOn Φ K := fun x hx y hy h =>
    e.symm.injective (T.injOn (hKs hx).1 (hKs hy).1 (e.injective h))
  have hne : ∀ x ∈ K, 0 < Complex.normSq (deriv T (e.symm x)) := fun x hx => by
    refine Complex.normSq_pos.2 fun h0 => ?_
    have hs := (hKs hx).1
    have h1 := ((hS _ (T.map_source hs)).differentiableAt
      (T.open_target.mem_nhds (T.map_source hs))).hasDerivAt.comp (e.symm x)
      (((hT _ hs).differentiableAt (T.open_source.mem_nhds hs)).hasDerivAt)
    have h2 := h1.unique ((hasDerivAt_id (e.symm x)).congr_of_eventuallyEq
      (eventually_of_mem (T.open_source.mem_nhds hs) fun z hz => T.left_inv hz))
    simp [h0] at h2
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ x ∈ K, m ≤ Complex.normSq (deriv T (e.symm x)) := by
    have hc : ContinuousOn (fun x => Complex.normSq (deriv T (e.symm x))) K :=
      Complex.continuous_normSq.comp_continuousOn
        ((hT.deriv T.open_source).continuousOn.comp e.symm.continuous.continuousOn
          fun x hx => (hKs hx).1)
    obtain ⟨m, hm, hm'⟩ := hK.exists_forall_le' hc hne
    exact ⟨m, hm, hm'⟩
  have hKm : MeasurableSet K := hK.measurableSet
  set ν := (volume : Measure (ℝ × ℝ)).restrict K
  set c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹ with hc
  have hm0 : ENNReal.ofReal m ≠ 0 := by simpa using hm
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 hm0
  have hΦm : AEMeasurable Φ ν := ContinuousOn.aemeasurable
    (fun x hx => (hd x hx).continuousWithinAt) hKm
  have hle : Measure.map Φ ν ≤ c • volume.restrict strip := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply_of_aemeasurable hΦm hA, Measure.smul_apply, smul_eq_mul]
    have h1 : ENNReal.ofReal m * ν (Φ ⁻¹' A) ≤
        (Measure.map Φ (ν.withDensity fun x => ENNReal.ofReal |(D x).det|)) A := by
      rw [Measure.map_apply_of_aemeasurable
        (hΦm.mono_ac (withDensity_absolutelyContinuous _ _)) hA,
        withDensity_apply' _ (Φ ⁻¹' A), ← setLIntegral_const]
      refine lintegral_mono_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_restrict_mem hKm] with x hx
      rw [hdet, abs_of_pos (hne x hx)]
      exact ENNReal.ofReal_le_ofReal (hmle x hx)
    rw [map_withDensity_abs_det_fderiv_eq_addHaar volume hKm.nullMeasurableSet hd hinj] at h1
    have h2 := h1.trans (Measure.restrict_mono hTm.image_subset le_rfl A)
    rw [hc]
    exact (ENNReal.mul_le_iff_le_inv hm0 ENNReal.ofReal_ne_top).1 h2
  set C := c ^ (1 / p).toReal with hC
  refine ⟨C.toNNReal, fun {E} _ f hf => ?_⟩
  have hf' : AEStronglyMeasurable f (Measure.map Φ ν) :=
    hf.mono_ac ((Measure.absolutelyContinuous_of_le hle).trans
      (Measure.smul_absolutelyContinuous (c := c)))
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hct),
    eLpNorm_indicator_eq_eLpNorm_restrict hKm,
    Measure.restrict_restrict_of_subset (hKs.trans inter_subset_right),
    ← eLpNorm_map_measure hf' hΦm]
  refine (eLpNorm_mono_measure f hle).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_top hp', smul_eq_mul]

/-- **The images of the test maps under the operator of a constant strip are dense.** -/
theorem exists_approx_constantStrip {J : ℝ → ℂ →L[ℝ] ℂ} (hJ : ContDiffOn ℝ ∞ J (Icc 0 1))
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, J s (J s z) = -z)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (J s 1).im) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) {g : ℝ × ℝ → ℂ} (hg : MemLp g p (volume.restrict strip)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w : ℝ × ℝ → ℂ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∀ t, (w (0, t)).re = 0 ∧ (w (1, t)).im = 0) ∧
      eLpNorm (fun x => fderiv ℝ w x (1, 0) + J x.1 (fderiv ℝ w x (0, 1)) - g x) p
        (volume.restrict strip) ≤ ENNReal.ofReal ε := by
  -- the structure in the frame
  set K₁ : ℝ → ℂ →L[ℝ] ℂ := fun s => ((frame s)⁻¹ • ContinuousLinearMap.id ℝ ℂ).comp
    ((J s).comp (frame s • ContinuousLinearMap.id ℝ ℂ)) with hK₁
  have hK₁a : ∀ s z, K₁ s z = (frame s)⁻¹ * J s (frame s * z) := fun s z => by simp [K₁]
  set K : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := fun x =>
    scalarEquiv.symm.toContinuousLinearMap.comp
      ((K₁ x.1).comp scalarEquiv.toContinuousLinearMap) with hKdef
  have hKa : ∀ x v, K x v 0 = (frame x.1)⁻¹ * J x.1 (frame x.1 * v 0) := fun x v => by
    simp [K, hK₁a, scalarEquiv_apply, scalarEquiv_symm_apply]
  have hKs : ContDiffOn ℝ ∞ K (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have hf : ContDiff ℝ ∞ fun s => frame s • ContinuousLinearMap.id ℝ ℂ :=
      contDiff_frame.smul contDiff_const
    have hfi : ContDiff ℝ ∞ fun s => (frame s)⁻¹ • ContinuousLinearMap.id ℝ ℂ :=
      (contDiff_frame.inv fun s => frame_ne_zero s).smul contDiff_const
    have h1 : ContDiffOn ℝ ∞ K₁ (Icc 0 1) :=
      hfi.contDiffOn.clm_comp (hJ.clm_comp hf.contDiffOn)
    exact (contDiffOn_const.clm_comp (h1.clm_comp contDiffOn_const)).comp contDiff_fst.contDiffOn
      fun x hx => hx.1
  have hKsq : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, K x (K x v) = -v := fun x hx v =>
    funext fun j => by
      rw [Subsingleton.elim j 0, Pi.neg_apply, hKa, hKa, ← mul_assoc (frame x.1),
        mul_inv_cancel₀ (frame_ne_zero _), one_mul, hsq x.1 hx.1]
      field_simp [frame_ne_zero]
  -- the area tames it
  set β : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp
      (ContinuousLinearMap.mul ℝ ℂ)).bilinearComp
      (Complex.conjCLE.toContinuousLinearMap.comp scalarEquiv.toContinuousLinearMap)
      scalarEquiv.toContinuousLinearMap
  have hβ : ∀ v w, β v w = (conj (v 0) * w 0).im := fun v w => rfl
  have hv0 : ∀ {v : Fin 1 → ℂ}, v ≠ 0 → v 0 ≠ 0 := fun hv h0 =>
    hv (funext fun j => by rw [Subsingleton.elim j 0]; exact h0)
  set φ : Fin 1 → ℝ := fun _ => -(Real.pi / 2)
  have hrot : ∀ s v w, β (TR.endRotation φ s v) (TR.endRotation φ s w) = β v w := fun s v w => by
    simp only [hβ, TR.endRotation_apply, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I]
    rw [show ∀ a b c e : ℂ, a * b * (c * e) = a * c * (b * e) from fun a b c e => by ring,
      ← Complex.exp_add]
    simp
  have hbij : Function.Bijective (TR.linOperator (F₀ := fun _ => CR.realSubspace 1)
      (F₁ := fun _ => CR.realSubspace 1) (p := p) K
      fun _ => CR.diagTerm (fun k _ => φ k) (0, 0)) := by
    refine TR.bijective_linOperator_of_turned (β := β) (T := 0) ?_ ?_ ?_ ?_ hKs hKsq ?_ hp hp'
      ?_ le_rfl (fun s _ t _ => rfl) fun s _ t _ => rfl
    · intro v w; simp [hβ]; ring
    · intro v w; simp [hβ]
    · intro v hv
      have hn := Complex.normSq_pos.2 (hv0 hv)
      rw [Complex.normSq_apply] at hn
      simp [hβ]
      linarith
    · intro v w hv hw
      rw [hrot]
      simp [hβ, hv 0, hw 0]
    · intro x hx v hv
      have hmul : (conj (v 0) * K x v 0).im =
          (conj (frame x.1 * v 0) * J x.1 (frame x.1 * v 0)).im := by
        rw [hKa, map_mul (starRingEnd ℂ), mul_comm (conj (frame x.1)), mul_assoc]
        congr 2
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, norm_frame]
        simp
      rw [hrot, hβ, hmul]
      exact area_structure_pos (hsq x.1 hx.1) (hpos x.1 hx.1)
        (mul_ne_zero (frame_ne_zero _) (hv0 hv))
    · intro k n h
      have h1 : ((2 * n + 1 : ℤ) : ℝ) * Real.pi = 0 := by
        simp only [φ] at h
        push_cast
        linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · have : 2 * n + 1 = 0 := Int.cast_eq_zero.1 h2
        omega
      · exact Real.pi_ne_zero h2
  -- the preimage and test maps near it
  set g' : ℝ × ℝ → Fin 1 → ℂ := fun x => scalarEquiv.symm ((frame x.1)⁻¹ * g x)
  have hg' : MemLp g' p (volume.restrict strip) := by
    refine MemLp.of_le_mul (c := 1) hg ?_ (Eventually.of_forall fun x => ?_)
    · exact scalarEquiv.symm.continuous.comp_aestronglyMeasurable
        (((contDiff_frame.continuous.comp continuous_fst).inv₀
          fun x => frame_ne_zero _).aestronglyMeasurable.mul hg.1)
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      simp [g', scalarEquiv_symm_apply, norm_frame]
  obtain ⟨ξ, hξ⟩ := hbij.2 hg'.toLp
  obtain ⟨a, ha, hlim⟩ := CR.exists_jets_tendsto hp' ξ
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖K x‖ ≤ C ∧ ‖CR.diagTerm (fun k _ => φ k) (0, 0)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hKs.continuousOn.comp (f := fun s : ℝ => (s, (0 : ℝ)))
        (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, trivial⟩)
    exact ⟨max C ‖CR.diagTerm (fun k _ => φ k) (0, 0)‖, fun x hx =>
      ⟨(show ‖K x‖ ≤ C from hC x.1 hx.1).trans (le_max_left _ _), le_max_right _ _⟩⟩
  have hae := TR.linOperator_ae_eq (p := p) hKs.continuousOn continuousOn_const ⟨C, hC⟩ ξ
  rw [hξ] at hae
  set B := CR.diagTerm (fun k _ => φ k) (0, 0)
  set μ := volume.restrict strip
  have hlim' : Tendsto (fun n => ENNReal.ofReal (1 + C + C) *
      eLpNorm ((fun x => (a n x, fderiv ℝ (a n) x (1, 0), fderiv ℝ (a n) x (0, 1))) -
        ⇑(CR.jet ξ)) p μ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + C + C)) hlim
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at h
  obtain ⟨n, hn⟩ := (hlim'.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hε))).exists
  set w : ℝ × ℝ → ℂ := fun x => frame x.1 * a n x 0 with hw
  have han : ContDiff ℝ ∞ fun x => a n x 0 := contDiff_pi.1 (ha n).1 0
  have hws : ContDiff ℝ ∞ w := (contDiff_frame.comp contDiff_fst).mul han
  refine ⟨w, hws, ?_, fun t => ?_, ?_⟩
  · exact ((ha n).2.1.comp_left (g := fun v : Fin 1 → ℂ => v 0) rfl).mul_left
  · simp [w, frame_zero, frame_one, ((ha n).2.2 t 0).1, ((ha n).2.2 t 0).2]
  refine le_trans ?_ hn
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ p
  filter_upwards [hae, hg'.coeFn_toLp, CR.ae_mem_strip] with x hx hgx hxs
  -- the product rule
  set s := x.1
  set z := a n x
  set ds := fderiv ℝ (a n) x (1, 0)
  set dt := fderiv ℝ (a n) x (0, 1)
  have hfr : HasDerivAt frame (frame s * (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)) s := by
    have h1 : HasDerivAt (fun s : ℝ => (Real.pi / 2) * (1 - s)) (-(Real.pi / 2)) s := by
      simpa using ((hasDerivAt_id s).const_sub 1).const_mul (Real.pi / 2)
    exact (h1.ofReal_comp.mul_const Complex.I).cexp
  have hdw : HasFDerivAt w (frame s • ((ContinuousLinearMap.proj 0).comp (fderiv ℝ (a n) x)) +
      z 0 • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (frame s * (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I))) x := by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt.comp x
      ((ha n).1.differentiable (by simp) x).hasFDerivAt)
    have h2 := hfr.hasFDerivAt.comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
    exact h2.mul h1
  rw [hdw.fderiv]
  set err : Fin 1 → ℂ := ds + K x dt + B z - g' x with herr
  have hlin : err = TR.linJet (K x) B ((z, ds, dt) - CR.jet ξ x) := by
    rw [map_sub, TR.linJet_apply, TR.linJet_apply, herr]
    exact congrArg (fun r => ds + K x dt + B z - r) (hgx.symm.trans hx)
  have hzero : ‖err 0‖ ≤ ‖err‖ := norm_le_pi_norm err 0
  calc _ = ‖frame s * err 0‖ := by
        have hJl : ∀ a, J s (frame s * a) = frame s * ((frame s)⁻¹ * J s (frame s * a)) := fun a =>
          by field_simp [frame_ne_zero]
        congr 1
        simp only [err, add_apply, Pi.add_apply, Pi.sub_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', one_smul, zero_smul,
          mul_zero, add_zero, hKa, B, CR.diagTerm_apply, φ, g', scalarEquiv_symm_apply, s]
        rw [hJl]
        field_simp [frame_ne_zero]
        ring
    _ ≤ ‖err‖ := by rw [norm_mul, norm_frame, one_mul]; exact hzero
    _ ≤ _ := by
        rw [hlin]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        refine mul_le_mul_of_nonneg_right ((TR.norm_linJet_le _ _).trans ?_) (norm_nonneg _)
        linarith [(hC x hxs).1, (hC x hxs).2]

end BorderedFloer.Strips
