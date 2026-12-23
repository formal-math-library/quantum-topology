/-
Functionals that annihilate the linearised equation away from a point vanish.
-/
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Vanishing of the cokernel away from a point

A functional on `L^p` of the strip, `p ≥ 2` finite, that annihilates `ξ_s + a ξ_t + B ξ` for the
`C¹` maps `ξ` with compact support in the open strip without one point, and the continuous maps with
compact support in a part of it, is zero.

## Main result

* `FloerAnalysis.GenericCurves.eq_zero_of_punctured_cokernel`
-/

open MeasureTheory Set Filter Metric HeegaardFloer
open scoped ENNReal NNReal Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A functional on `L^p` of the strip that kills the continuous maps with compact support in the
open strip without one point is zero. -/
theorem eq_zero_of_punctured_tests (hp' : p ≠ ∞) [FiniteDimensional ℝ E] {q₀ : ℝ × ℝ}
    {l : Lp E p (volume.restrict strip) →L[ℝ] ℝ}
    (h : ∀ f : ℝ × ℝ → E, Continuous f → HasCompactSupport f → tsupport f ⊆ openStrip \ {q₀} →
      ∀ hf : MemLp f p (volume.restrict strip), l (hf.toLp f) = 0) : l = 0 := by
  refine eq_zero_of_openStrip_tests hp' fun g hg hgc hgs hgm => ?_
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  obtain ⟨δ, hδ, hδg⟩ := hgm.eLpNorm_indicator_le Fact.out hp' (ε := ε / (‖l‖ + 1)) (by positivity)
  obtain ⟨U, hU, hUo, hUδ⟩ := ({q₀} : Set (ℝ × ℝ)).exists_isOpen_lt_of_lt (μ := volume)
    (ENNReal.ofReal δ) (by simpa using hδ)
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds (hU (mem_singleton q₀)))
  let β : ContDiffBump q₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hβ1 : ∀ᶠ q in 𝓝 q₀, β q = 1 := Filter.eventually_of_mem (closedBall_mem_nhds q₀ β.rIn_pos)
    fun q hq => β.one_of_mem_closedBall hq
  have hβU : ∀ q ∉ U, β q = 0 := fun q hq => β.zero_of_le_dist (not_lt.1 fun h =>
    hq (hrU (mem_closedBall.2 h.le)))
  have hmem : ∀ {f : ℝ × ℝ → E}, Continuous f → HasCompactSupport f →
      MemLp f p (volume.restrict strip) := fun hf hfc =>
    (hf.memLp_of_hasCompactSupport hfc).restrict _
  have hc₁ : Continuous fun q => (1 - β q) • g q := (continuous_const.sub β.continuous).smul hg
  have hc₂ : Continuous fun q => β q • g q := β.continuous.smul hg
  have h₁ := h (fun q => (1 - β q) • g q) hc₁ hgc.smul_left (fun q hq => ⟨hgs
    (tsupport_smul_subset_right _ _ hq), fun hqq => ?_⟩) (hmem hc₁ hgc.smul_left)
  · have hsum : hgm.toLp g = (hmem hc₁ hgc.smul_left).toLp _ + (hmem hc₂ hgc.smul_left).toLp _ := by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (.of_forall fun q => by simp [← add_smul])
    have hle : ‖(hmem hc₂ hgc.smul_left).toLp _‖ ≤ ε / (‖l‖ + 1) := by
      rw [Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (eLpNorm_mono fun q => ?_)
        (hδg U hUo.measurableSet ((Measure.restrict_apply_le _ _).trans hUδ.le)))
      by_cases hq : q ∈ U
      · rw [indicator_of_mem hq, norm_smul, Real.norm_of_nonneg β.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) β.le_one
      · rw [hβU q hq, zero_smul, norm_zero]
        exact norm_nonneg _
    rw [hsum, map_add, h₁, zero_add]
    calc ‖l ((hmem hc₂ hgc.smul_left).toLp _)‖ ≤ ‖l‖ * (ε / (‖l‖ + 1)) :=
          (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg l))
      _ ≤ (‖l‖ + 1) * (ε / (‖l‖ + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by field_simp
  · obtain rfl : q = q₀ := hqq
    exact notMem_tsupport_iff_eventuallyEq.2 (hβ1.mono fun q hq => by simp [hq]) hq

/-- A functional on `L^p` of the strip that annihilates `σ_s + a σ_t + B σ` for the compactly
supported `C¹` maps of the open strip without one point, and the continuous maps with compact
support near the lower end, is zero. -/
theorem eq_zero_of_punctured_cokernel [FiniteDimensional ℝ E] (hp : 2 ≤ p) (hp' : p ≠ ∞)
    {a B : ℝ × ℝ → E →L[ℝ] E} (ha : ContDiffOn ℝ 1 a openStrip)
    (ha2 : ∀ z ∈ openStrip, ∀ x, a z (a z x) = -x) (hB : ContinuousOn B openStrip) {q₀ : ℝ × ℝ}
    {l : Lp E p (volume.restrict strip) →L[ℝ] ℝ}
    (hker : ∀ σ : ℝ × ℝ → E, ContDiff ℝ 1 σ → HasCompactSupport σ → tsupport σ ⊆ openStrip \ {q₀} →
      ∀ h : MemLp (fun z => fderiv ℝ σ z (1, 0) + a z (fderiv ℝ σ z (0, 1)) + B z (σ z)) p
          (volume.restrict strip), l (h.toLp _) = 0) {T : ℝ}
    (hT : ∀ f : ℝ × ℝ → E, Continuous f → HasCompactSupport f →
      tsupport f ⊆ openStrip ∩ {q | q.2 < T} →
      ∀ hm : MemLp f p (volume.restrict strip), l (hm.toLp f) = 0) : l = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = p := ⟨_, ENNReal.coe_toNNReal hp'⟩
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM with he
  set Ω : Set ℂ := e ⁻¹' (openStrip \ {q₀}) with hΩdef
  have hO : IsOpen (openStrip \ {q₀} : Set (ℝ × ℝ)) := isOpen_openStrip.sdiff isClosed_singleton
  have hΩ : IsOpen Ω := hO.preimage e.continuous
  have hconn : IsPreconnected Ω := by
    have h1 : Ω = e ⁻¹' openStrip \ {e.symm q₀} := by
      ext z
      simp [hΩdef, e.eq_symm_apply]
    rw [h1]
    exact SurfaceHomogeneous.isPreconnected_diff_singleton (isOpen_openStrip.preimage e.continuous)
      (e.toHomeomorph.isPreconnected_preimage.2 isPreconnected_openStrip) _
  have hmp : MeasurePreserving e.symm (volume : Measure (ℝ × ℝ)) volume :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have hmem : ∀ f : continuousTests E Ω, MemLp (fun z => (f : ℂ → E) (e.symm z)) r
      (volume.restrict strip) := fun f =>
    ((f.2.1.memLp_of_hasCompactSupport f.2.2.1).comp_measurePreserving hmp).restrict _
  let l' : continuousTests E Ω →ₗ[ℝ] ℝ :=
    { toFun := fun f => l ((hmem f).toLp _)
      map_add' := fun f g => by rw [← map_add, ← MemLp.toLp_add]; rfl
      map_smul' := fun c f => by rw [RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]; rfl }
  have hl' : ∀ f, |l' f| ≤ ‖l‖ * (eLpNorm (f : ℂ → E) r volume).toReal := fun f => by
    refine (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_mono (f.2.1.memLp_of_hasCompactSupport f.2.2.1).2.ne ?_
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (le_of_eq (eLpNorm_comp_measurePreserving f.2.1.aestronglyMeasurable hmp))
  have hsupp : ∀ {f : ℂ → E} {D : Set (ℝ × ℝ)}, tsupport f ⊆ e ⁻¹' D →
      tsupport (fun q => f (e.symm q)) ⊆ D := fun {f D} hf q hq => by
    have h1 : e.symm q ∈ tsupport f := closure_minimal (t := e.symm ⁻¹' tsupport f)
      (fun y hy => subset_tsupport f hy) ((isClosed_tsupport f).preimage e.symm.continuous) hq
    simpa using hf h1
  have hzero : l' = 0 := by
    refine eq_zero_on_continuousTests (a := fun z => a (e z)) (B := fun z => B (e z)) hΩ hconn
      (ha.comp e.contDiff.contDiffOn fun z hz => hz.1) (fun z hz => ha2 _ hz.1)
      (hB.comp e.continuous.continuousOn fun z hz => hz.1) (by exact_mod_cast hp) (norm_nonneg l)
      hl' (fun σ hσ hσc hσs f hf => ?_) ?_
    · set σ' : ℝ × ℝ → E := fun z => σ (e.symm z) with hσ'
      have hd : ∀ z v, fderiv ℝ σ' z v = fderiv ℝ σ (e.symm z) (e.symm v) := fun z v => by
        have h : HasFDerivAt σ' ((fderiv ℝ σ (e.symm z)).comp (e.symm : ℝ × ℝ →L[ℝ] ℂ)) z :=
          ((hσ.differentiable one_ne_zero) _).hasFDerivAt.comp z e.symm.hasFDerivAt
        simp [h.fderiv]
      have hfe : (fun z => (f : ℂ → E) (e.symm z)) = fun z => fderiv ℝ σ' z (1, 0) +
          a z (fderiv ℝ σ' z (0, 1)) + B z (σ' z) := funext fun z => by
        have h1 : e.symm ((1, 0) : ℝ × ℝ) = 1 := by
          simp [he, Complex.equivRealProdCLM_symm_apply]
        have h2 : e.symm ((0, 1) : ℝ × ℝ) = Complex.I := by
          simp [he, Complex.equivRealProdCLM_symm_apply]
        rw [hd, hd, h1, h2, hf]
        simp [hσ']
      change l ((hmem f).toLp _) = 0
      rw [MemLp.toLp_congr (hmem f) (hfe ▸ hmem f) (Eventually.of_forall fun z => congrFun hfe z)]
      exact hker σ' (hσ.comp e.symm.contDiff) (hσc.comp_homeomorph e.symm.toHomeomorph)
        (hsupp hσs) _
    · have hU : IsOpen (openStrip ∩ {q : ℝ × ℝ | q.2 < min T q₀.2}) :=
        isOpen_openStrip.inter (isOpen_Iio.preimage continuous_snd)
      refine ⟨e ⁻¹' (openStrip ∩ {q | q.2 < min T q₀.2}), hU.preimage e.continuous,
        ⟨e.symm (1 / 2, min T q₀.2 - 1), ?_⟩, fun z hz => ⟨hz.1, fun h => ?_⟩,
        fun z hz v => ⟨fun _ => v, continuousAt_const, rfl, fun W hW => ?_⟩⟩
      · rw [mem_preimage, e.apply_symm_apply]
        exact ⟨⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩,
          show min T q₀.2 - 1 < min T q₀.2 from sub_one_lt _⟩
      · have h1 : (e z).2 < min T q₀.2 := hz.2
        rw [mem_singleton_iff.1 h] at h1
        exact (h1.trans_le (min_le_right _ _)).false
      · obtain ⟨δ, hδ, hδW⟩ := nhds_basis_closedBall.mem_iff.1
          (inter_mem hW ((hU.preimage e.continuous).mem_nhds hz))
        let β : ContDiffBump z := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
        have hβ : tsupport (fun y => β y • v) ⊆ closedBall z δ :=
          (tsupport_smul_subset_left _ _).trans β.tsupport_eq.le
        refine ⟨β, fun y => β.nonneg, ?_, β.continuous.smul continuous_const,
          β.hasCompactSupport.smul_right, hβ.trans (hδW.trans inter_subset_left), fun f hf => ?_⟩
        · rw [β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)]
          exact one_pos
        · refine hT _ (f.2.1.comp e.symm.continuous) (f.2.2.1.comp_homeomorph e.symm.toHomeomorph)
            (hsupp ?_) _
          rw [hf]
          exact (hβ.trans (hδW.trans inter_subset_right)).trans
            (preimage_mono (inter_subset_inter_right _
              fun q (hq : q.2 < min T q₀.2) => hq.trans_le (min_le_left _ _)))
  refine eq_zero_of_punctured_tests hp' (q₀ := q₀) fun g hg hgc hgs hgm => ?_
  have hmemg : (fun y => g (e y)) ∈ continuousTests E Ω :=
    ⟨hg.comp e.continuous, hgc.comp_homeomorph e.toHomeomorph,
      (closure_minimal (t := e ⁻¹' tsupport g) (fun y hy => subset_tsupport g hy)
        ((isClosed_tsupport g).preimage e.continuous)).trans (preimage_mono hgs)⟩
  have h := LinearMap.congr_fun hzero ⟨_, hmemg⟩
  rw [MemLp.toLp_congr hgm (hmem ⟨_, hmemg⟩) (Eventually.of_forall fun z => by simp)]
  exact h

end FloerAnalysis.GenericCurves
