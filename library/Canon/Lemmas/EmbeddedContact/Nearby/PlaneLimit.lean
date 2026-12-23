/-
Nearly holomorphic equations in the plane: solutions with continuous derivatives, and limits.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.DerivativeBound

/-!
# Solutions with continuous derivatives

Let `F` be a function on an open set of the plane that has continuous partial derivatives and solves
`∂F / ∂s + i ∂F / ∂t = H (z, F, ∂F / ∂s, ∂F / ∂t)`, where the slope of `H` in the derivatives is
small.  Then `F` is smooth.  Such functions arise as limits.

## Main results

* `FloerAnalysis.exists_forall_contDiffOn_of_dbar_eq`: these solutions are smooth.
* `FloerAnalysis.contDiffOn_of_tendstoLocallyUniformlyOn_discJet`: limits of functions that converge
  with their partial derivatives.
-/

open Complex MeasureTheory Metric Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- **Solutions of nearly holomorphic equations with continuous derivatives are smooth.** -/
theorem exists_forall_contDiffOn_of_dbar_eq : ∃ ε₀ > 0, ∀ {U : Set ℂ} {K ε : ℝ}
    {H : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ}, IsOpen U → IsSmallTerm (equivRealProdCLM.symm ⁻¹' U) K ε H →
      ε ≤ ε₀ → ∀ {F : ℂ → ℂ}, ContDiffOn ℝ 1 F U → (∀ z ∈ U,
        fderiv ℝ F z 1 + I * fderiv ℝ F z I = H (equivRealProdCLM z, discJet F z)) →
          ContDiffOn ℝ ∞ F U := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_forall_contDiffOn_ae_eq
  refine ⟨ε₀, hε₀, fun {U K ε H} hU hH hε {F} hF he => ?_⟩
  set e := equivRealProdCLM
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  set u := F ∘ e.symm
  have hu : ContDiffOn ℝ 1 u (e.symm ⁻¹' U) := hF.comp e.symm.contDiff.contDiffOn fun z hz => hz
  have h1 (z w : ℝ × ℝ) : fderiv ℝ u z w = fderiv ℝ F (e.symm z) (e.symm w) :=
    DFunLike.congr_fun (e.symm.comp_right_fderiv (f := F) (x := z)) w
  have h2 : e.symm (1, 0) = 1 := by simp [e, equivRealProdCLM_symm_apply]
  have h3 : e.symm (0, 1) = I := by simp [e, equivRealProdCLM_symm_apply]
  have h4 (w : ℝ × ℝ) : ContinuousOn (fun z => fderiv ℝ u z w) (e.symm ⁻¹' U) :=
    (hu.continuousOn_fderiv_of_isOpen hU' le_rfl).clm_apply continuousOn_const
  have h5 {G : ℝ × ℝ → ℂ} (hG : ContinuousOn G (e.symm ⁻¹' U)) {Q : Set (ℝ × ℝ)}
      (hQ : Q ⊆ e.symm ⁻¹' U) (hQc : IsCompact Q) : MemLp G 2 (volume.restrict Q) := by
    have := isFiniteMeasure_restrict.2 (hQc.measure_lt_top (μ := volume)).ne
    obtain ⟨C, hC⟩ := hQc.exists_bound_of_continuousOn (hG.mono hQ)
    exact .of_bound ((hG.mono hQ).aestronglyMeasurable hQc.measurableSet) C
      ((ae_restrict_iff' hQc.measurableSet).2 (.of_forall hC))
  obtain ⟨g, hg, hug, -⟩ := h hU' hH.contDiffOn
    (fun x hx => ⟨fun P => (hH.slope_le x hx P).trans (by gcongr), hH.fderiv_le x hx⟩)
    (fun Q hQ hQc => ⟨h5 hu.continuousOn hQ hQc, h5 (h4 (1, 0)) hQ hQc, h5 (h4 (0, 1)) hQ hQc⟩)
    (hasWeakPartial_fderiv (hu.mono interior_subset))
    (hasWeakPartial_fderiv (hu.mono interior_subset))
    ((ae_restrict_iff' hU'.measurableSet).2 (.of_forall fun z hz => by
      have := he _ hz
      rw [ContinuousLinearEquiv.apply_symm_apply] at this
      simp only [h1, h2, h3]
      exact this))
  have h6 : EqOn u g (e.symm ⁻¹' U) :=
    Measure.eqOn_open_of_ae_eq hug hU' hu.continuousOn hg.continuousOn
  have h7 : MapsTo e U (e.symm ⁻¹' U) := fun z hz => by
    rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
  refine (hg.comp e.contDiff.contDiffOn h7).congr fun z hz => ?_
  rw [Function.comp_apply, ← h6 (h7 hz)]
  exact (congrArg F (e.symm_apply_apply z)).symm

/-- **Limits with their derivatives**: if the functions and their partial derivatives converge
locally uniformly, the limits are the partial derivatives of the limit. -/
theorem contDiffOn_of_tendstoLocallyUniformlyOn_discJet {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ → ℂ} {J : ℂ → ℂ × ℂ × ℂ} (hF : ∀ n, ContDiffOn ℝ 1 (F n) U)
    (h : TendstoLocallyUniformlyOn (fun n => discJet (F n)) J atTop U) :
    ContDiffOn ℝ 1 (fun z => (J z).1) U ∧ EqOn (discJet fun z => (J z).1) J U := by
  set L : ℂ × ℂ × ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRightL ℝ ℂ ℂ reCLM).comp
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))) +
    (ContinuousLinearMap.smulRightL ℝ ℂ ℂ imCLM).comp
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ)))
  have hL (q : ℂ × ℂ × ℂ) (w : ℂ) : L q w = w.re • q.2.1 + w.im • q.2.2 := by
    simp [L]
  have h1 (n : ℕ) (z : ℂ) : fderiv ℝ (F n) z = L (discJet (F n) z) := by
    ext w
    rw [hL, discJet, ← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  have h2 (z : ℂ) (hz : z ∈ U) : HasFDerivAt (fun z => (J z).1) (L (J z)) z := by
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn hU
      (L.uniformContinuous.comp_tendstoLocallyUniformlyOn h) (f := F) (fun n z hz => ?_)
      (fun z hz => (h.tendsto_at hz).fst_nhds) hz
    have := (((hF n).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    rwa [h1] at this
  have h3 : ContinuousOn J U := h.continuousOn (.of_forall fun n =>
    (hF n).continuousOn.prodMk
      ((((hF n).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).prodMk
        (((hF n).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)))
  constructor
  · have h4 := contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0) (f := fun z => (J z).1) hU
    rw [zero_add] at h4
    refine h4.2 ⟨fun z hz => (h2 z hz).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 ((L.continuous.comp_continuousOn h3).congr fun z hz => (h2 z hz).fderiv)⟩
  · intro z hz
    rw [discJet, (h2 z hz).fderiv, hL, hL]
    simp

end FloerAnalysis
