/-
A point is removable for weak partial derivatives of continuous maps and for holomorphic discs.
-/
import Canon.Lemmas.EmbeddedContact.Regularity.WeakSolution
import Canon.Lemmas.FloerAnalysis.LP.LineRemovable

/-!
# Removing a point

A continuous map of an open part of the plane that is continuously differentiable off the origin has
its derivatives as weak derivatives, if they are integrable near the origin. So a continuous disc of
finite energy that is holomorphic off the origin is holomorphic.

## Main results

* `EmbeddedContact.hasWeakPartial_of_diff_zero`: removal of a point for weak derivatives.
* `EmbeddedContact.contDiffOn_of_diff_zero`: removal of a point for holomorphic discs.
-/

open Complex MeasureTheory Set Filter Topology
open FloerAnalysis
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem zero_compl_mem_ae : ({0}ᶜ : Set (ℝ × ℝ)) ∈ ae volume := by
  rw [compl_mem_ae_iff, Measure.volume_eq_prod]
  exact measure_singleton 0

/-- **A point is removable** for the weak derivatives of a continuous map. -/
theorem hasWeakPartial_of_diff_zero {U : Set (ℝ × ℝ)} (hU : IsOpen U) {v : ℝ × ℝ} {f : ℝ × ℝ → V}
    (hf : ContinuousOn f U) (hf' : ContDiffOn ℝ 1 f (U \ {0}))
    (hg : LocallyIntegrableOn (fun x => fderiv ℝ f x v) U) :
    HasWeakPartial U v f fun x => fderiv ℝ f x v := by
  intro w hw hc hs
  rw [hU.interior_eq] at hs
  obtain ⟨L, hL, hwL, hLU⟩ := exists_compact_between hc hU hs
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    𝓘(ℝ, ℝ × ℝ) (isClosed_tsupport w) hwL
  have hχ : ContDiff ℝ ∞ (χ : ℝ × ℝ → ℝ) := contMDiff_iff_contDiff.1 χ.contMDiff
  have hχL : tsupport χ ⊆ L :=
    closure_minimal (fun x hx => by_contra fun h => hx (hχ0 x h)) hL.isClosed
  set F := fun x => χ x • f x
  have hFχ : tsupport F ⊆ tsupport χ := tsupport_smul_subset_left _ _
  have hF : Continuous F := continuous_of_tsupport fun x hx => hχ.continuous.continuousAt.smul
    (hf.continuousAt (hU.mem_nhds (hLU (hχL (hFχ hx)))))
  have hd : ∀ x ∈ U \ {0}, ContDiffAt ℝ 1 f x := fun x hx =>
    hf'.contDiffAt ((hU.sdiff isClosed_singleton).mem_nhds hx)
  have hF' : ∀ x ≠ 0, ContDiffAt ℝ 1 F x := fun x hx => by
    by_cases h : x ∈ tsupport F
    · exact (hχ.contDiffAt.of_le (by simp)).smul (hd x ⟨hLU (hχL (hFχ h)), hx⟩)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 h)
  have hG : LocallyIntegrable fun x => fderiv ℝ F x v := by
    have h1 : Integrable fun x => χ x • fderiv ℝ f x v :=
      (integrableOn_iff_integrable_of_support_subset fun x hx => hχL (subset_tsupport _
        (left_ne_zero_of_smul hx))).1 ((hg.integrableOn_compact_subset hLU hL).continuousOn_smul
          hχ.continuous.continuousOn hL)
    have h2 : tsupport (fun x => fderiv ℝ χ x v • f x) ⊆ tsupport χ :=
      (tsupport_smul_subset_left _ _).trans (tsupport_fderiv_apply_subset ℝ v)
    have h3 : Integrable fun x => fderiv ℝ χ x v • f x := by
      refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun x hx => ?_)
        (hL.of_isClosed_subset (isClosed_tsupport _) (h2.trans hχL))
      exact ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.smul
        (hf.continuousAt (hU.mem_nhds (hLU (hχL (h2 hx)))))
    refine ((h1.add h3).congr ?_).locallyIntegrable
    filter_upwards [zero_compl_mem_ae] with x hx
    by_cases h : x ∈ tsupport χ
    · have h4 : HasFDerivAt F _ x := (hχ.differentiable (by simp) x).hasFDerivAt.smul
        ((hd x ⟨hLU (hχL h), hx⟩).differentiableAt one_ne_zero).hasFDerivAt
      rw [h4.fderiv]
      simp
    · rw [fderiv_of_notMem_tsupport ℝ fun h' => h (hFχ h')]
      simp [image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h]
  obtain ⟨h1, h2, h3⟩ := LP.hasWeakPartial_univ_of_continuous hF hG
    (hasWeakPartial_fderiv fun x hx => (hF' x fun h => by
      simpa [h] using interior_subset hx).contDiffWithinAt)
    (hasWeakPartial_fderiv fun x hx => (hF' x fun h => by
      simpa [h] using interior_subset hx).contDiffWithinAt) w hw hc (by simp)
  have h4 : ∀ x ∈ tsupport w, F =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 x hx] with y hy
    simp [F, hy]
  have h5 : ∀ x, w x • fderiv ℝ F x v = w x • fderiv ℝ f x v := fun x => by
    by_cases h : x ∈ tsupport w
    · rw [(h4 x h).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport h]
  have h6 : ∀ x, fderiv ℝ w x v • F x = fderiv ℝ w x v • f x := fun x => by
    by_cases h : x ∈ tsupport w
    · rw [(h4 x h).eq_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ h]
  simp only [h5, h6] at h1 h2 h3
  refine ⟨h1.mono_set (subset_univ U), h2.mono_set (subset_univ U), ?_⟩
  rw [setIntegral_univ, setIntegral_univ] at h3
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_, h3]
  · simp [fderiv_of_notMem_tsupport ℝ fun h => hx (hs h)]
  · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]

/-- **Removable singularities** of continuous holomorphic discs of finite energy. -/
theorem contDiffOn_of_diff_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Set E} {J : E → E →L[ℝ] E} {D : Set ℂ} {φ : ℂ → E} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ∞ J W) (hJ' : ∀ p ∈ W, ∀ v, J p (J p v) = -v) (hD : IsOpen D)
    (hφ : ContinuousOn φ D) (hφW : MapsTo φ D W) (hs : ContDiffOn ℝ ∞ φ (D \ {0}))
    (he : ∀ ζ ∈ D \ {0}, fderiv ℝ φ ζ I = J (φ ζ) (fderiv ℝ φ ζ 1))
    (hi : IntegrableOn (fun ζ => ‖fderiv ℝ φ ζ‖ ^ 2) D) :
    ContDiffOn ℝ ∞ φ D ∧ ∀ ζ ∈ D, fderiv ℝ φ ζ I = J (φ ζ) (fderiv ℝ φ ζ 1) := by
  borelize E
  have hmp : MeasurePreserving equivRealProdCLM.symm (volume : Measure (ℝ × ℝ)) volume :=
    volume_preserving_equiv_real_prod.symm
  set e := equivRealProdCLM
  set u : ℝ × ℝ → E := fun x => φ (e.symm x)
  have hu : ∀ x v, fderiv ℝ u x v = fderiv ℝ φ (e.symm x) (e.symm v) := fun x v =>
    DFunLike.congr_fun (e.symm.comp_right_fderiv (f := φ) (x := x)) v
  have e1 : e.symm (1, 0) = 1 := by simp [e, equivRealProdCLM_symm_apply]
  have e2 : e.symm (0, 1) = I := by simp [e, equivRealProdCLM_symm_apply]
  have hm : ∀ v, MemLp (fun x => fderiv ℝ u x v) 2 (volume.restrict (e.symm ⁻¹' D)) := fun v => by
    have h1 : MemLp (fun ζ => fderiv ℝ φ ζ (e.symm v)) 2 (volume.restrict D) := by
      have h2 := (measurable_fderiv_apply_const ℝ φ (e.symm v)).aestronglyMeasurable
        (μ := volume.restrict D)
      refine (memLp_two_iff_integrable_sq_norm h2).2 ((hi.mul_const (‖e.symm v‖ ^ 2)).mono'
        (h2.norm.pow 2) (.of_forall fun ζ => ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      gcongr
      exact ContinuousLinearMap.le_opNorm _ _
    simp only [hu]
    exact h1.comp_measurePreserving (hmp.restrict_preimage hD.measurableSet)
  have hU : IsOpen (e.symm ⁻¹' D) := hD.preimage e.symm.continuous
  have huc : ContinuousOn u (e.symm ⁻¹' D) := hφ.comp e.symm.continuous.continuousOn fun x hx => hx
  have hus : ContDiffOn ℝ ∞ u (e.symm ⁻¹' D \ {0}) :=
    hs.comp e.symm.contDiff.contDiffOn fun x hx => ⟨hx.1, by simpa using hx.2⟩
  have hw : ∀ v, HasWeakPartial (e.symm ⁻¹' D) v u fun x => fderiv ℝ u x v := fun v => by
    refine hasWeakPartial_of_diff_zero hU huc (hus.of_le (by simp))
      ((locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hK hKc => ?_)
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    exact ((hm v).mono_measure (Measure.restrict_mono hK le_rfl)).integrable one_le_two
  have key : IsWeakSolution (e.symm ⁻¹' D) (Prod.snd ⁻¹' W) (fun q => J q.2) 0 u
      (fun x => fderiv ℝ u x (1, 0)) fun x => fderiv ℝ u x (0, 1) :=
    { isOpen_source := hU
      isOpen := hW.preimage continuous_snd
      contDiffOn_left := hJ.comp contDiff_snd.contDiffOn fun x hx => hx
      contDiffOn_right := contDiffOn_const
      elliptic := fun x hx => ⟨0, 1, one_pos, fun v => by simp [hJ' _ hx]⟩
      continuousOn := huc
      mem := fun x hx => hφW hx
      memLp_left := fun K hK _ => (hm _).mono_measure (Measure.restrict_mono hK le_rfl)
      memLp_right := fun K hK _ => (hm _).mono_measure (Measure.restrict_mono hK le_rfl)
      weak_left := hw _
      weak_right := hw _
      ae_eq := by
        filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae zero_compl_mem_ae]
          with x hx hx0
        rw [hu, hu, e1, e2, he (e.symm x) ⟨hx, by simpa using hx0⟩]
        simp [u, hJ' _ (hφW hx)] }
  obtain ⟨h1, h2⟩ := key.contDiffOn
  refine ⟨?_, fun ζ hζ => ?_⟩
  · simpa [u, Function.comp_def] using h1.comp e.contDiff.contDiffOn fun ζ (hζ : ζ ∈ D) => by
      simpa using hζ
  · have h3 := h2 (e ζ) (by simpa using hζ)
    simp only [hu, e1, e2, e.symm_apply_apply, u, Pi.zero_apply] at h3
    rw [eq_neg_of_add_eq_zero_left h3, map_neg, hJ' _ (hφW hζ), neg_neg]

end EmbeddedContact
