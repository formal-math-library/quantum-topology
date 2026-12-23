/-
Local frames of the contact planes along a map of a surface, and the coordinates of a section.
-/
import Canon.Lemmas.EmbeddedContact.ZeroCount.Compare

/-!
# Frames of the contact planes along a map

Near each point a smooth map of a surface to a contact manifold has a smooth frame of the contact
planes along it.  In a frame the smooth sections correspond to the smooth complex functions, and a
zero of a section has the sign of the zero of its function.

## Main results

* `EmbeddedContact.exists_frame`: a frame exists.
* `EmbeddedContact.exists_coordinates`: a smooth section has smooth coordinates.
* `EmbeddedContact.zeroSign_frameSection`: the sign of a zero in coordinates.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Module

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
  {f : D → M} {s s' : D → EuclideanSpace ℝ (Fin 3)} {z₀ : D}

variable (α) in
/-- The coordinates of a vector `w` in the frame `v, v'` of the plane `ker α`, up to the factor
`dα(v, v')`. -/
def contactFrameMap (x : M) (v v' : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (-GaugeAnalysis.curvatureAt α x v') +
    (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).comp (GaugeAnalysis.curvatureAt α x v)

/-- The section with coordinates `X` in the frame `v, v'`. -/
def frameSection (v v' : D → EuclideanSpace ℝ (Fin 3)) (X : D → ℂ) (z : D) :
    EuclideanSpace ℝ (Fin 3) :=
  (X z).re • v z + (X z).im • v' z

variable {v v' : D → EuclideanSpace ℝ (Fin 3)} {X : D → ℂ}

/-- A section with smooth coordinates in a smooth frame is smooth. -/
theorem isSmoothSectionAt_frameSection (hv : IsSmoothSectionAt f v z₀)
    (hv' : IsSmoothSectionAt f v' z₀) (hX : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ X z₀) :
    IsSmoothSectionAt f (frameSection v v' X) z₀ := by
  have hy := mem_extChartAt_source (I := 𝓡 3) (f z₀)
  rw [isSmoothSectionAt_iff hy] at hv hv' ⊢
  refine ⟨hv.1, ?_⟩
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => (X z).re) z₀ :=
    Complex.reCLM.contDiff.contDiffAt.contMDiffAt.comp z₀ hX
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => (X z).im) z₀ :=
    Complex.imCLM.contDiff.contDiffAt.contMDiffAt.comp z₀ hX
  refine ((h1.smul hv.2).add (h2.smul hv'.2)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  simp only [frameSection, map_add, map_smul]
  rfl

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace D] [ChartedSpace ℂ D] in
/-- A section in a frame of `ker α` has values in `ker α`. -/
theorem formAt_frameSection (hv : GaugeAnalysis.formAt α (f z₀) (v z₀) = 0)
    (hv' : GaugeAnalysis.formAt α (f z₀) (v' z₀) = 0) :
    GaugeAnalysis.formAt α (f z₀) (frameSection v v' X z₀) = 0 := by
  rw [frameSection, map_add, map_smul, map_smul, hv, hv', smul_zero, smul_zero, add_zero]

omit [TopologicalSpace D] [ChartedSpace ℂ D] in
/-- The coordinates of a section in a frame. -/
theorem frameMap_frameSection (hα : Manifold3.IsContactForm o α) (z : D) :
    contactFrameMap α (f z) (v z) (v' z) (frameSection v v' X z) =
      GaugeAnalysis.curvatureAt α (f z) (v z) (v' z) • X z := by
  have h := GaugeAnalysis.isContactPair hα (f z)
  refine Complex.ext ?_ ?_
  · simp [contactFrameMap, frameSection, h.self, h.skew (v' z) (v z), mul_comm]
  · simp [contactFrameMap, frameSection, h.self, mul_comm]

/-- A vector of the contact plane is determined by its coordinates in a frame. -/
theorem smul_eq_frame (hα : Manifold3.IsContactForm o α) {x : M} {v v' w : EuclideanSpace ℝ (Fin 3)}
    (hv : GaugeAnalysis.formAt α x v = 0) (hv' : GaugeAnalysis.formAt α x v' = 0)
    (hw : GaugeAnalysis.formAt α x w = 0) (hne : v ≠ 0) :
    GaugeAnalysis.curvatureAt α x v v' • w =
      (contactFrameMap α x v v' w).re • v + (contactFrameMap α x v v' w).im • v' := by
  have h := GaugeAnalysis.isContactPair hα x
  obtain ⟨e, -, hve, hdec⟩ := h.exists_dual finrank_euclideanSpace_fin hv hne
  have hev : GaugeAnalysis.curvatureAt α x e v = -1 := by rw [h.skew, hve]
  obtain ⟨p, q, rfl⟩ : ∃ p q : ℝ, w = p • v + q • e := ⟨_, _, hdec w hw⟩
  obtain ⟨r, t, rfl⟩ : ∃ r t : ℝ, v' = r • v + t • e := ⟨_, _, hdec v' hv'⟩
  simp only [contactFrameMap, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hve, hev, h.self,
    ContinuousLinearMap.comp_apply, neg_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  simp
  module

/-- The frame coordinates on the derivative of a section keep the sign of a zero. -/
theorem sign_det_contactFrameMap (hα : Manifold3.IsContactForm o α) {x : M}
    {v v' : EuclideanSpace ℝ (Fin 3)} (hv : GaugeAnalysis.formAt α x v = 0) 
    (hv' : GaugeAnalysis.formAt α x v' = 0) (hpos : 0 < GaugeAnalysis.curvatureAt α x v v')
    {L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hL : ∀ h, GaugeAnalysis.formAt α x (L h) = 0) :
    SignType.sign ((contactFrameMap α x v v').comp L).det =
      SignType.sign (Manifold.extDeriv (𝓡 3) α x ![L 1, L Complex.I]) := by
  have h := GaugeAnalysis.isContactPair hα x
  have hne : v ≠ 0 := fun h0 => by simp [h0] at hpos
  obtain ⟨e, -, hve, hdec⟩ := h.exists_dual finrank_euclideanSpace_fin hv hne
  have hev : GaugeAnalysis.curvatureAt α x e v = -1 := by rw [h.skew, hve]
  have hdet : ((contactFrameMap α x v v').comp L).det = GaugeAnalysis.curvatureAt α x v v' *
      GaugeAnalysis.curvatureAt α x (L 1) (L Complex.I) := by
    refine (det_eq _).trans ?_
    change (contactFrameMap α x v v' (L 1)).re * (contactFrameMap α x v v' (L Complex.I)).im -
      (contactFrameMap α x v v' (L 1)).im * (contactFrameMap α x v v' (L Complex.I)).re = _
    obtain ⟨p, q, h1⟩ : ∃ p q : ℝ, L 1 = p • v + q • e := ⟨_, _, hdec _ (hL 1)⟩
    obtain ⟨p', q', h2⟩ : ∃ p q : ℝ, L Complex.I = p • v + q • e := ⟨_, _, hdec _ (hL _)⟩
    obtain ⟨r, t, rfl⟩ : ∃ r t : ℝ, v' = r • v + t • e := ⟨_, _, hdec v' hv'⟩
    simp only [contactFrameMap, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hve, hev, h.self,
      ContinuousLinearMap.comp_apply, neg_apply, Complex.ofRealCLM_apply, h1, h2,
      ContinuousLinearMap.toSpanSingleton_apply]
    simp
    ring
  rw [hdet, sign_mul, sign_pos hpos, one_mul]
  exact congrArg _ (GaugeAnalysis.bilinear_apply _ _ _)

/-- The frame coordinates are a smooth family of maps. -/
theorem contMDiffAt_frameMap (hα : Manifold.IsSmoothForm (𝓡 3) α) (hv : IsSmoothSectionAt f v z₀)
    (hv' : IsSmoothSectionAt f v' z₀) {y₀ : M} (hy : f z₀ ∈ (extChartAt (𝓡 3) y₀).source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) ∞ (fun z =>
      (contactFrameMap α (f z) (v z) (v' z)).comp (tangentCoordChange (𝓡 3) y₀ (f z) (f z))) z₀ := by
  have h1 := (contMDiffAt_const (c := -Complex.ofRealCLM)).clm_comp
    (contMDiffAt_curvatureAt hα hy hv')
  have h2 := (contMDiffAt_const (c := ContinuousLinearMap.toSpanSingleton ℝ Complex.I)).clm_comp
    (contMDiffAt_curvatureAt hα hy hv)
  refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  refine ContinuousLinearMap.ext fun w => ?_
  simp [contactFrameMap]

/-- A section has the sign of its coordinates at a zero. -/
theorem zeroSign_frameSection (hα : Manifold3.IsContactForm o α)
    (hv : ∀ᶠ z in 𝓝 z₀, IsSmoothSectionAt f v z ∧ IsSmoothSectionAt f v' z ∧
      GaugeAnalysis.formAt α (f z) (v z) = 0 ∧ GaugeAnalysis.formAt α (f z) (v' z) = 0 ∧
        0 < GaugeAnalysis.curvatureAt α (f z) (v z) (v' z))
    (hX : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ X z₀) {X' : ℂ →L[ℝ] ℂ}
    (hX' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X z₀ X') (h0 : X z₀ = 0) :
    zeroSign α f (frameSection v v' X) z₀ = SignType.sign X'.det := by
  obtain ⟨h1, h2, h3, h4, hpos⟩ := hv.self_of_nhds
  have hs := isSmoothSectionAt_frameSection h1 h2 hX
  have hs0 : frameSection v v' X z₀ = 0 := by simp [frameSection, h0]
  have hd := hasMFDerivAt_apply_section (contMDiffAt_frameMap hα.1 h1 h2
    (mem_extChartAt_source (f z₀))) hs hs0
  have hg := (contMDiffAt_apply_section (mem_extChartAt_source (f z₀)) (contMDiffAt_curvatureAt hα.1
    (mem_extChartAt_source (f z₀)) h1) h2).mdifferentiableAt (by simp)
  have hd' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun z => GaugeAnalysis.curvatureAt α (f z) (v z) (v' z) • X z) z₀
      (GaugeAnalysis.curvatureAt α (f z₀) (v z₀) (v' z₀) • X') := by
    refine ⟨hg.continuousAt.smul hX.continuousAt, ?_⟩
    have h5 := hg.hasMFDerivAt.2.smul hX'.2
    have hinv : (extChartAt 𝓘(ℝ, ℂ) z₀).symm (extChartAt 𝓘(ℝ, ℂ) z₀ z₀) = z₀ := extChartAt_to_inv z₀
    refine h5.congr_fderiv ?_
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id, hinv, h0]
    refine ContinuousLinearMap.ext fun u => ?_
    change (_ : ℝ) • X' u + (_ : ℝ) • (0 : ℂ) = _
    rw [smul_zero, add_zero]
    rfl
  have e := hasMFDerivAt_unique hd (hd'.congr_of_eventuallyEq
    (Eventually.of_forall fun z => frameMap_frameSection hα z))
  have hsign := sign_det_contactFrameMap hα h3 h4 hpos (L := sectionDeriv f (frameSection v v' X) z₀)
    (apply_sectionDeriv_eq_zero hα.1 hs
      (hv.mono fun z h => formAt_frameSection h.2.2.1 h.2.2.2.1) hs0)
  refine (congrArg _ (hsign.symm.trans
    (congrArg (fun L : ℂ →L[ℝ] ℂ => SignType.sign L.det) e))).trans ?_
  have hdet : (GaugeAnalysis.curvatureAt α (f z₀) (v z₀) (v' z₀) • X').det =
      GaugeAnalysis.curvatureAt α (f z₀) (v z₀) (v' z₀) ^ 2 * X'.det := by
    refine (LinearMap.det_smul _ (X' : ℂ →ₗ[ℝ] ℂ)).trans ?_
    rw [Complex.finrank_real_complex]
  rw [hdet, sign_mul, sign_pos (pow_pos hpos 2), one_mul]

/-- The coordinates of a section in a frame are smooth. -/
theorem exists_coordinates (hα : Manifold3.IsContactForm o α) {N : Set D}
    (hv : ∀ z ∈ N, IsSmoothSectionAt f v z ∧ IsSmoothSectionAt f v' z ∧
      GaugeAnalysis.formAt α (f z) (v z) = 0 ∧ GaugeAnalysis.formAt α (f z) (v' z) = 0 ∧
        0 < GaugeAnalysis.curvatureAt α (f z) (v z) (v' z))
    (hs : ∀ z ∈ N, IsSmoothSectionAt f s z ∧ GaugeAnalysis.formAt α (f z) (s z) = 0) :
    ∃ X : D → ℂ, ∀ z ∈ N, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ X z ∧ s z = frameSection v v' X z := by
  refine ⟨fun z => (GaugeAnalysis.curvatureAt α (f z) (v z) (v' z))⁻¹ •
    contactFrameMap α (f z) (v z) (v' z) (s z), fun z hz => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hv z hz
    have hy := mem_extChartAt_source (I := 𝓡 3) (f z)
    have hg := contMDiffAt_apply_section hy (contMDiffAt_curvatureAt hα.1 hy h1) h2
    exact (hg.inv₀ h5.ne').smul (contMDiffAt_apply_section hy
      (contMDiffAt_frameMap hα.1 h1 h2 hy) (hs z hz).1)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hv z hz
    have h6 := smul_eq_frame hα h3 h4 (hs z hz).2 (fun h0 => by simp [h0] at h5)
    have h7 := congrArg ((GaugeAnalysis.curvatureAt α (f z) (v z) (v' z))⁻¹ • ·) h6
    simp only [smul_smul, inv_mul_cancel₀ h5.ne', one_smul, smul_add] at h7
    rw [h7]
    simp [frameSection]

/-- The sign of a zero depends on the section only near it. -/
theorem zeroSign_congr (h : s =ᶠ[𝓝 z₀] s') : zeroSign α f s z₀ = zeroSign α f s' z₀ := by
  have : sectionDeriv f s z₀ = sectionDeriv f s' z₀ :=
    Filter.EventuallyEq.mfderiv_eq (h.mono fun z hz => congrArg _ hz)
  unfold zeroSign
  rw [this]

/-- A vector of the contact plane at one point extends to a smooth section near the point. -/
theorem exists_section (hα : Manifold3.IsContactForm o α)
    (hf : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : GaugeAnalysis.formAt α (f z₀) c = 0) :
    ∃ v : D → EuclideanSpace ℝ (Fin 3), v z₀ = c ∧ ∀ᶠ z in 𝓝 z₀, IsSmoothSectionAt f v z ∧
      GaugeAnalysis.formAt α (f z) (v z) = 0 := by
  obtain ⟨r, hr, -⟩ := (GaugeAnalysis.isContactPair hα (f z₀)).exists_reeb
  let a : D → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun z =>
    (GaugeAnalysis.formAt α (f z)).comp (tangentCoordChange (𝓡 3) (f z₀) (f z) (f z))
  have ha : ∀ v, a z₀ v = GaugeAnalysis.formAt α (f z₀) v := fun v =>
    congrArg (GaugeAnalysis.formAt α (f z₀)) (tangentCoordChange_self (mem_extChartAt_source (f z₀)))
  have hsrc : ∀ᶠ z in 𝓝 z₀, f z ∈ (extChartAt (𝓡 3) (f z₀)).source :=
    hf.self_of_nhds.continuousAt.eventually_mem
      ((isOpen_extChartAt_source (f z₀)).mem_nhds (mem_extChartAt_source (f z₀)))
  have hr' : ∀ᶠ z in 𝓝 z₀, a z r ≠ 0 := by
    have h := (contMDiffAt_formAt hα.1 (mem_extChartAt_source (f z₀)) hf.self_of_nhds).continuousAt
    refine (h.clm_apply continuousAt_const).eventually_ne ?_
    change a z₀ r ≠ 0
    rw [ha, hr]
    exact one_ne_zero
  refine ⟨fun z => tangentCoordChange (𝓡 3) (f z₀) (f z) (f z) (c - (a z c / a z r) • r), ?_, ?_⟩
  · change tangentCoordChange (𝓡 3) (f z₀) (f z₀) (f z₀) (c - (a z₀ c / a z₀ r) • r) = c
    rw [tangentCoordChange_self (mem_extChartAt_source (f z₀)), ha c, hc, zero_div, zero_smul,
      sub_zero]
  · filter_upwards [hf, hsrc, hr', hsrc.eventually_nhds] with z hz hz' hzr hz3
    refine ⟨(isSmoothSectionAt_iff hz').2 ⟨hz, ?_⟩, ?_⟩
    · have h := contMDiffAt_formAt hα.1 hz' hz
      have h1 := h.clm_apply (contMDiffAt_const (c := c))
      have h2 := h.clm_apply (contMDiffAt_const (c := r))
      have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun z => c - (a z c / a z r) • r) z :=
        contMDiffAt_const.sub ((h1.div₀ h2 hzr).smul contMDiffAt_const)
      exact h3.congr_of_eventuallyEq (hz3.mono fun z' hz' => coordChange_cancel' hz' _)
    · change a z (c - (a z c / a z r) • r) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hzr, sub_self]

/-- A local frame of the contact planes along a smooth map. -/
theorem exists_frame (hα : Manifold3.IsContactForm o α)
    (hf : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z) :
    ∃ v v' : D → EuclideanSpace ℝ (Fin 3), ∀ᶠ z in 𝓝 z₀, IsSmoothSectionAt f v z ∧
      IsSmoothSectionAt f v' z ∧ GaugeAnalysis.formAt α (f z) (v z) = 0 ∧
      GaugeAnalysis.formAt α (f z) (v' z) = 0 ∧ 0 < GaugeAnalysis.curvatureAt α (f z) (v z) (v' z) := by
  obtain ⟨c, hc, hc0⟩ : ∃ c, GaugeAnalysis.formAt α (f z₀) c = 0 ∧ c ≠ 0 := by
    have h := LinearMap.ker_ne_bot_of_finrank_lt (f := (GaugeAnalysis.formAt α (f z₀)).toLinearMap)
      (by simp)
    obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 h
    exact ⟨c, hc, hc0⟩
  obtain ⟨c', hc', hcc, -⟩ := (GaugeAnalysis.isContactPair hα (f z₀)).exists_dual
    finrank_euclideanSpace_fin hc hc0
  obtain ⟨v, hv0, hv⟩ := exists_section hα hf hc
  obtain ⟨v', hv0', hv'⟩ := exists_section hα hf hc'
  refine ⟨v, v', ?_⟩
  have h := contMDiffAt_apply_section (mem_extChartAt_source (f z₀)) (contMDiffAt_curvatureAt hα.1
    (mem_extChartAt_source (f z₀)) hv.self_of_nhds.1) hv'.self_of_nhds.1
  have h1 : ∀ᶠ z in 𝓝 z₀, 0 < GaugeAnalysis.curvatureAt α (f z) (v z) (v' z) :=
    h.continuousAt.eventually_const_lt (by simp only [hv0, hv0', hcc, one_pos])
  filter_upwards [hv, hv', h1] with z h1 h2 h3
  exact ⟨h1.1, h2.1, h1.2, h2.2, h3⟩

end EmbeddedContact

end
