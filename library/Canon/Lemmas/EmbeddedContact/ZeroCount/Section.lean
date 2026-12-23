/-
Smooth sections of the tangent bundle along a map of a surface to a contact manifold.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure

/-!
# Sections along a map

Smooth linear maps on a smooth section of the tangent bundle along a map of a surface are smooth,
and at a zero of the section their derivative is the value on the derivative of the section.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
  {f : D → M} {s s' : D → EuclideanSpace ℝ (Fin 3)} {z₀ : D}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The section `s` along `f` is smooth at `z`. -/
def IsSmoothSectionAt (f : D → M) (s : D → EuclideanSpace ℝ (Fin 3)) (z : D) : Prop :=
  ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞ (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z

/-- Smoothness of a section along a map, in a chart. -/
theorem isSmoothSectionAt_iff {y₀ : M} (hy : f z₀ ∈ (extChartAt (𝓡 3) y₀).source) :
    IsSmoothSectionAt f s z₀ ↔ ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z₀ ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun z => tangentCoordChange (𝓡 3) (f z) y₀ (f z) (s z)) z₀ := by
  rw [extChartAt_source] at hy
  exact Bundle.Trivialization.contMDiffAt_iff (n := ∞) (IM := 𝓘(ℝ, ℂ)) (IB := 𝓡 3)
    (e := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) y₀)
    (f := fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) hy

/-- A map with a smooth section along it is smooth. -/
theorem IsSmoothSectionAt.contMDiffAt (h : IsSmoothSectionAt f s z₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z₀ :=
  ((isSmoothSectionAt_iff (mem_extChartAt_source (f z₀))).1 h).1

/-- Smoothness of a section depends on the section only near the point. -/
theorem IsSmoothSectionAt.congr (h : IsSmoothSectionAt f s z₀) (e : s' =ᶠ[𝓝 z₀] s) :
    IsSmoothSectionAt f s' z₀ :=
  ContMDiffAt.congr_of_eventuallyEq h (e.mono fun z hz => by simp only [hz])

/-- The changes of coordinates at one point in the two directions are inverse. -/
theorem coordChange_cancel' {x₀ x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source)
    (v : EuclideanSpace ℝ (Fin 3)) :
    tangentCoordChange (𝓡 3) x x₀ x (tangentCoordChange (𝓡 3) x₀ x x v) = v :=
  (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans (tangentCoordChange_self hx)

/-- A smooth family of linear maps on a smooth section. -/
theorem contMDiffAt_apply_section {A : D → EuclideanSpace ℝ (Fin 3) →L[ℝ] V} {y₀ : M}
    (hy : f z₀ ∈ (extChartAt (𝓡 3) y₀).source)
    (hA : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] V) ∞
      (fun z => (A z).comp (tangentCoordChange (𝓡 3) y₀ (f z) (f z))) z₀)
    (hs : IsSmoothSectionAt f s z₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (fun z => A z (s z)) z₀ := by
  obtain ⟨hf, hs'⟩ := (isSmoothSectionAt_iff hy).1 hs
  refine (hA.clm_apply hs').congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually_mem ((isOpen_extChartAt_source y₀).mem_nhds hy)]
    with z hz
  exact congrArg (A z) (GaugeAnalysis.coordChange_cancel hz (s z)).symm

/-- The derivative of a smooth family of linear maps on a section at a zero of the section. -/
theorem hasMFDerivAt_apply_section {A : D → EuclideanSpace ℝ (Fin 3) →L[ℝ] V}
    (hA : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] V) ∞
      (fun z => (A z).comp (tangentCoordChange (𝓡 3) (f z₀) (f z) (f z))) z₀)
    (hs : IsSmoothSectionAt f s z₀) (h0 : s z₀ = 0) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z => A z (s z)) z₀
      ((A z₀).comp (sectionDeriv f s z₀)) := by
  obtain ⟨hf, hs'⟩ := (isSmoothSectionAt_iff (mem_extChartAt_source (f z₀))).1 hs
  have h1 := (hA.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (hs'.mdifferentiableAt (by simp)).hasMFDerivAt
  have hz₀ : tangentCoordChange (𝓡 3) (f z₀) (f z₀) (f z₀) (s z₀) = 0 := by rw [h0, map_zero]
  have e : (fun z => A z (s z)) =ᶠ[𝓝 z₀] fun z =>
      ((A z).comp (tangentCoordChange (𝓡 3) (f z₀) (f z) (f z)))
        (tangentCoordChange (𝓡 3) (f z) (f z₀) (f z) (s z)) := by
    filter_upwards [hf.continuousAt.eventually_mem
      ((isOpen_extChartAt_source (I := 𝓡 3) (f z₀)).mem_nhds (mem_extChartAt_source (f z₀)))]
      with z hz
    exact congrArg (A z) (GaugeAnalysis.coordChange_cancel hz (s z)).symm
  refine HasMFDerivAt.congr_of_eventuallyEq ⟨hA.continuousAt.clm_apply hs'.continuousAt, ?_⟩ e
  have h3 := HasFDerivWithinAt.clm_apply h1.2 h2.2
  have hinv : (extChartAt 𝓘(ℝ, ℂ) z₀).symm (extChartAt 𝓘(ℝ, ℂ) z₀ z₀) = z₀ := extChartAt_to_inv z₀
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_apply, id, hinv, hz₀]
  change (A z₀) (tangentCoordChange (𝓡 3) (f z₀) (f z₀) (f z₀) (sectionDeriv f s z₀ h)) +
    ((show ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] V) from _) h) 0 = A z₀ (sectionDeriv f s z₀ h)
  rw [map_zero, add_zero, tangentCoordChange_self (mem_extChartAt_source (f z₀))]

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A map that is smooth in a chart, along a smooth map. -/
theorem contMDiffAt_comp_chart {y₀ : M} {B : EuclideanSpace ℝ (Fin 3) → V}
    (hB : ContDiffOn ℝ ∞ B (extChartAt (𝓡 3) y₀).target)
    (hy : f z₀ ∈ (extChartAt (𝓡 3) y₀).source) (hf : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (fun z => B (extChartAt (𝓡 3) y₀ (f z))) z₀ := by
  have h1 : ContDiffAt ℝ ∞ B (extChartAt (𝓡 3) y₀ (f z₀)) :=
    hB.contDiffAt ((isOpen_extChartAt_target y₀).mem_nhds ((extChartAt (𝓡 3) y₀).map_source hy))
  rw [extChartAt_source] at hy
  exact h1.contMDiffAt.comp z₀ ((contMDiffAt_extChartAt' hy).comp z₀ hf)

/-- The contact form along a smooth map. -/
theorem contMDiffAt_formAt (hα : Manifold.IsSmoothForm (𝓡 3) α) {y₀ : M}
    (hy : f z₀ ∈ (extChartAt (𝓡 3) y₀).source) (hf : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∞
      (fun z => (GaugeAnalysis.formAt α (f z)).comp (tangentCoordChange (𝓡 3) y₀ (f z) (f z))) z₀ := by
  have hB : ContDiffOn ℝ ∞ (fun z => GaugeAnalysis.covector (Manifold.formInChartB (𝓡 3) y₀ α z))
      (extChartAt (𝓡 3) y₀).target := by
    refine contDiffOn_clm_apply.2 fun v => ?_
    exact ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      fun _ : Fin 1 => v).contDiff.comp_contDiffOn (hα y₀)).congr fun z _ =>
        GaugeAnalysis.covector_apply _ v
  refine (contMDiffAt_comp_chart hB hy hf).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually_mem ((isOpen_extChartAt_source y₀).mem_nhds hy)]
    with z hz
  rw [GaugeAnalysis.covector_formInChart, (extChartAt (𝓡 3) y₀).left_inv hz]

/-- The differential of the contact form along a smooth map, on a smooth section. -/
theorem contMDiffAt_curvatureAt (hα : Manifold.IsSmoothForm (𝓡 3) α) {y₀ : M}
    (hy : f z₀ ∈ (extChartAt (𝓡 3) y₀).source) (hs : IsSmoothSectionAt f s z₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∞
      (fun z => (GaugeAnalysis.curvatureAt α (f z) (s z)).comp
        (tangentCoordChange (𝓡 3) y₀ (f z) (f z))) z₀ := by
  obtain ⟨hf, hs'⟩ := (isSmoothSectionAt_iff hy).1 hs
  have hB : ContDiffOn ℝ ∞ (fun z => GaugeAnalysis.bilinear (Manifold.formInChartB (𝓡 3) y₀
      (Manifold.extDeriv (𝓡 3) α) z)) (extChartAt (𝓡 3) y₀).target := by
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
    exact ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      ![v, w]).contDiff.comp_contDiffOn ((Manifold.IsSmoothForm.extDeriv hα) y₀)).congr
        fun z _ => GaugeAnalysis.bilinear_apply _ v w
  refine ((contMDiffAt_comp_chart hB hy hf).clm_apply hs').congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually_mem ((isOpen_extChartAt_source y₀).mem_nhds hy)]
    with z hz
  rw [GaugeAnalysis.bilinear_formInChart, (extChartAt (𝓡 3) y₀).left_inv hz]
  refine ContinuousLinearMap.ext fun w => ?_
  change GaugeAnalysis.curvatureAt α (f z) (s z) _ = GaugeAnalysis.curvatureAt α (f z)
    (tangentCoordChange (𝓡 3) y₀ (f z) (f z) (tangentCoordChange (𝓡 3) (f z) y₀ (f z) (s z))) _
  rw [GaugeAnalysis.coordChange_cancel hz]


open scoped RealInnerProductSpace

/-- The differential of a map of the manifold to a normed space, between the model spaces. -/
def diffAt (e : M → V) (x : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] V :=
  mfderiv (𝓡 3) 𝓘(ℝ, V) e x

/-- The differential of a smooth map of the manifold, along a smooth map to it. -/
theorem contMDiffAt_diffAt {e : M → V} (he : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ e) {y₀ : M}
    (hy : f z₀ ∈ (extChartAt (𝓡 3) y₀).source) (hf : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] V) ∞
      (fun z => (diffAt e (f z)).comp (tangentCoordChange (𝓡 3) y₀ (f z) (f z))) z₀ := by
  have hB : ContDiffOn ℝ ∞ (fderiv ℝ (e ∘ (extChartAt (𝓡 3) y₀).symm))
      (extChartAt (𝓡 3) y₀).target :=
    (contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm y₀))).fderiv_of_isOpen (isOpen_extChartAt_target y₀) (by simp)
  refine (contMDiffAt_comp_chart hB hy hf).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually_mem ((isOpen_extChartAt_source y₀).mem_nhds hy)]
    with z hz
  have hz' := (extChartAt (𝓡 3) y₀).map_source hz
  have hs : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) y₀).symm
      (extChartAt (𝓡 3) y₀ (f z)) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 3) hz'
    rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ ((he.mdifferentiable (by simp)) _) hs]
  have h := GaugeAnalysis.mfderiv_chart_symm y₀ hz'
  rw [(extChartAt (𝓡 3) y₀).left_inv hz] at h ⊢
  exact congrArg (diffAt e (f z)).comp h.symm


variable {n : ℕ} {e : M → EuclideanSpace ℝ (Fin n)}

variable (α e) in
/-- The real-linear map `w ↦ ⟨de v, de w⟩ + dα(v, w) i` from a tangent space to the plane.  On
`ker α` it keeps the orientation when `v` is a non-zero vector of `ker α`. -/
def pairingMap (x : M) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((innerSL ℝ (diffAt e x v)).comp (diffAt e x)) +
  (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).comp (GaugeAnalysis.curvatureAt α x v)

/-- A family of pairings with a smooth section is smooth. -/
theorem contMDiffAt_planeMap (hα : Manifold.IsSmoothForm (𝓡 3) α) (he : ContMDiff (𝓡 3) (𝓡 n) ∞ e)
    (hs : IsSmoothSectionAt f s z₀) {y₀ : M} (hy : f z₀ ∈ (extChartAt (𝓡 3) y₀).source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) ∞ (fun z =>
      (pairingMap α e (f z) (s z)).comp (tangentCoordChange (𝓡 3) y₀ (f z) (f z))) z₀ := by
  have h1 := contMDiffAt_diffAt he hy hs.contMDiffAt
  have h2 := contMDiffAt_apply_section hy h1 hs
  have h3 := contMDiffAt_curvatureAt hα hy hs
  have h4 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∞ (fun z =>
      innerSL ℝ (diffAt e (f z) (s z))) z₀ :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).contDiff.contDiffAt.contMDiffAt.comp z₀ h2
  have h5 := (contMDiffAt_const (c := Complex.ofRealCLM)).clm_comp (h4.clm_comp h1)
  have h6 := (contMDiffAt_const (c := ContinuousLinearMap.toSpanSingleton ℝ Complex.I)).clm_comp h3
  exact h5.add h6

/-- The pairing of two smooth sections is smooth. -/
theorem contMDiffAt_pairing (hα : Manifold.IsSmoothForm (𝓡 3) α) (he : ContMDiff (𝓡 3) (𝓡 n) ∞ e)
    (hs : IsSmoothSectionAt f s z₀) (hs' : IsSmoothSectionAt f s' z₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => pairingMap α e (f z) (s z) (s' z)) z₀ :=
  contMDiffAt_apply_section (mem_extChartAt_source (f z₀))
    (contMDiffAt_planeMap hα he hs (mem_extChartAt_source (f z₀))) hs'

end EmbeddedContact

end
