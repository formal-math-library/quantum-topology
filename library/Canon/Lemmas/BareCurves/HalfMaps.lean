/-
Holomorphic maps between halves of Riemann surfaces with real structures.
-/
import Canon.Lemmas.BareCurves.Basic
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.SkeinCount.DiscModel
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Filled

/-!
# Maps between halves

A holomorphic map between doubles of Riemann surfaces with boundary that commutes with the real
structures restricts to a holomorphic map between the halves.

## Main results

* `BareCurves.IsHalf.mdifferentiableAt_insideParam`: a half is holomorphic at interior points.
* `BareCurves.IsHalf.isOpenEmbedding_and_isHolomorphic`: the restriction of an embedding.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Set TopologicalSpace Topology
open SkeinsOnBranes.Disc (planeEquiv planeEquiv_symm_apply)
open scoped Manifold

noncomputable section

namespace BareCurves.IsHalf

variable {D S : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {τ : D → D} {ι : S → D}
  (hι : IsHalf τ ι) {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
  (he : e ∈ atlas (EuclideanHalfSpace 2) S)
include hι

include he in
/-- A half is holomorphic at interior points. -/
theorem mdifferentiableAt_insideParam {z : ℂ} (hz : z ∈ insideTarget e) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => ι (insideParam e z)) z := by
  set p := insideParam e z with hp
  have hi : p ∈ (𝓡∂ 2).interior S := insideParam_mem_interior he hz
  set c := chartAt (EuclideanHalfSpace 2) p with hc
  have hpc : p ∈ c.source := mem_chart_source _ p
  -- the half in the chart at the point
  have h1 := ((hι.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt.2
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι p with hL
  have h2 : HasFDerivAt (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℂ) p ι) L (extChartAt (𝓡∂ 2) p p) :=
    h1.hasFDerivAt (mem_interior_iff_mem_nhds.1 hi)
  have h3 : planeEquiv.symm (toComplex (c p)) = extChartAt (𝓡∂ 2) p p := by
    rw [planeEquiv_symm_apply]
    ext i
    fin_cases i <;> rfl
  have h4 : HasDerivAt (fun z => chartAt ℂ (ι p) (ι (insideParam c z)))
      (L (EuclideanSpace.single 1 1)) (toComplex (c p)) := by
    rw [← h3] at h2
    have h5 := h2.comp (toComplex (c p))
      (planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt
    refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_of_restrictScalars ℝ h5 ?_)
    ext w
    have h6 : planeEquiv.symm w = w.im • EuclideanSpace.single 0 1 +
        w.re • EuclideanSpace.single 1 1 := by
      rw [planeEquiv_symm_apply]
      ext i
      fin_cases i <;> simp
    have h7 : L (EuclideanSpace.single 0 1) = Complex.I * L (EuclideanSpace.single 1 1) :=
      hι.mfderiv_eq p
    have h8 : L (planeEquiv.symm w) = w * L (EuclideanSpace.single 1 1) := by
      rw [h6, map_add, map_smul, map_smul, h7, Complex.real_smul, Complex.real_smul]
      conv_rhs => rw [← Complex.re_add_im w]
      ring
    simpa using h8.symm
  -- the change of charts
  have h5 : DifferentiableAt ℂ (fun w => toComplex (c (insideParam e w))) z :=
    (isHolomorphicInside e he c (chart_mem_atlas _ _)).differentiableAt
      (((isOpen_lt continuous_const Complex.continuous_im).inter
        ((e.symm ≫ₕ c).open_source.preimage continuous_ofComplex)).mem_nhds ⟨hz.1, hz.2, hpc⟩)
  have h6 : DifferentiableAt ℂ (fun w => chartAt ℂ (ι p) (ι (insideParam e w))) z := by
    refine (h4.differentiableAt.comp z h5).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_insideParam hz.2).preimage_mem_nhds (c.open_source.mem_nhds hpc)]
      with w hw
    simp only [Function.comp_apply, insideParam_toComplex hw]
  exact mdifferentiableAt_iff_target.2 ⟨hι.contMDiff.continuous.continuousAt.comp
    (continuousAt_insideParam hz.2), h6.mdifferentiableAt⟩

variable [RiemannSurface D]

include he in
/-- A map to a half is holomorphic at interior points if it is so as a map to the double. -/
theorem differentiableAt_toComplex {f : ℂ → S} {z : ℂ} (hf : ContinuousAt f z)
    (hfe : f z ∈ e.source) (hi : f z ∈ (𝓡∂ 2).interior S)
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => ι (f w)) z) :
    DifferentiableAt ℂ (fun w => toComplex (e (f w))) z := by
  have hd := StableMappingClass.Moduli.isLocalDiffeomorphAt_of_injOn (isOpen_insideTarget e)
    (fun w hw => (hι.mdifferentiableAt_insideParam he hw).mdifferentiableWithinAt)
    (fun w hw w' hw' hww => by
      have h2 := congrArg (fun q => toComplex (e q)) (hι.isClosedEmbedding.injective hww)
      simpa only [toComplex_insideParam hw, toComplex_insideParam hw'] using h2)
    (toComplex_mem_insideTarget he hfe hi)
  have h3 := hd.localInverse_contMDiffAt.mdifferentiableAt (by simp)
  rw [insideParam_toComplex hfe] at h3
  have h4 : Tendsto (fun w => toComplex (e (f w))) (𝓝 z) (𝓝 (toComplex (e (f z)))) :=
    continuous_toComplex.continuousAt.comp ((e.continuousAt hfe).comp hf)
  refine (MDifferentiableAt.comp z h3 h).differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [h4.eventually hd.localInverse_eventuallyEq_left,
    hf.preimage_mem_nhds (e.open_source.mem_nhds hfe)] with w hw hw'
  rw [Function.comp_apply, insideParam_toComplex hw'] at hw
  exact hw.symm

/-- **Maps between halves.** A holomorphic embedding `ψ` of a part of a double that commutes with
the real structures gives a holomorphic embedding of a part of the half. -/
theorem isOpenEmbedding_and_isHolomorphic {Y A : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace 2) A]
    [BorderedRiemannSurface A] {σ : Y → Y} {j : A → Y} (hj : IsHalf σ j) {ψ : Y → D} {O : Set Y}
    (hO : IsOpen O) (hOσ : ∀ y ∈ O, σ y ∈ O) (hi : InjOn ψ O)
    (hψ : ∀ y ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ y ∧ ψ (σ y) = τ (ψ y))
    (h : ∀ y ∈ O, ψ y ∈ range ι ↔ y ∈ range j) {φ : A → S} (hφ : ∀ s, j s ∈ O → ι (φ s) = ψ (j s))
    {U : Opens A} (hU : ∀ s, s ∈ U ↔ j s ∈ O) :
    IsOpenEmbedding (fun p : U => φ p) ∧ IsHolomorphic fun p : U => φ p := by
  have h1 (p : U) : j p ∈ O := (hU p).1 p.2
  have h2 : Continuous fun p : U => φ p := by
    refine hι.isClosedEmbedding.isInducing.continuous_iff.2
      (continuous_iff_continuousAt.2 fun p => ?_)
    have h3 : ι ∘ (fun p : U => φ p) = fun p : U => ψ (j p) := funext fun p => hφ p (h1 p)
    rw [h3]
    exact ContinuousAt.comp (f := fun p : U => j p) (hψ _ (h1 p)).1.continuousAt
      (hj.isClosedEmbedding.continuous.comp continuous_subtype_val).continuousAt
  refine ⟨.of_continuous_injective_isOpenMap h2 (fun p q hpq => ?_) fun T hT => ?_, h2,
    fun e he e' he' => isHolomorphicInside_of_eventuallyEq fun z hz hze => ?_⟩
  · have h3 := congrArg ι hpq
    rw [hφ p (h1 p), hφ q (h1 q)] at h3
    exact Subtype.ext (hj.isClosedEmbedding.injective (hi (h1 p) (h1 q) h3))
  · obtain ⟨T₁, hT₁, rfl⟩ := isOpen_induced_iff.1 hT
    obtain ⟨T₂, hT₂, rfl⟩ := hj.isClosedEmbedding.isInducing.isOpen_iff.1 hT₁
    have h3 : (fun p : U => φ p) '' (Subtype.val ⁻¹' (j ⁻¹' T₂)) = ι ⁻¹' (ψ '' (O ∩ T₂)) := by
      ext t
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨j p, ⟨h1 p, hp⟩, (hφ p (h1 p)).symm⟩
      · rintro ⟨y, hy, hyt⟩
        obtain ⟨s, rfl⟩ := (h y hy.1).1 ⟨t, hyt.symm⟩
        exact ⟨⟨s, (hU s).2 hy.1⟩, hy.2, hι.isClosedEmbedding.injective ((hφ s hy.1).trans hyt)⟩
    rw [h3]
    exact (RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn (hO.inter hT₂)
      (fun y hy => (hψ y hy.1).1.mdifferentiableWithinAt) (hi.mono inter_subset_left)).preimage
        hι.isClosedEmbedding.continuous
  · -- a chart of the part is one of the half
    have hne : Nonempty U := ⟨e.symm (ofComplex z)⟩
    obtain ⟨x, rfl⟩ := Opens.chart_eq hne he
    set c := chartAt (EuclideanHalfSpace 2) (x : A)
    have hc : c ∈ atlas (EuclideanHalfSpace 2) A := chart_mem_atlas _ _
    set e := c.subtypeRestr hne
    have h3 (w : ℂ) (hw : ofComplex w ∈ e.target) :
        ((insideParam e w : U) : A) = insideParam c w := c.subtypeRestr_symm_apply hne hw
    have h4 : z ∈ insideTarget c := ⟨hz, c.subtypeRestr_target_subset hne hze.1⟩
    have h5 : j (insideParam c z) ∈ O := h3 z hze.1 ▸ h1 (insideParam e z)
    refine ⟨_, hι.differentiableAt_toComplex he' (f := fun w => φ (insideParam e w : U)) ?_ hze.2 ?_
      ?_, .of_forall fun _ => rfl⟩
    · exact ContinuousAt.comp (f := insideParam e) h2.continuousAt (continuousAt_insideParam hze.1)
    · rw [h3 z hze.1]
      refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
      have h6 := (hι.mem_boundary_iff _).1 hb
      rw [hφ _ h5, ← (hψ _ h5).2] at h6
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (insideParam_mem_interior hc h4)
        ((hj.mem_boundary_iff _).2 (hi (hOσ _ h5) h5 h6))
    · refine (MDifferentiableAt.comp z (hψ _ h5).1
        (hj.mdifferentiableAt_insideParam hc h4)).congr_of_eventuallyEq ?_
      filter_upwards [(e.open_target.preimage continuous_ofComplex).mem_nhds hze.1] with w hw
      have h6 := h1 (insideParam e w)
      rw [h3 w hw] at h6 ⊢
      exact hφ _ h6

end BareCurves.IsHalf
