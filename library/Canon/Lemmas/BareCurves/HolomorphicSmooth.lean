/-
Holomorphic maps of bordered surfaces are smooth up to the boundary.
-/
import Canon.Lemmas.BareCurves.CloseClass
import Canon.Lemmas.BareCurves.Double
import Canon.Lemmas.TopManifold.Boundary

/-!
# Holomorphic embeddings of bordered surfaces

By the reflection principle a holomorphic map that sends the boundary to the boundary is smooth up
to the boundary.  An open embedding does so by invariance of domain.

## Main results

* `BareCurves.contMDiff_of_isHolomorphic`: maps that preserve the boundary.
* `BareCurves.contMDiffOn_of_isOpenEmbedding`: open embeddings.
-/

open EuclideanHalfSpace Function Set SkeinCount Topology TopologicalSpace
open BorderedRiemannSurface (IsHolomorphic)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace BareCurves

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T]

/-- **Reflection**: a holomorphic map that sends the boundary to the boundary is smooth up to the
boundary. -/
theorem contMDiff_of_isHolomorphic {f : S → T} (hf : IsHolomorphic f)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, f p ∈ (𝓡∂ 2).boundary T) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f := by
  intro p
  set c := chartAt (EuclideanHalfSpace 2) p
  set d := chartAt (EuclideanHalfSpace 2) (f p)
  have hc := chart_mem_atlas (EuclideanHalfSpace 2) p
  have hd := chart_mem_atlas (EuclideanHalfSpace 2) (f p)
  let g : ℂ → ℂ := toComplex ∘ (d ∘ f ∘ c.symm) ∘ ofComplex
  let U : Set ℂ := Double.up ⁻¹' (c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source))
  have hO := c.isOpen_inter_preimage_symm (d.open_source.preimage hf.1)
  have hU : IsOpen U := hO.preimage Double.continuous_up
  have hU' : ∀ z ∈ U, 0 ≤ z.im → ofComplex z ∈ c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source) :=
    fun z hz h => Double.up_of_nonneg h ▸ hz
  have hg := Port.differentiableOn_schwarzExtension (f := g) hU
    (fun z hz => by rwa [mem_preimage, Double.up_conj]) ?_
    ((hf.2 c hc d hd).mono fun z hz => ⟨hz.2, hU' z hz.1 (le_of_lt hz.2)⟩) fun z hz h => ?_
  · have hp : toComplex (c p) ∈ U := by
      rw [mem_preimage, Double.up_toComplex]
      refine ⟨c.map_source (mem_chart_source _ p), ?_⟩
      rw [mem_preimage, mem_preimage, c.left_inv (mem_chart_source _ p)]
      exact mem_chart_source _ (f p)
    have h1 : ContDiffAt ℝ ∞ (Port.schwarzExtension g) (planeEquiv (c p).1) :=
      ((hg.contDiffOn hU).contDiffAt (hU.mem_nhds hp)).restrict_scalars ℝ
    have h2 : ∀ v ∈ range (𝓡∂ 2), writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p f v =
        planeEquiv.symm (Port.schwarzExtension g (planeEquiv v)) := by
      rintro _ ⟨y, rfl⟩
      have h3 : ofComplex (planeEquiv y.1) = y := ofComplex_toComplex y
      have h4 : Port.schwarzExtension g (planeEquiv y.1) = toComplex (d (f (c.symm y))) := by
        rw [Port.schwarzExtension_of_nonneg y.2]
        exact congrArg (fun y => toComplex (d (f (c.symm y)))) h3
      refine Eq.trans ?_ (congrArg planeEquiv.symm h4.symm)
      rw [writtenInExtChartAt]
      exact (congrArg (fun y => (d (f (c.symm y))).1) ((𝓡∂ 2).left_inv y)).trans
        (planeEquiv.symm_apply_apply _).symm
    exact contMDiffAt_iff.2 ⟨hf.1.continuousAt, (planeEquiv.symm.contDiff.contDiffAt.comp _
      (h1.comp _ planeEquiv.contDiff.contDiffAt)).contDiffWithinAt.congr h2 (h2 _ ⟨c p, rfl⟩)⟩
  · refine (planeEquiv.continuous.comp continuous_subtype_val).comp_continuousOn
      ((d.continuousOn.comp (hf.1.comp_continuousOn c.continuousOn_symm |>.mono inter_subset_left)
        fun y hy => hy.2).comp continuous_ofComplex.continuousOn fun z hz => hU' z hz.1 hz.2)
  · obtain ⟨h1, h2⟩ := hU' z hz h.ge
    refine (Double.im_toComplex_eq_zero hd h2).2 (hb _ ?_)
    rw [← Double.im_toComplex_eq_zero hc (c.map_target h1), c.right_inv h1,
      toComplex_ofComplex h.ge, h]

/-- **A holomorphic open embedding** of an open part of a surface is smooth up to the boundary, and
only boundary points are sent to the boundary. -/
theorem contMDiffOn_of_isOpenEmbedding {f : S → T} {O : Opens S}
    (hf : IsOpenEmbedding fun p : O => f p) (hh : IsHolomorphic fun p : O => f p) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ f O ∧
      ∀ p ∈ O, f p ∈ (𝓡∂ 2).boundary T ↔ p ∈ (𝓡∂ 2).boundary S := by
  have := StatementNotions.OpenModuli.borderedRiemannSurface_opens O
  have hb : ∀ p : O, f p ∈ (𝓡∂ 2).boundary T ↔ p ∈ (𝓡∂ 2).boundary O := fun p => by
    rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary]
    exact TopManifold.mem_boundary_iff_of_isOpenEmbedding hf p
  refine ⟨fun p hp => (contMDiffAt_subtype_iff.1 (contMDiff_of_isHolomorphic hh
    (fun q hq => (hb q).2 hq) ⟨p, hp⟩)).contMDiffWithinAt, fun p hp => (hb ⟨p, hp⟩).trans ?_⟩
  rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary]
  exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding O.isOpen.isOpenEmbedding_subtypeVal
    ⟨p, hp⟩).symm

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- In the charts a holomorphic map of an open part of a surface has a complex derivative. -/
theorem exists_hasMFDerivAt_comp_symm {f : S → T} {O : Opens S}
    (hf : IsHolomorphic fun p : O => f p) {p : S} (hp : p ∈ O) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (extChartAt (𝓡∂ 2) p).target) (hz0 : 0 < z 0)
    (hzO : (extChartAt (𝓡∂ 2) p).symm z ∈ O) :
    ∃ (c : ℂ) (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ v, planeEquiv (D v) = c * planeEquiv v) ∧
        HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (f ∘ (extChartAt (𝓡∂ 2) p).symm) z
          D := by
  set c := chartAt (EuclideanHalfSpace 2) p
  set e := c.subtypeRestr (s := O) ⟨⟨p, hp⟩⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (extChartAt (𝓡∂ 2) p).symm z := ⟨_, rfl⟩
  set d := chartAt (EuclideanHalfSpace 2) (f q)
  let U : Set ℂ := {w | 0 < w.im ∧ ofComplex w ∈ e.target ∩ e.symm ⁻¹' ((fun p : O => f p) ⁻¹'
    d.source)}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((e.isOpen_inter_preimage_symm (d.open_source.preimage hf.1)).preimage continuous_ofComplex)
  have h1 : DifferentiableOn ℂ (toComplex ∘ (d ∘ (fun p : O => f p) ∘ e.symm) ∘ ofComplex) U :=
    hf.2 e (chart_mem_atlas _ (⟨p, hp⟩ : O)) d (chart_mem_atlas _ (f q))
  have h0 (v : EuclideanSpace ℝ (Fin 2)) : ofComplex (planeEquiv v) = (𝓡∂ 2).symm v :=
    congrArg (𝓡∂ 2).symm (planeEquiv.symm_apply_apply v)
  have he (v : EuclideanSpace ℝ (Fin 2)) (hv : ofComplex (planeEquiv v) ∈ e.target) :
      (e.symm (ofComplex (planeEquiv v)) : S) = (extChartAt (𝓡∂ 2) p).symm v :=
    (subtypeRestr_symm_coe ⟨p, hp⟩ hv).trans (congrArg c.symm (h0 v))
  have hzt : ofComplex (planeEquiv z) ∈ e.target := by
    have hzc : (𝓡∂ 2).symm z ∈ c.target := (extChartAt_target (I := 𝓡∂ 2) p ▸ hz).1
    have h3 := c.map_subtype_source (s := O) ⟨⟨p, hp⟩⟩ (x := ⟨_, hzO⟩) (c.map_target hzc)
    rwa [h0, ← c.right_inv hzc]
  have hzU : planeEquiv z ∈ U := by
    refine ⟨hz0, hzt, ?_⟩
    show f (e.symm (ofComplex (planeEquiv z))) ∈ d.source
    rw [he z hzt, ← hq]
    exact mem_chart_source _ (f q)
  set G := toComplex ∘ (d ∘ (fun p : O => f p) ∘ e.symm) ∘ ofComplex with hG
  have h2 := (h1.differentiableAt (hU.mem_nhds hzU)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h3 := (planeEquiv.symm.hasFDerivAt.comp _ h2).comp z planeEquiv.hasFDerivAt
  have h4 : ∀ᶠ v in 𝓝 z, extChartAt (𝓡∂ 2) (f q) (f ((extChartAt (𝓡∂ 2) p).symm v)) =
      (planeEquiv.symm ∘ G ∘ planeEquiv) v := by
    filter_upwards [(hU.preimage planeEquiv.continuous).mem_nhds hzU] with v hv
    rw [← he v hv.2.1]
    exact (planeEquiv.symm_apply_apply _).symm
  refine ⟨deriv G (planeEquiv z), _, fun v => ?_, ContinuousAt.comp
    ((O.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨_, hzO⟩)).1 hf.1.continuousAt)
    (continuousAt_extChartAt_symm'' hz), hq ▸ (h3.congr_of_eventuallyEq h4).hasFDerivWithinAt⟩
  simp [mul_comm]

end BareCurves
