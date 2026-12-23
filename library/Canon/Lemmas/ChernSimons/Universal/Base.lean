/-
The orbit space of frames as a manifold.
-/
import Canon.Lemmas.ChernSimons.Universal.Slice
import Canon.Lemmas.VonNeumann.Separability
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The base of the universal frames

The orbit space of the frames of a compact group is Hausdorff, second countable for a separable
Hilbert space, and a manifold on the common model of the slices, with the invariant slice
coordinates as charts.  Its projection is smooth.

## Main definitions and results

* `frameBase R K`: the orbit space, with projection `frameProj R K`.
* `frameChart F₀`: the chart given by the slice at `F₀`.
* `contMDiff_frameProj`, `contMDiff_frameBase_iff`: the projection and maps out of the base.
* `finiteDimensional_frameModel`: the base of a finite-dimensional space is finite-dimensional.
-/

open ContinuousLinearMap MulOpposite Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] (R : FrameRep I G) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K]

/-- The orbit space of the frames. -/
def frameBase : Type :=
  Quotient (MulAction.orbitRel Gᵐᵒᵖ (FrameSpace R K))

instance : TopologicalSpace (frameBase R K) :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel Gᵐᵒᵖ (FrameSpace R K))))

instance [CompactSpace G] : T2Space (frameBase R K) :=
  inferInstanceAs (T2Space (Quotient (MulAction.orbitRel Gᵐᵒᵖ (FrameSpace R K))))

instance [SecondCountableTopology K] : SecondCountableTopology (frameBase R K) :=
  ContinuousConstSMul.secondCountableTopology

/-- The base of the frames of `ℓ²` is second countable. -/
instance : SecondCountableTopology (frameBase R EllTwo) :=
  have : TopologicalSpace.SeparableSpace EllTwo := OperatorSeparability.separableSpace_lp ℕ
  have : SecondCountableTopology EllTwo := UniformSpace.secondCountable_of_separable EllTwo
  inferInstance

/-- The orbit of a frame. -/
def frameProj (F : FrameSpace R K) : frameBase R K :=
  Quotient.mk _ F

/-- The projection is continuous. -/
theorem continuous_frameProj : Continuous (frameProj R K) :=
  continuous_quotient_mk'

/-- The projection is a quotient map. -/
theorem isQuotientMap_frameProj : IsQuotientMap (frameProj R K) :=
  isQuotientMap_quotient_mk'

/-- The projection is onto. -/
theorem surjective_frameProj : Surjective (frameProj R K) :=
  Quotient.mk_surjective

/-- The finite-dimensional model of the base of a finite-dimensional space. -/
theorem finiteDimensional_frameModel [FiniteDimensional ℂ K] :
    FiniteDimensional ℝ (frameModel R K) :=
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
    FiniteDimensional.complexToReal _
  inferInstance

variable {R K}

/-- The projection forgets the action. -/
@[simp]
theorem frameProj_smul (g : Gᵐᵒᵖ) (F : FrameSpace R K) :
    frameProj R K (g • F) = frameProj R K F :=
  Quotient.sound ⟨g, rfl⟩

/-- The representative of an orbit is a translate. -/
theorem exists_out_eq (F : FrameSpace R K) :
    ∃ g : G, Quotient.out (s := MulAction.orbitRel Gᵐᵒᵖ (FrameSpace R K))
      (frameProj R K F) = op g • F := by
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact
    (Quotient.out_eq (s := MulAction.orbitRel Gᵐᵒᵖ (FrameSpace R K)) (frameProj R K F)))
  exact ⟨unop g, hg.symm⟩

variable [FiniteDimensional ℝ E] [CompactSpace G]

omit [FiniteDimensional ℝ E] in
/-- The orbit chosen in the slice domain. -/
theorem out_mem_sliceDomain_iff (F₀ F : FrameSpace R K) :
    Quotient.out (s := MulAction.orbitRel Gᵐᵒᵖ (FrameSpace R K)) (frameProj R K F) ∈
      F₀.sliceDomain ↔ F ∈ F₀.sliceDomain := by
  obtain ⟨g, hg⟩ := exists_out_eq F
  rw [hg]
  exact FrameSpace.smul_mem_sliceDomain_iff g

/-- The coordinates of an orbit. -/
theorem chartFun_out {F₀ F : FrameSpace R K} (hF : F ∈ F₀.sliceDomain) :
    F₀.chartFun (Quotient.out (s := MulAction.orbitRel Gᵐᵒᵖ (FrameSpace R K))
      (frameProj R K F)) = F₀.chartFun F := by
  obtain ⟨g, hg⟩ := exists_out_eq F
  rw [hg, FrameSpace.chartFun_smul hF]

/-- The chart of the orbit space given by the slice at `F₀`. -/
def frameChart (F₀ : FrameSpace R K) :
    OpenPartialHomeomorph (frameBase R K) (frameModel R K) where
  toFun b := F₀.chartFun (Quotient.out b)
  invFun y := frameProj R K (F₀.slicePoint y)
  source := {b | Quotient.out b ∈ F₀.sliceDomain}
  target := F₀.chartTarget
  map_source' _ hb := FrameSpace.chartFun_mem_chartTarget hb
  map_target' y hy := (out_mem_sliceDomain_iff F₀ _).2 (FrameSpace.slicePoint_mem hy).1
  left_inv' b hb := by
    rw [FrameSpace.slicePoint_chartFun hb, FrameSpace.sliceRep, frameProj_smul]
    exact Quotient.out_eq b
  right_inv' y hy := by
    rw [chartFun_out (FrameSpace.slicePoint_mem hy).1, FrameSpace.chartFun_slicePoint hy]
  open_source := by
    refine (isQuotientMap_frameProj R K).isOpen_preimage.1 ?_
    convert FrameSpace.isOpen_sliceDomain F₀
    exact Set.ext fun F => out_mem_sliceDomain_iff F₀ F
  open_target := FrameSpace.isOpen_chartTarget F₀
  continuousOn_toFun := by
    have ho : IsOpen {b : frameBase R K | Quotient.out b ∈ F₀.sliceDomain} := by
      refine (isQuotientMap_frameProj R K).isOpen_preimage.1 ?_
      convert FrameSpace.isOpen_sliceDomain F₀
      exact Set.ext fun F => out_mem_sliceDomain_iff F₀ F
    rw [(isQuotientMap_frameProj R K).continuousOn_isOpen_iff ho]
    exact ((FrameSpace.contMDiffOn_chartFun F₀).continuousOn.congr fun F hF => chartFun_out hF).mono
      fun F hF => (out_mem_sliceDomain_iff F₀ F).1 hF
  continuousOn_invFun :=
    (continuous_frameProj R K).comp_continuousOn (FrameSpace.contMDiffOn_slicePoint F₀).continuousOn

/-- An orbit lies in the chart exactly when its frames lie in the slice domain. -/
theorem frameProj_mem_frameChart_source {F₀ F : FrameSpace R K} :
    frameProj R K F ∈ (frameChart F₀).source ↔ F ∈ F₀.sliceDomain :=
  out_mem_sliceDomain_iff F₀ F

/-- The chart at the projection of a frame reads its invariant coordinates. -/
theorem frameChart_frameProj {F₀ F : FrameSpace R K} (hF : F ∈ F₀.sliceDomain) :
    frameChart F₀ (frameProj R K F) = F₀.chartFun F :=
  chartFun_out hF

/-- The inverse chart projects the point of the slice. -/
theorem frameChart_symm_apply (F₀ : FrameSpace R K) (y : frameModel R K) :
    (frameChart F₀).symm y = frameProj R K (F₀.slicePoint y) :=
  rfl

instance : ChartedSpace (frameModel R K) (frameBase R K) where
  atlas := range frameChart
  chartAt b := frameChart (Quotient.out b)
  mem_chart_source _ := FrameSpace.mem_sliceDomain_self _
  chart_mem_atlas _ := mem_range_self _

/-- The transition between two slices is smooth. -/
theorem contDiffOn_frameChart_transition (F₁ F₂ : FrameSpace R K) :
    ContDiffOn ℝ ∞ ((frameChart F₁).symm ≫ₕ frameChart F₂)
      ((frameChart F₁).symm ≫ₕ frameChart F₂).source := by
  have hm : MapsTo F₁.slicePoint ((frameChart F₁).symm ≫ₕ frameChart F₂).source F₂.sliceDomain :=
    fun y hy => (out_mem_sliceDomain_iff F₂ _).1 hy.2
  have h : ContMDiffOn 𝓘(ℝ, frameModel R K) 𝓘(ℝ, frameModel R K) ∞ (F₂.chartFun ∘ F₁.slicePoint)
      ((frameChart F₁).symm ≫ₕ frameChart F₂).source :=
    (FrameSpace.contMDiffOn_chartFun F₂).comp
      ((FrameSpace.contMDiffOn_slicePoint F₁).mono fun y hy => hy.1) hm
  exact (contMDiffOn_iff_contDiffOn.1 h).congr fun y hy => frameChart_frameProj (hm hy)

instance : IsManifold 𝓘(ℝ, frameModel R K) ∞ (frameBase R K) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨F₁, rfl⟩ := he
  obtain ⟨F₂, rfl⟩ := he'
  simpa using contDiffOn_frameChart_transition F₁ F₂

/-- The slice charts are charts of the manifold. -/
theorem frameChart_mem_maximalAtlas (F₀ : FrameSpace R K) :
    frameChart F₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, frameModel R K) ∞ (frameBase R K) :=
  IsManifold.subset_maximalAtlas (mem_range_self F₀)

/-- The projection is smooth. -/
theorem contMDiff_frameProj :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, frameModel R K) ∞ (frameProj R K) := by
  intro F
  have hd := FrameSpace.mem_sliceDomain_self F
  have h : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, frameModel R K) ∞
      (fun F' => (frameChart F).symm (F.chartFun F')) F.sliceDomain :=
    (contMDiffOn_symm_of_mem_maximalAtlas (frameChart_mem_maximalAtlas F)).comp
      (FrameSpace.contMDiffOn_chartFun F) fun F' hF' => FrameSpace.chartFun_mem_chartTarget hF'
  refine (h.contMDiffAt ((FrameSpace.isOpen_sliceDomain F).mem_nhds hd)).congr_of_eventuallyEq ?_
  filter_upwards [(FrameSpace.isOpen_sliceDomain F).mem_nhds hd] with F' hF'
  rw [frameChart_symm_apply, FrameSpace.slicePoint_chartFun hF', FrameSpace.sliceRep, frameProj_smul]

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- A map out of the base is smooth exactly when its composite with the projection is. -/
theorem contMDiff_frameBase_iff {f : frameBase R K → N} :
    ContMDiff 𝓘(ℝ, frameModel R K) IN ∞ f ↔
      ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) IN ∞ (f ∘ frameProj R K) := by
  refine ⟨fun h => h.comp contMDiff_frameProj, fun h b => ?_⟩
  have hb : b ∈ (frameChart (Quotient.out b)).source := FrameSpace.mem_sliceDomain_self _
  have h' : ContMDiffOn 𝓘(ℝ, frameModel R K) IN ∞
      (fun b' => f (frameProj R K ((Quotient.out b).slicePoint
        (frameChart (Quotient.out b) b')))) (frameChart (Quotient.out b)).source :=
    h.comp_contMDiffOn ((FrameSpace.contMDiffOn_slicePoint _).comp
      (contMDiffOn_of_mem_maximalAtlas (frameChart_mem_maximalAtlas _))
      fun b' hb' => (frameChart (Quotient.out b)).map_source hb')
  refine (h'.contMDiffAt ((frameChart _).open_source.mem_nhds hb)).congr_of_eventuallyEq ?_
  filter_upwards [(frameChart (Quotient.out b)).open_source.mem_nhds hb] with b' hb'
  rw [← frameChart_symm_apply, (frameChart (Quotient.out b)).left_inv hb']

end ChernSimons.Universal
