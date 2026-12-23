/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean
  Copyright (c) 2023 Michael Rothgang. Authors: Michael Rothgang, Ben Eltschig
-/
import Canon.Geometry.Manifold.Bordism.NormalSide.Prelude
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.SmoothEmbedding

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace NormalSide

open ModelWithCorners OpenPartialHomeomorph IsManifold

section Chart

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞} [IsManifold I n M] {e e' : OpenPartialHomeomorph M H} {x : M}

/-- For two charts of the maximal atlas around `x`, if the first sends `x` to the interior of its
extended target, so does the second. -/
theorem mem_interior_of_mem_maximalAtlas (hn : n ≠ 0) (he : e ∈ maximalAtlas I n M)
    (he' : e' ∈ maximalAtlas I n M) (hex : x ∈ e.source) (hex' : x ∈ e'.source)
    (hx : e.extend I x ∈ interior (e.extend I).target) :
    e'.extend I x ∈ interior (e'.extend I).target := by
  let φ := I.extendCoordChange e e'
  have hφ : ContDiffOn ℝ n φ φ.source := contDiffOn_extendCoordChange he he'
  suffices h : Function.Surjective (fderivWithin ℝ φ φ.source (e.extend I x)) →
      e'.extend I x ∈ interior (range I) by
    refine e'.mem_interior_extend_target (by simp [hex']) <| h ?_
    exact (isInvertible_fderivWithin_extendCoordChange hn he he' <| by simp [hex, hex']).surjective
  intro hφx'
  have hφx : φ.source ∈ 𝓝 (e.extend I x) := by
    simp_rw [φ, extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
      Filter.inter_mem_iff, mem_interior_iff_mem_nhds.1 hx, true_and, e'.extend_source]
    exact e.extend_preimage_mem_nhds hex <| e'.open_source.mem_nhds hex'
  rw [fderivWithin_of_mem_nhds hφx] at hφx'
  rw [show e'.extend I x = φ (e.extend I x) by simp [φ, hex]]
  have hφd := (hφ.differentiableOn hn _ (by simp [φ, hex, hex'])).differentiableAt hφx
  exact hφd.mem_interior_convex_of_surjective_fderiv hφx I.convex_range I.isClosed_range
    I.nonempty_interior (φ.mapsTo.mono_right <| by simp [φ, inter_assoc]) hφx'

/-- A point is an interior point iff a chart of the maximal atlas around it sends it to the
interior of the range of the model. -/
theorem isInteriorPoint_iff_of_mem_maximalAtlas (hn : n ≠ 0) (he : e ∈ maximalAtlas I n M)
    (hx : x ∈ e.source) : I.IsInteriorPoint x ↔ e.extend I x ∈ interior (range I) := by
  rw [isInteriorPoint_iff]
  constructor
  · intro h
    exact interior_mono e.extend_target_subset_range (mem_interior_of_mem_maximalAtlas hn
      (chart_mem_maximalAtlas x) he (mem_chart_source H x) hx h)
  · intro h
    exact mem_interior_of_mem_maximalAtlas hn he (chart_mem_maximalAtlas x) hx
      (mem_chart_source H x) (e.mem_interior_extend_target (e.map_source hx) h)

end Chart

section Half

variable {k m : ℕ} {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓡 m).prod (𝓡∂ 1)) ∞ M]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]

/-- A point of the model space lies in the interior of the range of the half-space model iff its
last coordinate is positive. -/
theorem mem_interior_range_iff (p : ModelE m) :
    p ∈ interior (range ((𝓡 m).prod (𝓡∂ 1))) ↔ 0 < lastCoord m p := by
  constructor
  · intro h
    by_contra hle
    have hp : lastCoord m p = 0 :=
      le_antisymm (not_lt.1 hle) ((mem_range_iff p).1 (interior_subset h))
    have hout := (eventually_not_mem_range_iff (w := (0, EuclideanSpace.single 0 (-1)))
      (interior_subset h)).2 ⟨hp, by simp [lastCoord_apply]⟩
    have hc : Tendsto (fun t : ℝ => p + t • ((0, EuclideanSpace.single 0 (-1)) : ModelE m))
        (𝓝[>] 0) (𝓝 p) := by
      have : Continuous fun t : ℝ => p + t • ((0, EuclideanSpace.single 0 (-1)) : ModelE m) := by
        fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    obtain ⟨t, h1, h2⟩ := (hout.and (hc.eventually (isOpen_interior.mem_nhds h))).exists
    exact h1 (interior_subset h2)
  · intro h
    exact interior_maximal (fun v hv => (mem_range_iff v).2 (le_of_lt hv))
      (isOpen_lt continuous_const (lastCoord m).continuous) h

/-- In a chart of the maximal atlas, a point is a boundary point iff its image has last
coordinate `0`. -/
theorem mem_boundary_iff_of_mem_maximalAtlas {e : OpenPartialHomeomorph M
      (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1))}
    (he : e ∈ maximalAtlas ((𝓡 m).prod (𝓡∂ 1)) ∞ M) {x : M} (hx : x ∈ e.source) :
    x ∈ ((𝓡 m).prod (𝓡∂ 1)).boundary M ↔ lastCoord m (e.extend ((𝓡 m).prod (𝓡∂ 1)) x) = 0 := by
  have hr : 0 ≤ lastCoord m (e.extend ((𝓡 m).prod (𝓡∂ 1)) x) := by
    rw [← mem_range_iff, e.extend_coe]
    exact mem_range_self _
  change ((𝓡 m).prod (𝓡∂ 1)).IsBoundaryPoint x ↔ _
  rw [isBoundaryPoint_iff_not_isInteriorPoint,
    isInteriorPoint_iff_of_mem_maximalAtlas (by simp) he hx, mem_interior_range_iff]
  constructor
  · intro h
    exact le_antisymm (not_lt.1 h) hr
  · intro h
    rw [h]
    exact lt_irrefl 0

/-- Along an immersion from a boundaryless manifold into a manifold on the half-space model, the
points that land on the boundary form an open set. -/
theorem isOpen_boundary_preimage {ι : Y → M}
    (hι : Manifold.IsImmersion (𝓡 k) ((𝓡 m).prod (𝓡∂ 1)) ∞ ι) :
    IsOpen (ι ⁻¹' ((𝓡 m).prod (𝓡∂ 1)).boundary M) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨F, _, _, ⟨p⟩⟩ := hι.isImmersionAt y
  obtain ⟨A, hA⟩ := p.property
  set L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    (lastCoord m).comp ((A : _ →L[ℝ] ModelE m).comp (ContinuousLinearMap.inl ℝ _ F))
  have hL : ∀ z ∈ p.domChart.source,
      lastCoord m (p.codChart.extend ((𝓡 m).prod (𝓡∂ 1)) (ι z)) =
        L (p.domChart.extend (𝓡 k) z) := by
    intro z hz
    have hmem : p.domChart.extend (𝓡 k) z ∈ (p.domChart.extend (𝓡 k)).target :=
      (p.domChart.extend (𝓡 k)).map_source (by simpa using hz)
    have := hA hmem
    simp only [Function.comp_apply] at this
    rw [(p.domChart.extend (𝓡 k)).left_inv (by simpa using hz)] at this
    rw [this]
    rfl
  have hnn : ∀ z ∈ p.domChart.source, 0 ≤ L (p.domChart.extend (𝓡 k) z) := by
    intro z hz
    rw [← hL z hz, ← mem_range_iff, p.codChart.extend_coe]
    exact mem_range_self _
  have hL0 : L (p.domChart.extend (𝓡 k) y) = 0 := by
    rw [← hL y p.mem_domChart_source]
    exact (mem_boundary_iff_of_mem_maximalAtlas p.codChart_mem_maximalAtlas
      p.mem_codChart_source).1 hy
  have hzero : L = 0 := by
    have hmin : IsLocalMin (fun u => L u) (p.domChart.extend (𝓡 k) y) := by
      have hnhds : (p.domChart.extend (𝓡 k)).target ∈ 𝓝 (p.domChart.extend (𝓡 k) y) :=
        p.domChart.isOpen_extend_target.mem_nhds
          ((p.domChart.extend (𝓡 k)).map_source (by simpa using p.mem_domChart_source))
      filter_upwards [hnhds] with u hu
      rw [hL0]
      have hs := (p.domChart.extend (𝓡 k)).map_target hu
      rw [p.domChart.extend_source] at hs
      have := hnn _ hs
      rwa [(p.domChart.extend (𝓡 k)).right_inv hu] at this
    have := hmin.fderiv_eq_zero
    rwa [ContinuousLinearMap.fderiv] at this
  filter_upwards [p.domChart.open_source.mem_nhds p.mem_domChart_source] with z hz
  refine (mem_boundary_iff_of_mem_maximalAtlas p.codChart_mem_maximalAtlas
    (p.source_subset_preimage_source hz)).2 ?_
  rw [hL z hz, hzero]
  rfl

end Half

end NormalSide
