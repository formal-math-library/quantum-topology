import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Finite coverings of compact manifolds with boundary

The total space of a covering of a Hausdorff space is Hausdorff; the total space of a regular
covering with finite group of a compact space is compact; and the charts of a manifold lift
to the total space of a covering, which is therefore locally homeomorphic to the same model
space, with boundary points over the boundary points.

## Main results

* `IsCoveringMap.t2Space`: a covering space of a Hausdorff space is Hausdorff.
* `IsQuotientCoveringMap.isClosedMap_of_finite`, `IsQuotientCoveringMap.compactSpace_of_finite`:
  a quotient covering map with finite group is closed, and its total space is compact when the
  base is.
* `IsCoveringMap.exists_isOpenEmbedding_chartAt`: a chart of the base, composed with the
  projection, is an open embedding of a neighbourhood of a given point of the total space.
* `IsCoveringMap.exists_isOpenEmbedding_halfSpace_boundary`: over a boundary point of a manifold
  with boundary, such a lifted chart sends a point to the boundary plane of the half space.
-/

open Set Topology

open scoped Manifold

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- The total space of a covering of a Hausdorff space is Hausdorff: two points of one fibre
are separated because a covering map is separated, two points of different fibres by the
preimages of disjoint neighbourhoods of their images. -/
theorem IsCoveringMap.t2Space [T2Space X] (hp : IsCoveringMap p) : T2Space E := by
  refine ⟨fun y₁ y₂ hne => ?_⟩
  by_cases h : p y₁ = p y₂
  · exact hp.isSeparatedMap y₁ y₂ h hne
  · obtain ⟨u, v, hu, hv, h₁, h₂, huv⟩ := t2_separation h
    exact ⟨p ⁻¹' u, p ⁻¹' v, hu.preimage hp.continuous, hv.preimage hp.continuous, h₁, h₂,
      huv.preimage p⟩

namespace IsQuotientCoveringMap

variable {G : Type*} [Group G] [MulAction G E]

/-- A quotient covering map with finite group is a closed map: the saturation of a closed set
is the union of its finitely many translates. -/
theorem isClosedMap_of_finite [Finite G] (hp : IsQuotientCoveringMap p G) : IsClosedMap p := by
  have := hp.toContinuousConstSMul
  intro C hC
  rw [← hp.toIsQuotientMap.isClosed_preimage]
  have h : p ⁻¹' (p '' C) = ⋃ g : G, (fun e => g • e) '' C := by
    ext e
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨c, hc, hce⟩
      obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hce.symm
      exact ⟨g, c, hc, rfl⟩
    · rintro ⟨g, c, hc, rfl⟩
      exact ⟨c, hc, (hp.map_smul g).symm⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun g => (Homeomorph.smul g).isClosedMap C hC

/-- The total space of a quotient covering map with finite group over a compact space is
compact: the map is closed with finite fibres, hence proper. -/
theorem compactSpace_of_finite [Finite G] [CompactSpace X] (hp : IsQuotientCoveringMap p G) :
    CompactSpace E := by
  have hproper : IsProperMap p := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.2
      ⟨hp.continuous, hp.isClosedMap_of_finite, fun x => ?_⟩
    by_cases hx : (p ⁻¹' {x}).Nonempty
    · obtain ⟨e, he⟩ := hx
      have h : p ⁻¹' {x} = range fun g : G => g • e := by
        ext e'
        constructor
        · intro he'
          obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1
            ((mem_singleton_iff.1 he').trans (mem_singleton_iff.1 he).symm)
          exact ⟨g, rfl⟩
        · rintro ⟨g, rfl⟩
          exact (hp.map_smul g).trans he
      rw [h]
      exact (finite_range _).isCompact
    · rw [not_nonempty_iff_eq_empty.1 hx]
      exact isCompact_empty
  exact ⟨by simpa using hproper.isCompact_preimage isCompact_univ⟩

end IsQuotientCoveringMap

/-- **Charts lift to a covering space.**  Let `p : E → X` be a covering map onto a space with
charts in a model space `H`.  Every point `y` of `E` has an open neighbourhood `U` that `p`
maps into the domain of the chart at `p y`, and on which this chart composed with `p` is an
open embedding into `H`. -/
theorem IsCoveringMap.exists_isOpenEmbedding_chartAt (H : Type*) [TopologicalSpace H]
    [ChartedSpace H X] (hp : IsCoveringMap p) (y : E) :
    ∃ U : Set E, IsOpen U ∧ y ∈ U ∧
      IsOpenEmbedding fun u : U => chartAt H (p y) (p u) := by
  obtain ⟨e, hye, rfl⟩ := hp.isLocalHomeomorph y
  refine ⟨(e.trans (chartAt H (e y))).source, (e.trans (chartAt H (e y))).open_source,
    ⟨hye, mem_chart_source H (e y)⟩, ?_⟩
  exact (e.trans (chartAt H (e y))).isOpenEmbedding_restrict

/-- **Boundary points lift to a covering space.**  Let `p : E → X` be a surjective covering
map onto a manifold with boundary modelled on the half space of `ℝⁿ`, with non-empty
boundary.  Then some open subset of `E` has an open embedding into the half space which sends
one of its points to the boundary plane. -/
theorem IsCoveringMap.exists_isOpenEmbedding_halfSpace_boundary {n : ℕ} [NeZero n]
    [ChartedSpace (EuclideanHalfSpace n) X] (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    (hb : ((𝓡∂ n).boundary X).Nonempty) :
    ∃ (U : Set E) (φ : U → EuclideanHalfSpace n) (y : U),
      IsOpen U ∧ IsOpenEmbedding φ ∧ (φ y).1 0 = 0 := by
  obtain ⟨x, hx⟩ := hb
  obtain ⟨y, rfl⟩ := hsurj x
  obtain ⟨U, hU, hyU, hemb⟩ := hp.exists_isOpenEmbedding_chartAt (EuclideanHalfSpace n) y
  refine ⟨U, _, ⟨y, hyU⟩, hU, hemb, ?_⟩
  have h1 : extChartAt (𝓡∂ n) (p y) (p y) ∈ frontier (range (𝓡∂ n)) :=
    (𝓡∂ n).isBoundaryPoint_iff.1 hx
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h1
  exact h1.symm
