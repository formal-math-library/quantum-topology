/-
Punctured neighbourhoods of the points of a surface are connected.
-/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Punctured neighbourhoods of the points of a surface

A point of a manifold of dimension at least two, with any model with corners, has arbitrarily small
neighbourhoods that stay path connected when the point is removed.

## Main result

* `ComplementaryLemmas.CuspEnds.exists_isPathConnected_diff_singleton`
-/

open Set Topology
open scoped Manifold

namespace ComplementaryLemmas.CuspEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex set with inner points in a space of dimension at least two stays path connected when
one point is removed. -/
theorem isPathConnected_diff_singleton (hE : 1 < Module.finrank ℝ E) {C : Set E} (hC : Convex ℝ C)
    (hi : (interior C).Nonempty) (c : E) : IsPathConnected (C \ {c}) := by
  have hline : ∀ a b : E, ∃ d ∈ C, d ∉ line[ℝ, a, b] := fun a b => by
    by_contra! h
    have h1 : affineSpan ℝ C = ⊤ :=
      affineSpan_eq_top_of_nonempty_interior (by rwa [hC.convexHull_eq])
    have h2 : line[ℝ, a, b] = ⊤ := top_le_iff.1 (h1 ▸ affineSpan_le.2 h)
    have h3 := (collinear_pair ℝ a b).finrank_le_one
    rw [← direction_affineSpan, h2, AffineSubspace.direction_top, finrank_top] at h3
    omega
  have hseg : ∀ {a b d : E}, a ∈ C \ {c} → c ∈ line[ℝ, a, b] → d ∈ C → d ∉ line[ℝ, a, b] →
      JoinedIn (C \ {c}) a d := fun {a b d} ha hc hd hdl => by
    refine .of_segment_subset fun z hz => ⟨hC.segment_subset ha.1 hd hz, ?_⟩
    rintro rfl
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, -, ht⟩ := hz
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact ha.2 (by simpa using ht)
    refine hdl ?_
    have h := AffineMap.lineMap_mem t⁻¹ (left_mem_affineSpan_pair ℝ a b) hc
    rw [← ht] at h
    simpa [AffineMap.lineMap_apply, smul_smul, inv_mul_cancel₀ ht0] using h
  refine isPathConnected_iff.2 ⟨?_, fun a ha b hb => ?_⟩
  · obtain ⟨d, hd, hdc⟩ := hline c c
    exact ⟨d, hd, fun h => hdc (h ▸ left_mem_affineSpan_pair ℝ c c)⟩
  · by_cases hc : c ∈ line[ℝ, a, b]
    · obtain ⟨d, hd, hdl⟩ := hline a b
      refine (hseg ha hc hd hdl).trans (hseg hb (b := a) ?_ hd ?_).symm <;>
      · rw [pair_comm]
        assumption
    · exact .of_segment_subset fun z hz => ⟨hC.segment_subset ha.1 hb.1 hz, fun h => hc
        (h ▸ (convexHull_subset_affineSpan _) (by rwa [convexHull_pair]))⟩

/-- **Punctured neighbourhoods are connected**: every neighbourhood of a point of a manifold of
dimension at least two contains one that is path connected without the point. -/
theorem exists_isPathConnected_diff_singleton (hE : 1 < Module.finrank ℝ E) {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (p : M) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ W ⊆ U, W ∈ 𝓝 p ∧ IsPathConnected (W \ {p}) := by
  have h1 : extChartAt I p '' (U ∩ (extChartAt I p).source) ∈ 𝓝[range I] extChartAt I p p := by
    rw [← map_extChartAt_nhds]
    exact Filter.image_mem_map (Filter.inter_mem hU (extChartAt_source_mem_nhds p))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hC : Convex ℝ (Metric.ball (extChartAt I p p) r ∩ range I) :=
    (convex_ball _ _).inter I.convex_range
  have hmem : ∀ v ∈ Metric.ball (extChartAt I p p) r ∩ range I, v ∈ (extChartAt I p).target ∧
      (extChartAt I p).symm v ∈ U := fun v hv => by
    obtain ⟨y, hy, rfl⟩ := hball hv
    exact ⟨(extChartAt I p).map_source hy.2, by rw [(extChartAt I p).left_inv hy.2]; exact hy.1⟩
  have hi : (interior (Metric.ball (extChartAt I p p) r ∩ range I)).Nonempty := by
    rw [interior_inter, Metric.isOpen_ball.interior_eq]
    exact mem_closure_iff_nhds.1 (I.range_subset_closure_interior (mem_range_self _)) _
      (Metric.ball_mem_nhds _ hr)
  refine ⟨(extChartAt I p).symm '' (Metric.ball (extChartAt I p p) r ∩ range I), ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hmem v hv).2
  · filter_upwards [extChartAt_source_mem_nhds (I := I) p,
      (continuousAt_extChartAt (I := I) p).preimage_mem_nhds
        (Metric.ball_mem_nhds _ hr)] with y h1 h2
    exact ⟨_, ⟨h2, mem_range_self _⟩, (extChartAt I p).left_inv h1⟩
  · have h2 : (extChartAt I p).symm '' (Metric.ball (extChartAt I p p) r ∩ range I) \ {p} =
        (extChartAt I p).symm ''
          ((Metric.ball (extChartAt I p p) r ∩ range I) \ {extChartAt I p p}) := by
      ext y
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, h⟩
        exact ⟨v, ⟨hv, fun h2 => h (h2 ▸ extChartAt_to_inv (I := I) p)⟩, rfl⟩
      · rintro ⟨v, ⟨hv, h⟩, rfl⟩
        exact ⟨⟨v, hv, rfl⟩, fun h2 => h (((extChartAt I p).right_inv (hmem v hv).1).symm.trans
          (congrArg (extChartAt I p) h2))⟩
    rw [h2]
    exact (isPathConnected_diff_singleton hE hC hi _).image'
      ((continuousOn_extChartAt_symm p).mono fun v hv => (hmem v hv.1).1)

end ComplementaryLemmas.CuspEnds
