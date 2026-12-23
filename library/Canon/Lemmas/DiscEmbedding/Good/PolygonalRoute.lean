/-
Polygonal routes in open connected sets.
-/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen

/-!
# Polygonal routes

In an open preconnected subset of a normed space any two points are joined in a union of finitely
many segments of the subset, and such a union is compact.

## Main results

* `DiscEmbedding.exists_segments_joinedIn`: two points are joined by finitely many segments.
-/

open Set Metric Filter Topology

namespace DiscEmbedding

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite union of segments is compact. -/
theorem isCompact_biUnion_segment {T : Set (F × F)} (hT : T.Finite) :
    IsCompact (⋃ p ∈ T, segment ℝ p.1 p.2) :=
  hT.isCompact_biUnion fun p _ => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)

/-- A segment joins its ends. -/
theorem joinedIn_segment (x y : F) : JoinedIn (segment ℝ x y) x y :=
  ((convex_segment x y).isPathConnected ⟨x, left_mem_segment ℝ x y⟩).joinedIn _
    (left_mem_segment ℝ x y) _ (right_mem_segment ℝ x y)

/-- **Polygonal routes.**  Two points of an open preconnected set are joined in a union of
finitely many segments inside it. -/
theorem exists_segments_joinedIn {U : Set F} (hU : IsOpen U) (hc : IsPreconnected U) {x y : F}
    (hx : x ∈ U) (hy : y ∈ U) :
    ∃ T : Set (F × F), T.Finite ∧ (∀ p ∈ T, segment ℝ p.1 p.2 ⊆ U) ∧
      JoinedIn (⋃ p ∈ T, segment ℝ p.1 p.2) x y := by
  refine hc.induction₂ (P := fun a b => ∃ T : Set (F × F), T.Finite ∧
    (∀ p ∈ T, segment ℝ p.1 p.2 ⊆ U) ∧ JoinedIn (⋃ p ∈ T, segment ℝ p.1 p.2) a b) ?_ ?_ ?_ hx hy
  · intro a ha
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU a ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hε)] with b hb
    refine ⟨{(a, b)}, finite_singleton _, fun p hp => ?_, ?_⟩
    · rw [mem_singleton_iff.1 hp]
      exact ((convex_ball a ε).segment_subset (mem_ball_self hε) hb).trans hball
    · rw [biUnion_singleton]
      exact joinedIn_segment a b
  · rintro a b c - - - ⟨S, hS, hSU, hab⟩ ⟨T, hT, hTU, hbc⟩
    refine ⟨S ∪ T, hS.union hT, fun p hp => hp.elim (hSU p) (hTU p), ?_⟩
    rw [biUnion_union]
    exact (hab.mono subset_union_left).trans (hbc.mono subset_union_right)
  · rintro a b - - ⟨T, hT, hTU, hab⟩
    exact ⟨T, hT, hTU, hab.symm⟩

end DiscEmbedding
