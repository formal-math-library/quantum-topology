/-
Simply connected neighbourhoods inside open sets of a manifold.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Simply connected neighbourhoods

Every open set of a space with charts in a normed space contains a simply connected open
neighbourhood of each of its points: the preimage of a small ball of the chart.  The same holds for
a manifold with boundary or corners.

## Main results

* `ModelWithCorners.exists_simplyConnectedSpace_subset`: the neighbourhood.
* `ChartedSpace.exists_simplyConnectedSpace_subset`: the case of charts in a normed space.
-/

open Set

/-- An open set of a manifold with corners contains a simply connected open neighbourhood of each
of its points. -/
theorem ModelWithCorners.exists_simplyConnectedSpace_subset {X E H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H X] {U : Set X} (hU : IsOpen U) {y : X} (hy : y ∈ U) :
    ∃ B, IsOpen B ∧ y ∈ B ∧ B ⊆ U ∧ SimplyConnectedSpace B := by
  set e := chartAt H y
  have hye : y ∈ e.source := mem_chart_source H y
  obtain ⟨O, hO, hOe⟩ := I.isClosedEmbedding.isInducing.isOpen_iff.1
    (e.isOpen_image_of_subset_source (e.open_source.inter hU) inter_subset_left)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO (I (e y))
    (hOe.ge (mem_image_of_mem e ⟨hye, hy⟩))
  have ht : I ⁻¹' Metric.ball (I (e y)) r ⊆ e '' (e.source ∩ U) := fun z hz => hOe.le (hball hz)
  have himage : e '' (e.source ∩ e ⁻¹' (I ⁻¹' Metric.ball (I (e y)) r)) =
      I ⁻¹' Metric.ball (I (e y)) r := by
    rw [image_inter_preimage]
    exact inter_eq_right.2 (ht.trans (image_mono inter_subset_left))
  refine ⟨e.source ∩ e ⁻¹' (I ⁻¹' Metric.ball (I (e y)) r),
    e.isOpen_inter_preimage (Metric.isOpen_ball.preimage I.continuous),
    ⟨hye, Metric.mem_ball_self hr⟩, fun z hz => ?_, ?_⟩
  · obtain ⟨w, hw, hwz⟩ := ht hz.2
    exact e.injOn hw.1 hz.1 hwz ▸ hw.2
  · have := ((convex_ball (I (e y)) r).inter I.convex_range).contractibleSpace
      ⟨_, Metric.mem_ball_self hr, mem_range_self _⟩
    have := (((e.homeomorphOfImageSubsetSource inter_subset_left himage).trans
      (I.isClosedEmbedding.isEmbedding.homeomorphImage _)).trans
        (Homeomorph.setCongr image_preimage_eq_inter_range)).contractibleSpace
    infer_instance

/-- An open set of a space with charts in a normed space contains a simply connected open
neighbourhood of each of its points. -/
theorem ChartedSpace.exists_simplyConnectedSpace_subset {X : Type*} (E : Type*)
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X] {U : Set X}
    (hU : IsOpen U) {y : X} (hy : y ∈ U) :
    ∃ B, IsOpen B ∧ y ∈ B ∧ B ⊆ U ∧ SimplyConnectedSpace B :=
  (modelWithCornersSelf ℝ E).exists_simplyConnectedSpace_subset hU hy
