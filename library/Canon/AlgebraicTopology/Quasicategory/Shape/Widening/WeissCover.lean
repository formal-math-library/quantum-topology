import Canon.AlgebraicTopology.Quasicategory.Shape
import Mathlib.Topology.Order.UpperLowerSetTopology

namespace ShapeWideningProbe.WeissCover

open Set Topology

/-- The initial segments `{k | k < n}` of `ℕ`, with the lower-set topology, form a Weiss cover. -/
theorem isWeissCover_lowerSet_nat :
    TopologicalSpace.IsWeissCover
      (Set.range fun n : ℕ =>
        (WithLowerSet.ofLowerSet ⁻¹' Set.Iio n : Set (WithLowerSet ℕ))) := by
  refine ⟨?_, fun S => ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [Topology.IsLowerSet.isOpen_iff_isLowerSet]
    intro a b hba ha
    exact lt_of_le_of_lt (α := ℕ) hba ha
  · refine ⟨_, ⟨(S.image WithLowerSet.ofLowerSet).sup id + 1, rfl⟩, fun x hx => ?_⟩
    exact Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_image_of_mem WithLowerSet.ofLowerSet hx))

/-- No member of that cover is the whole space: `n` itself is not in `{k | k < n}`. -/
theorem lowerSet_nat_cover_members_proper (n : ℕ) :
    (WithLowerSet.ofLowerSet ⁻¹' Set.Iio n : Set (WithLowerSet ℕ)) ≠ Set.univ := by
  intro h
  have hn : WithLowerSet.toLowerSet n ∈
      (WithLowerSet.ofLowerSet ⁻¹' Set.Iio n : Set (WithLowerSet ℕ)) := by
    rw [h]
    exact Set.mem_univ _
  exact lt_irrefl n hn

/-- `ℕ` with the lower-set topology is not Hausdorff, so it is not a manifold: every open set
that contains `1` contains `0`. -/
theorem not_t2Space_lowerSet_nat : ¬ T2Space (WithLowerSet ℕ) := by
  intro _
  have hne : WithLowerSet.toLowerSet (0 : ℕ) ≠ WithLowerSet.toLowerSet 1 := by
    intro h
    exact absurd (WithLowerSet.toLowerSet_inj.mp h) (by decide)
  obtain ⟨U, V, _, hV, h0, h1, hUV⟩ := t2_separation hne
  rw [Topology.IsLowerSet.isOpen_iff_isLowerSet] at hV
  have h0V : WithLowerSet.toLowerSet (0 : ℕ) ∈ V :=
    hV (WithLowerSet.toLowerSet_le_iff.2 (Nat.zero_le 1)) h1
  exact Set.disjoint_left.mp hUV h0 h0V

/-- The printed case: on the manifold `ℝ`, the balls `B(0, n)` form a Weiss cover. -/
theorem isWeissCover_real_balls :
    TopologicalSpace.IsWeissCover (Set.range fun n : ℕ => Metric.ball (0 : ℝ) n) := by
  refine ⟨?_, fun S => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact Metric.isOpen_ball
  · obtain ⟨r, hr⟩ :=
      (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp S.finite_toSet.isBounded
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact ⟨_, ⟨n, rfl⟩, hr.trans (Metric.ball_subset_ball hn.le)⟩

end ShapeWideningProbe.WeissCover
