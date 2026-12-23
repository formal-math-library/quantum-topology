import Canon.Lemmas.ComplementaryLemmas.PinnedGraph.Annulus
import Canon.Lemmas.Links3.Manifold.LocalCycleClass
import Canon.Manifold.Orientation.Euclidean
import Canon.Published3.Manifold.TopologicalOrientation
import Canon.TopManifold.OrientationPreserving

/-!
# The first axis of space

The unit ball of `ℝ³` is a ball around the origin which the first axis meets in the rays to the
poles, and it has the orientation of `ℝ³`.
-/

open AlgebraicTopology Set Topology TopManifold

namespace ComplementaryLemmas.PinnedGraph

/-- The first axis meets the ball in the rays to the poles. -/
theorem axis_inter_closedBall :
    {x : EuclideanSpace ℝ (Fin 3) | x 1 = 0 ∧ x 2 = 0} ∩ id '' Metric.closedBall 0 1 =
      id '' {x | ‖x‖ ≤ 1 ∧ ∃ j, ∃ t : ℝ, 0 ≤ t ∧
        x = t • (pole j : EuclideanSpace ℝ (Fin 3))} := by
  rw [image_id, image_id]
  ext x
  rw [mem_inter_iff, mem_closedBall_zero_iff, and_comm]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨j, t, _, h⟩ => ?_⟩
  · rcases le_total 0 (x 0) with h0 | h0
    · exact ⟨0, x 0, h0, by ext i; fin_cases i <;> simp [pole, h1, h2]⟩
    · exact ⟨1, -x 0, by linarith, by ext i; fin_cases i <;> simp [pole, h1, h2]⟩
  · rw [h]
    simp [pole]

/-- The orientation of `ℝ³` in local homology; the identity preserves it on every set. -/
theorem exists_orientation_preservesOn_id : ∃ μ : Orientation 3 (EuclideanSpace ℝ (Fin 3)),
    Published3.IsTopologicalOrientation (Manifold.Orientation.euclidean 3) μ ∧
      ∀ U, μ.PreservesOn μ id U := by
  obtain ⟨μ, hμ⟩ := Published3.exists_orientation_eq_relChainClass
    finrank_euclideanSpace_fin three_ne_zero (Manifold.Orientation.euclidean 3)
  refine ⟨μ, hμ, fun U => ⟨fun x _ => x.2, continuous_subtype_val, Subtype.val_injective,
    fun x => ?_⟩⟩
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _
    ((isOpen_interior (s := U)).preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
      x 3).2 (μ.toFun x.1).val
  exact ⟨α, hα, hα⟩

end ComplementaryLemmas.PinnedGraph
