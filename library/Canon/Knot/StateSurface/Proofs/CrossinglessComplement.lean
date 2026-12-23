/-
The complement of the state surface of a connected diagram without crossings.
-/
import Canon.Knot.StateSurface.Proofs.CrossinglessDiagram
import Canon.Lemmas.SkeinStructure.StateSurface.FlatDiscComplement

/-!
# Complements of crossingless state surfaces

The all-`A` state surface of a connected diagram without crossings is a flat disc, so its
complement in the sphere is simply connected.

## Main results

* `SkeinStructure.StateSurface.simplyConnectedSpace_compl_of_crossingless`
-/

open scoped Manifold
open Set Metric Topology

namespace SkeinStructure.StateSurface

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The state surface of a connected diagram without crossings is the image of the flat closed
disc under an open embedding in the sphere. -/
theorem exists_chart_of_crossingless (h : P.Presents o D) (hc : P.IsConnected)
    (hn : P.numCrossings = 0) (hF : D.IsAllAStateSurface L F) :
    ∃ e : ℂ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding e ∧
      e '' (closedBall (0 : ℂ) 1 ×ˢ {0}) = Knot.stereoInv '' F := by
  obtain ⟨Δ', hΔ', hF', -⟩ := exists_embedding_ball_of_crossingless h hc hn hF
  obtain ⟨-, hx⟩ := eq_one_of_isConnected_of_numCrossings_eq_zero h hc hn
  obtain ⟨-, φ, a, b, -, -, -, m, Δ, hΔ, hchart, hdisj, -, -, -, hFeq⟩ := hF
  have : IsEmpty D.crossings := isEmpty_coe_sort.2 hx
  simp only [iUnion_of_empty, union_empty] at hFeq
  obtain ⟨j, hj⟩ : ∃ j, F = range (Δ j) := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (show Δ' ⟨0, by simp⟩ ∈ ⋃ j, range (Δ j) from
      hFeq ▸ hF' ▸ mem_range_self _)
    refine ⟨j, subset_antisymm ?_ (hFeq ▸ subset_iUnion (fun j => range (Δ j)) j)⟩
    intro x hx
    by_contra hxj
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hFeq ▸ hx)
    have hcl : ∀ i, IsClosed (range (Δ i)) := fun i =>
      (isCompact_range (hΔ i).continuous).isClosed
    have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.connectedSpace
        ((convex_closedBall _ _).isConnected (nonempty_closedBall.2 zero_le_one))
    have hconn : IsPreconnected F := hF' ▸ isPreconnected_range hΔ'.continuous
    obtain ⟨y, -, hyj, hy⟩ := isPreconnected_closed_iff.1 hconn (range (Δ j))
      (⋃ i : {i // i ≠ j}, range (Δ i)) (hcl j) (isClosed_iUnion_of_finite fun i => hcl i.1)
      (fun y hy => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hFeq ▸ hy)
        by_cases hij : i = j
        · exact .inl (hij ▸ hi)
        · exact .inr (mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩))
      ⟨_, hF' ▸ mem_range_self _, hj⟩
      ⟨x, hx, mem_iUnion.2 ⟨⟨k, fun hkj => hxj (hkj ▸ hk)⟩, hk⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact Set.disjoint_left.1 (hdisj i.2.symm) hyj hi
  obtain ⟨e, he, hez⟩ := hchart j
  refine ⟨Knot.stereoInv ∘ e, Knot.isOpenEmbedding_stereoInv.comp he, ?_⟩
  rw [image_comp, hj]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩
    exact ⟨⟨z, hz⟩, (hez ⟨z, hz⟩).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, 0), ⟨z.2, rfl⟩, hez z⟩

/-- The complement in the sphere of the state surface of a connected diagram without crossings is
simply connected. -/
theorem simplyConnectedSpace_compl_of_crossingless (h : P.Presents o D) (hc : P.IsConnected)
    (hn : P.numCrossings = 0) (hF : D.IsAllAStateSurface L F) :
    SimplyConnectedSpace ↥(Knot.stereoInv '' F)ᶜ := by
  obtain ⟨e, he, heF⟩ := exists_chart_of_crossingless h hc hn hF
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  rw [← heF]
  exact simplyConnectedSpace_compl_flatDisc he

end SkeinStructure.StateSurface
