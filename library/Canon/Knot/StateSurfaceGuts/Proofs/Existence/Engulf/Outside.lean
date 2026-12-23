/-
The regions outside a submanifold in thin position.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Position
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Cells
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Regions

/-!
# The outside of a thin position

For a fibred submanifold in thin position the closure of the complement has the same frontier and
is again a product in the slabs of height two, so that the same walls cut it into finitely many
balls.  Each of them reaches a side, either in a square of the frontier or as a whole ball of the
cut, and so holds a point of a side off the submanifold.

## Main results

* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_side_mem_compl`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem.ThinPosition

variable {X : Type*} [TopologicalSpace X] {P C : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The closure of the complement is a product in the slabs of height two. -/
theorem slab_mem_closure_compl_iff (T : D.ThinPosition C) (i : Fin m)
    (z : closedBall (0 : ℂ) 1) (t : ℝ) (ht : |t| ≤ 2) :
    D.slab i (z, t) ∈ closure Cᶜ ↔ D.slab i (z, 0) ∈ closure Cᶜ := by
  have hfr : ∀ s : ℝ, |s| ≤ 2 →
      (D.slab i (z, s) ∈ frontier C ↔ ∃ k, T.chords.disc k = i ∧ z ∈ range (T.chords.chord k)) :=
    fun s hs => by simpa using T.chords.slab_mem_iff i z s hs
  simp only [closure_compl, mem_compl_iff, ← self_sdiff_frontier, Set.mem_sdiff, hfr t ht,
    hfr 0 (by norm_num), T.slab_mem_iff i z t ht]

/-- **An outside region reaches a side.** -/
theorem exists_side_mem_compl (hX : IsPared P) (hm : 0 < m) (T : D.ThinPosition C) {y : X}
    (hy : y ∈ D.cut) (hyC : y ∉ C) :
    ∃ i b z, D.side i b z ∈ connectedComponentIn (D.cut \ C) y := by
  have := hX.t2Space
  have := hX.compactSpace
  have := hX.connectedSpace
  set C' := closure Cᶜ with hC'
  have hcl : closure (interior C) = C := T.isNormal.isFibred.2.1
  have hcomp : C' = (interior C)ᶜ := closure_compl
  have hint : interior C' = Cᶜ := by rw [hcomp, interior_compl, hcl]
  have hfr : frontier C' = frontier C := by
    rw [(isClosed_closure : IsClosed C').frontier_eq, hint, T.isNormal.isFibred.1.frontier_eq,
      closure_compl, sdiff_eq, compl_compl, sdiff_eq, inter_comm]
  have hcl' : closure (interior C') = C' := by rw [hint]
  obtain ⟨K, ⟨𝒲⟩⟩ : ∃ K : Chords D (frontier C' ∪ ∅), Nonempty (Walls K) := by
    rw [hfr]
    exact ⟨T.chords, ⟨T.walls⟩⟩
  -- the regions, with room about each
  have hreg : ∀ x ∈ C' ∩ D.cut, BallCut.IsBallPair (ℂ × ℝ) (D.region C' x)
      (D.cutSphere ∪ frontier C') := fun x hx => by
    obtain ⟨𝒦, h⟩ := 𝒲.exists_regions hcl' T.slab_mem_closure_compl_iff isClosed_empty
      (disjoint_empty _) hX.isManifold hm hx.2
    exact (h x ⟨hx.1, mem_connectedComponentIn hx.2⟩).2.1
  have hy' : y ∈ C' ∩ D.cut := ⟨subset_closure hyC, hy⟩
  set R := D.region C' y with hR
  have hRsub : R ⊆ C' ∩ D.cut := connectedComponentIn_subset _ _
  have hroom : ∀ v ∈ R, ∃ N, IsOpen N ∧ v ∈ N ∧ N ∩ (C' ∩ D.cut) ⊆ R := by
    intro v hv
    refine ⟨(⋃ L ∈ {L | L ∈ D.region C' '' (C' ∩ D.cut) ∧ L ≠ R}, L)ᶜ, ?_, ?_, ?_⟩
    · refine (Set.Finite.isClosed_biUnion ((𝒲.finite_regions hcl' T.slab_mem_closure_compl_iff
        isClosed_empty (disjoint_empty _) hX.isManifold hm).subset fun L hL => hL.1) ?_).isOpen_compl
      rintro _ ⟨⟨x, hx, rfl⟩, -⟩
      exact (hreg x hx).isClosed
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      rintro _ ⟨⟨x, -, rfl⟩, hne⟩ hvL
      exact hne ((connectedComponentIn_eq hvL).trans (connectedComponentIn_eq hv).symm)
    · rintro w ⟨hw, hw'⟩
      by_contra hwR
      exact hw (mem_iUnion₂.2 ⟨_, ⟨mem_image_of_mem _ hw',
        fun e => hwR (e ▸ mem_connectedComponentIn hw')⟩, mem_connectedComponentIn hw'⟩)
  have hoff : R \ frontier C ⊆ D.cut \ C := fun v hv => by
    refine ⟨(hRsub hv.1).2, fun hvC => ?_⟩
    exact hv.2 ⟨subset_closure hvC, hcomp.subset (hRsub hv.1).1⟩
  have hU : R \ frontier C ⊆ connectedComponentIn (D.cut \ C) y :=
    (isPreconnected_ball_diff (hreg y hy') fun v hv => Or.inr (by rw [hfr]; exact hv.2)
      ).subset_connectedComponentIn ⟨mem_connectedComponentIn hy', fun h =>
        hyC (T.isNormal.isFibred.1.frontier_subset h)⟩ hoff
  by_cases hmeet : ∀ v ∈ R, v ∉ frontier C
  · -- the whole ball
    obtain ⟨i, b, hib⟩ := D.exists_side_mem hX.isManifold hm hy
    refine ⟨i, b, ⟨0, mem_closedBall_self zero_le_one⟩, hU ⟨?_, hmeet _ ?_⟩⟩
    all_goals
      have hball : connectedComponentIn D.cut y ⊆ R := by
        let O : Set X := {v | ∃ N, IsOpen N ∧ v ∈ N ∧ N ∩ D.cut ⊆ R}
        have hO : IsOpen O := isOpen_iff_forall_mem_open.2 fun v ⟨N, hN, hv, hs⟩ =>
          ⟨N, fun w hw => ⟨N, hN, hw, hs⟩, hN, hv⟩
        have hRO : R ⊆ O := fun v hv => by
          obtain ⟨N, hN, hvN, hs⟩ := hroom v hv
          refine ⟨N ∩ Cᶜ, hN.inter T.isNormal.isFibred.1.isOpen_compl,
            ⟨hvN, (hoff ⟨hv, hmeet v hv⟩).2⟩, fun w hw => hs ⟨hw.1.1, subset_closure hw.1.2, hw.2⟩⟩
        intro v hv
        rcases isPreconnected_iff_subset_of_disjoint.1
          (isPreconnected_connectedComponentIn (F := D.cut) (x := y)) O Rᶜ hO
          (hreg y hy').isClosed.isOpen_compl
          (fun w _ => (Classical.em (w ∈ R)).imp (fun h => hRO h) id)
          (eq_empty_of_forall_notMem fun w ⟨hw, ⟨N, _, hwN, hs⟩, hwR⟩ =>
            hwR (hs ⟨hwN, connectedComponentIn_subset _ _ hw⟩)) with h | h
        · obtain ⟨N, -, hvN, hs⟩ := h hv
          exact hs ⟨hvN, connectedComponentIn_subset _ _ hv⟩
        · exact absurd (mem_connectedComponentIn hy') (h (mem_connectedComponentIn hy))
      exact hball (hib (mem_range_self _))
  push Not at hmeet
  obtain ⟨x, hxR, hxfr⟩ := hmeet
  obtain ⟨c, w, -, -, -, hc, hcw, -⟩ := T.isNormal.square x ⟨hxfr, (hRsub hxR).2⟩
  obtain ⟨z, hz⟩ := hcw 0
  have hs : c (0, 0) ∈ connectedComponentIn (frontier C ∩ D.cut) x := hc.subset (mem_range_self _)
  rw [← hz] at hs
  have hsR : D.side w.1 w.2 z ∈ R := by
    rw [hR, region, connectedComponentIn_eq hxR]
    exact connectedComponentIn_mono _ (inter_subset_inter_left _
      (hfr ▸ isClosed_closure.frontier_subset)) hs
  obtain ⟨N, hN, hsN, hNR⟩ := hroom _ hsR
  have hopen : IsOpen (D.slab w.1 '' {p : closedBall (0 : ℂ) 1 × ℝ |
      p.2 ∈ Ioo (-2 : ℝ) 2 ∧ D.side w.1 w.2 p.1 ∈ N}) :=
    (D.isOpenEmbedding_slab w.1).isOpenMap _ ((isOpen_Ioo.preimage continuous_snd).inter
      (hN.preimage (((D.isOpenEmbedding_slab w.1).continuous.comp
        (Continuous.prodMk_left (height w.2))).comp continuous_fst)))
  obtain ⟨_, ⟨⟨v, t⟩, ⟨ht, hvN⟩, rfl⟩, hvC⟩ := _root_.mem_closure_iff.1
    ((hRsub hsR).1 : D.side w.1 w.2 z ∈ closure Cᶜ) _ hopen
    ⟨(z, height w.2), ⟨by cases w.2 <;> norm_num [height], hsN⟩, rfl⟩
  have hvC' : D.side w.1 w.2 v ∉ C := by
    rw [T.isNormal.side_mem_iff]
    exact fun h => hvC ((T.slab_mem_iff w.1 v t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)).2 h)
  exact ⟨w.1, w.2, v, hU ⟨hNR ⟨hvN, subset_closure hvC', side_mem_cut _ _ _⟩,
    fun h => hvC' (T.isNormal.isFibred.1.frontier_subset h)⟩⟩

end SkeinStructure.Guts.DiscSystem.ThinPosition

end
