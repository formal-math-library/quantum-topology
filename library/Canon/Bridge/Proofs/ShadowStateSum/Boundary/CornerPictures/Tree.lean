/-
The tree of the figures of the blocks at a vertex.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.NodeChart
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.JointMap
import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTreeTriangles

/-!
# The tree of the figures at a vertex

The figures of the blocks at a vertex form a tree of blocks along the pairs within the vertex: the
node of a child takes the chart of its parent, carried over by the map of nodes and mirrored.  The
finger of a child is never twisted, so the sheets are exchanged exactly behind a cross.

## Main results

* `Canon.ShadowRow.fingerPerm_upFinger`: a finger towards the root is untwisted;
* `Canon.ShadowRow.support_rowFigure_ne_univ`: a figure leaves a point free;
* `Canon.ShadowRow.VertexTree.exists_cornerTree`: the tree.
-/

open Set Metric Geometry Geometry.SimplicialComplex
open Canon Canon.GluingSpines Canon.CraneYetter

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)

/-- A finger towards the root is untwisted, and no finger `1` of a cross. -/
theorem fingerPerm_upFinger {ξ : RowBlock ε F} {k : Fin 5} (h : upFinger ε F ξ = some k) :
    fingerPerm ε F ξ k = 1 ∧ isCrossFinger ε F ξ k = false := by
  cases ξ with
  | pairCore v => simp [upFinger] at h
  | trueCore v part =>
    fin_cases part <;> simp_all [upFinger, fingerPerm, isCrossFinger, blockShape,
      RowShape.slotPerm]
  | step g j =>
    obtain rfl : innerFinger ε F g j = k := Option.some_injective _ h
    by_cases hm : (germSteps ε F g.1.1 g.1.2).get j = .mid
    · simp [-List.get_eq_getElem, fingerPerm, isCrossFinger, blockShape, RowShape.slotPerm, hm]
    · have h0 : innerFinger ε F g j = 0 := by simp [-List.get_eq_getElem, innerFinger, hm]
      rw [h0]
      rcases hs : blockShape ε F (.step g j) with _ | _ | _ | _ | _ | _ <;>
        simp [fingerPerm, isCrossFinger, RowShape.slotPerm, hs]
  | sector s i => simp [fingerPerm, isCrossFinger, blockShape, RowShape.slotPerm]
  | disc v i => simp [fingerPerm, isCrossFinger, blockShape, RowShape.slotPerm]

variable [Nonempty (Triangle T)]

/-- The figure of a block leaves the point at infinity free. -/
theorem support_rowFigure_ne_univ (ξ : RowBlock ε F) : (rowFigure ε F ξ).support ≠ univ := by
  intro h
  rcases h.superset (mem_univ poleSphere) with h | h <;> rw [mem_iUnion] at h <;>
    obtain ⟨k, z, -, e⟩ := h <;> exact planeToSphere_ne_poleSphere _ e

variable {ε F}

/-- **The tree of the figures at a vertex.** -/
theorem VertexTree.exists_cornerTree (hK : IsSpineComplex T) {v : E} (t : VertexTree ε F v)
    [Fintype (VertexBlock ε F v)] {g : RowBlock ε F → Fin 5 → ℝ × ℝ → ℝ × ℝ}
    (hg : ∀ ξ, ∀ k ∈ blockFingers ε F ξ, ∃ turns H H', IsUntwist (fingerTwist ε F ξ k)
      (planarSlots ε F ξ k) (fingerPerm ε F ξ k) (isCrossFinger ε F ξ k) turns (g ξ k) H H') :
    ∃ (c : ∀ i : VertexBlock ε F v, BlockNode ε F i.1 → ℂ → TwoSphere)
      (hc : ∀ i k, IsDiscMap (c i k))
      (hci : ∀ i k, c i k '' closedBall 0 1 = (rowFigure ε F i.1).node k '' closedBall 0 1)
      (S : BlockTree fun i : VertexBlock ε F v => (rowFigure ε F i.1).withCharts (hc i) (hci i)),
      S.root = t.root ∧ S.parent = t.parent ∧ S.exchanged = t.exchanged ∧
        (∀ i (h : i ≠ t.root) (h' : i ≠ S.root), S.upNode h' = ⟨t.parent i, t.upNode i h⟩ ∧
          S.ownNode h' = ⟨i, t.ownNode i h⟩ ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
            c i (t.ownNode i h) z = planeToSphere (fingerPlace (t.ownNode i h).1
              (-(g (t.parent i).1 (t.upNode i h).1
                  (nodeChart (planarSlots ε F (t.parent i).1 (t.upNode i h)) z)).1,
                (g (t.parent i).1 (t.upNode i h).1
                  (nodeChart (planarSlots ε F (t.parent i).1 (t.upNode i h)) z)).2))) ∧
        (∀ i k, (∀ h : i ≠ t.root, k ≠ t.ownNode i h) → c i k = (rowFigure ε F i.1).node k) ∧
        S.topBands Finset.univ = {x | t.IsTop x} ∧
        S.outerNodes Finset.univ = {x | ¬t.IsJoined x} ∧
        ∀ {B : Type} (label : (Σ i : VertexBlock ε F v, BlockBand ε F i.1) → B),
          (∀ i (h : i ≠ t.root) j, (∃ b, bandEnd ε F (t.parent i).1 j b = t.upNode i h) →
            label ⟨i, t.partner i h j⟩ = label ⟨t.parent i, j⟩) →
          S.IsPathLabel Finset.univ label := by
  choose turns H H' hu using hg
  have hends : ∀ i : VertexBlock ε F v, (rowFigure ε F i.1).ends = bandEnd ε F i.1 :=
    fun i => ends_rowFigure ε F i.1
  have hown : ∀ i h, fingerPerm ε F i.1 (t.ownNode i h).1 = 1 := fun i h =>
    (fingerPerm_upFinger ε F (t.upFinger_ownNode i h)).1
  have hmap := fun i (h : i ≠ t.root) =>
    t.jointMap_spec hK i h (hown i h) (hu (t.parent i).1 _ (t.upNode i h).2)
  let joint : ∀ i, i ≠ t.root →
      Joint (rowFigure ε F (t.parent i).1).ends (rowFigure ε F i.1).ends := fun i h =>
    { node₁ := t.upNode i h
      node₂ := t.ownNode i h
      partner := t.partner i h
      turned := fun _ => isCrossFinger ε F (t.parent i).1 (t.upNode i h).1
      one_end₁ := by
        rw [hends]
        exact fun e b he he' => bandEnd_not_ne ε F _ e b (he'.trans he.symm)
      one_end₂ := by
        rw [hends]
        exact fun e b he he' => bandEnd_not_ne ε F _ e b (he'.trans he.symm)
      bijOn_partner := by
        rw [hends, hends]
        exact t.bijOn_partner hK i h }
  obtain ⟨c, hc, hci, S, hroot, hpar, hex, hnode, hoff, hlabel⟩ := exists_blockTree
    (G₀ := fun i : VertexBlock ε F v => rowFigure ε F i.1) (root := t.root) (parent := t.parent)
    (rank := t.rank) t.rank_parent (exchanged := t.exchanged) (joint := joint)
    (fun i j hi hj e => t.upNode_inj hK i j hi hj e)
    (fun i j hi hj e => t.upNode_ne hK i j hi hj e)
    (fun i => isClosed_free_rowFigure ε F i.1) (fun i j => ends_ne_rowFigure ε F i.1 j)
    (fun i h => nodeMap (planarSlots ε F (t.parent i).1 (t.upNode i h)) (t.upNode i h)
      (t.ownNode i h) (g (t.parent i).1 (t.upNode i h)))
    (fun i h => (hmap i h).1) (fun i h => (hmap i h).2.1) fun i h e he a ha => by
      obtain ⟨b, hb⟩ := he
      have hb' : bandEnd ε F (t.parent i).1 e b = t.upNode i h := by
        rw [← hends]
        exact hb
      have h2 : (rowFigure ε F i.1).ends (t.partner i h e) (!b) = t.ownNode i h := by
        rw [hends]
        exact (t.bandEnd_partner hK i h hb').1
      rw [(joint i h).endAt₁_eq hb, (joint i h).endAt₂_eq h2]
      exact (hmap i h).2.2 e b hb' a ha
  refine ⟨c, hc, hci, S, hroot, hpar, hex, fun i h h' => ⟨(hnode i h h').1, (hnode i h h').2.1,
    fun z hz => ?_⟩, hoff, ?_, ?_, fun label hl => hlabel _ label fun i h e he => hl i h e ?_⟩
  · refine ((hnode i h h').2.2 z).trans ?_
    exact nodeMap_apply ((bijOn_nodeChart _).mapsTo hz)
  · ext ⟨i, j⟩
    simp only [BlockTree.topBands, VertexTree.IsTop, Finset.mem_univ, true_and, mem_ofPred_eq]
    have hn : ∀ (h : i ≠ t.root) (h' : i ≠ S.root), (S.joint i h').node₂ = t.ownNode i h :=
      fun h h' => eq_of_heq (Sigma.mk.inj (hnode i h h').2.1).2
    constructor
    · intro hS h b
      have := hS (hroot ▸ h) b
      rw [hn h] at this
      rwa [← hends]
    · intro ht h b
      have h0 : i ≠ t.root := hroot ▸ h
      have := ht h0 b
      rw [← hends, ← hn h0 h] at this
      exact this
  · ext x
    simp only [BlockTree.outerNodes, BlockTree.IsJoined, VertexTree.IsJoined, Finset.mem_univ,
      true_and, mem_ofPred_eq]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨i, h', e⟩
      have h : i ≠ t.root := hroot ▸ h'
      exact ⟨i, h, e.imp (fun e => e.trans (hnode i h h').1) fun e => e.trans (hnode i h h').2.1⟩
    · rintro ⟨i, h, e⟩
      have h' : i ≠ S.root := hroot.symm ▸ h
      exact ⟨i, h', e.imp (fun e => e.trans (hnode i h h').1.symm)
        fun e => e.trans (hnode i h h').2.1.symm⟩
  · obtain ⟨b, hb⟩ := he
    exact ⟨b, by rw [← hends]; exact hb⟩

end Canon.ShadowRow

end
