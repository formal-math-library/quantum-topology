import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTreeJoints

/-!
# The tree of the blocks at a vertex

The blocks at a vertex are the nodes of a tree whose edges are the pairs within the vertex: a block
and its parent have the two sides of one pair.  A finger is in one joint at most; those in none
correspond to the edges at the vertex, and have their sides.

## Main definitions

* `Canon.ShadowRow.VertexBlock`, `Canon.ShadowRow.BlockNode`: the blocks and their fingers.
* `Canon.ShadowRow.VertexTree`: the tree.
* `Canon.ShadowRow.VertexTree.IsJoined`: a finger at a joint.

## Main results

* `Canon.ShadowRow.exists_isNode_blockVertex`: each block is at the vertex of an edge.
* `Canon.ShadowRow.exists_vertexTree`: each vertex of an edge has one.
* `Canon.ShadowRow.VertexTree.upNode_inj`, `Canon.ShadowRow.VertexTree.upNode_ne`: one joint at
  most at a finger.
* `Canon.ShadowRow.VertexTree.not_isJoined_iff`, `Canon.ShadowRow.existsUnique_edgeNode`: the
  fingers left over.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)

/-- The blocks at a vertex. -/
abbrev VertexBlock (v : E) : Type :=
  {ξ : RowBlock ε F // blockVertex ε F ξ = v}

/-- The used fingers of a block, as a type. -/
abbrev BlockNode (ξ : RowBlock ε F) : Type :=
  {k : Fin 5 // k ∈ blockFingers ε F ξ}

/-- A block is at the vertex of an edge. -/
theorem exists_isNode_blockVertex (ξ : RowBlock ε F) : ∃ y, IsNode T (blockVertex ε F ξ) y := by
  cases ξ with
  | pairCore v => exact ⟨_, .inl (v.germ F 0).2⟩
  | trueCore v part => exact ⟨_, .inl (v.germ F 0).2⟩
  | step g j => exact ⟨_, .inl g.2⟩
  | sector s i => exact ⟨_, .inl s.1.1.2⟩
  | disc v i => exact ⟨_, .inr v.2.2.choose_spec⟩

/-- The blocks at a vertex joined along a tree at the pairs within the vertex. -/
structure VertexTree (v : E) where
  /-- The root. -/
  root : VertexBlock ε F v
  /-- The block before one in the tree. -/
  parent : VertexBlock ε F v → VertexBlock ε F v
  /-- The distance from the root, strictly less at a parent. -/
  rank : VertexBlock ε F v → ℕ
  rank_parent : ∀ i, i ≠ root → rank (parent i) < rank i
  /-- The finger of the parent at the joint. -/
  upNode : ∀ i, i ≠ root → BlockNode ε F (parent i).1
  /-- The finger of a block at the joint with its parent. -/
  ownNode : ∀ i, i ≠ root → BlockNode ε F i.1
  side_upNode : ∀ i h, blockSide ε F (parent i).1 (upNode i h).1 =
    ((blockSide ε F i.1 (ownNode i h).1).1, !(blockSide ε F i.1 (ownNode i h).1).2)
  fingerKey_ownNode : ∀ i h, ∃ x, fingerKey ε F i.1 (ownNode i h).1 = .inl x
  upFinger_ownNode : ∀ i h, upFinger ε F i.1 = some (ownNode i h).1
  joined : ∀ (i : VertexBlock ε F v) (k : BlockNode ε F i.1) x,
    fingerKey ε F i.1 k.1 = .inl x → ∃ j, ∃ h : j ≠ root,
      (⟨i, k⟩ : Σ i : VertexBlock ε F v, BlockNode ε F i.1) = ⟨parent j, upNode j h⟩ ∨
        (⟨i, k⟩ : Σ i : VertexBlock ε F v, BlockNode ε F i.1) = ⟨j, ownNode j h⟩

/-- A finger with a side as key has that side. -/
theorem blockSide_of_fingerKey {ξ : RowBlock ε F} {k : Fin 5} {x : RowJoint ε F × Bool}
    (e : fingerKey ε F ξ k = .inl x) : blockSide ε F ξ k = x := by
  simp [blockSide, e]

variable (hK : IsSpineComplex T)
include hK

/-- A finger is known by its side. -/
theorem blockNode_ext {v : E} {i j : VertexBlock ε F v} {k : BlockNode ε F i.1}
    {l : BlockNode ε F j.1} (h : blockSide ε F i.1 k.1 = blockSide ε F j.1 l.1) :
    (⟨i, k⟩ : Σ i : VertexBlock ε F v, BlockNode ε F i.1) = ⟨j, l⟩ := by
  have e := (existsUnique_blockSide ε F hK _).unique (y₁ := (i.1, k.1)) (y₂ := (j.1, l.1))
    ⟨k.2, rfl⟩ ⟨l.2, h.symm⟩
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain ⟨k, hk⟩ := k
  obtain ⟨l, hl⟩ := l
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rfl

/-- The blocks at a vertex of an edge form a tree. -/
theorem exists_vertexTree {v y : E} (hn : IsNode T v y) : Nonempty (VertexTree ε F v) := by
  classical
  obtain ⟨⟨ξ, k⟩, hk, e⟩ := (existsUnique_fingerKey_node ε F hK hn).exists
  obtain ⟨r, hr, hrv⟩ : ∃ r, upFinger ε F r = none ∧ blockVertex ε F r = v := by
    have hξ : blockVertex ε F ξ = v := (fst_eq_blockVertex ε F hk e).symm
    clear e hk
    induction hn : blockRank ε F ξ using Nat.strong_induction_on generalizing ξ k with
    | _ n ih =>
      rcases hu : upFinger ε F ξ with _ | l
      · exact ⟨ξ, hu, hξ⟩
      · obtain ⟨-, c, b, η, m, -, -, -, hlt, hv⟩ := exists_lower_block ε F hK hu
        exact ih _ (hn ▸ hlt) η m (hv.trans hξ) rfl
  let root : VertexBlock ε F v := ⟨r, hrv⟩
  have H : ∀ i : VertexBlock ε F v, ∃ p : VertexBlock ε F v, i ≠ root →
      ∃ (u : BlockNode ε F p.1) (o : BlockNode ε F i.1), upFinger ε F i.1 = some o.1 ∧
        blockRank ε F p.1 < blockRank ε F i.1 ∧ ∃ c b, fingerKey ε F i.1 o.1 = .inl (c, b) ∧
          fingerKey ε F p.1 u.1 = .inl (c, !b) := by
    intro i
    by_cases hi : i = root
    · exact ⟨i, fun h ↦ absurd hi h⟩
    · rcases hu : upFinger ε F i.1 with _ | l
      · exact absurd (Subtype.ext (eq_of_upFinger_none ε F (i.2.trans hrv.symm) hu hr)) hi
      · obtain ⟨hl, c, b, η, m, h₁, hm, h₂, hlt, hv⟩ := exists_lower_block ε F hK hu
        exact ⟨⟨η, hv.trans i.2⟩, fun _ ↦ ⟨⟨m, hm⟩, ⟨l, hl⟩, rfl, hlt, c, b, h₁, h₂⟩⟩
  choose parent hparent using H
  choose up own hown hlt c b hkey hkey' using hparent
  refine ⟨⟨root, parent, fun i ↦ blockRank ε F i.1, hlt, up, own, fun i h ↦ ?_,
    fun i h ↦ ⟨_, hkey i h⟩, hown, fun i k x hx ↦ ?_⟩⟩
  · rw [blockSide_of_fingerKey ε F (hkey i h), blockSide_of_fingerKey ε F (hkey' i h)]
  · have hside := blockSide_of_fingerKey ε F hx
    have hsk : sideKey ε F x = .inl x := by
      rw [← hx, ← sideKey_blockSide ε F hK k.2, hside]
    obtain ⟨ξ', l, b', hu, hl, el⟩ := exists_upFinger ε F hsk
    have hne : ∀ h : blockVertex ε F ξ' = v, (⟨ξ', h⟩ : VertexBlock ε F v) ≠ root := by
      intro h e'
      rw [show ξ' = r from congrArg Subtype.val e', hr] at hu
      simp at hu
    by_cases hb : b' = x.2
    · subst hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((existsUnique_blockSide ε F hK x).unique
        (y₁ := (ξ', l)) (y₂ := (i.1, k.1)) ⟨hl, blockSide_of_fingerKey ε F el⟩ ⟨k.2, hside⟩)
      refine ⟨i, hne i.2, .inr (blockNode_ext ε F hK ?_)⟩
      rw [Option.some_injective _ ((hown i (hne i.2)).symm.trans hu)]
    · obtain ⟨-, c', b'', η, m, h₁, hm, h₂, -, hv⟩ := exists_lower_block ε F hK hu
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl_injective (el.symm.trans h₁))
      have hη : blockSide ε F η m = x := by
        rw [blockSide_of_fingerKey ε F h₂]
        exact Prod.ext rfl (by revert hb; cases b' <;> cases x.2 <;> simp)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((existsUnique_blockSide ε F hK x).unique
        (y₁ := (η, m)) (y₂ := (i.1, k.1)) ⟨hm, hη⟩ ⟨k.2, hside⟩)
      have hv' : blockVertex ε F ξ' = v := hv.symm.trans i.2
      refine ⟨⟨ξ', hv'⟩, hne hv', .inl (blockNode_ext ε F hK ?_)⟩
      have ho := Option.some_injective _ ((hown ⟨ξ', hv'⟩ (hne hv')).symm.trans hu)
      have := hkey ⟨ξ', hv'⟩ (hne hv')
      rw [ho, el] at this
      rw [hside, blockSide_of_fingerKey ε F (hkey' _ _)]
      simp only [Sum.inl.injEq, Prod.mk.injEq] at this
      refine Prod.ext this.1 ?_
      rw [← this.2]
      revert hb; cases b' <;> cases x.2 <;> simp

/-- The node of an edge at its vertex, with the side of the edge there. -/
theorem existsUnique_edgeNode {v y : E} (hn : IsNode T v y) :
    ∃! x : Σ i : VertexBlock ε F v, BlockNode ε F i.1,
      fingerKey ε F x.1.1 x.2.1 = .inr (v, y) := by
  obtain ⟨⟨ξ, k⟩, ⟨hk, e⟩, hu⟩ := existsUnique_fingerKey_node ε F hK hn
  refine ⟨⟨⟨ξ, (fst_eq_blockVertex ε F hk e).symm⟩, ⟨k, hk⟩⟩, e, fun x hx ↦ ?_⟩
  exact blockNode_ext ε F hK (congrArg (fun q : RowBlock ε F × Fin 5 ↦ blockSide ε F q.1 q.2)
    (hu (x.1.1, x.2.1) ⟨x.2.2, hx⟩))

/-- A finger with an edge as key is at a node of the link and has the side of its edge. -/
theorem blockSide_eq_edgeSide {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ) {v y : E}
    (e : fingerKey ε F ξ k = .inr (v, y)) :
    IsNode T v y ∧ ∀ d, blockSide ε F ξ k = edgeSide ε F v y d := by
  have hs := (sideKey_blockSide ε F hK hk).trans e
  rcases sideKey_cases ε F (blockSide ε F ξ k) with h | ⟨v', y', h, hn⟩
  · simp [h] at hs
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (h.symm.trans hs))
    exact ⟨hn, fun d ↦ sideKey_injective ε F (hs.trans (sideKey_edgeSide ε F hn d).symm)⟩

namespace VertexTree

variable {ε F} {v : E} (t : VertexTree ε F v)

omit hK in
/-- A finger at a joint. -/
def IsJoined (x : Σ i : VertexBlock ε F v, BlockNode ε F i.1) : Prop :=
  ∃ j, ∃ h : j ≠ t.root, x = ⟨t.parent j, t.upNode j h⟩ ∨ x = ⟨j, t.ownNode j h⟩

omit hK in
/-- The side at the own finger from that of the parent. -/
theorem side_ownNode (i : VertexBlock ε F v) (h : i ≠ t.root) :
    blockSide ε F i.1 (t.ownNode i h).1 =
      ((blockSide ε F (t.parent i).1 (t.upNode i h).1).1,
        !(blockSide ε F (t.parent i).1 (t.upNode i h).1).2) := by
  rw [t.side_upNode]
  simp

/-- A finger of a parent is at one joint at most. -/
theorem upNode_inj (i j : VertexBlock ε F v) (hi : i ≠ t.root) (hj : j ≠ t.root)
    (e : (⟨t.parent i, t.upNode i hi⟩ : Σ k : VertexBlock ε F v, BlockNode ε F k.1) =
      ⟨t.parent j, t.upNode j hj⟩) : i = j := by
  have := congrArg
    (fun x : Σ k : VertexBlock ε F v, BlockNode ε F k.1 ↦ blockSide ε F x.1.1 x.2.1) e
  refine (Sigma.mk.inj (blockNode_ext ε F hK
    (k := t.ownNode i hi) (l := t.ownNode j hj) ?_)).1
  rw [t.side_ownNode, t.side_ownNode, show blockSide ε F _ _ = _ from this]

/-- The finger towards a parent is no finger of a joint with a child. -/
theorem upNode_ne (i j : VertexBlock ε F v) (hi : i ≠ t.root) (hj : j ≠ t.root) :
    (⟨t.parent i, t.upNode i hi⟩ : Σ k : VertexBlock ε F v, BlockNode ε F k.1) ≠
      ⟨j, t.ownNode j hj⟩ := by
  intro e
  obtain rfl : t.parent i = j := (Sigma.mk.inj e).1
  have h₁ := congrArg
    (fun x : Σ k : VertexBlock ε F v, BlockNode ε F k.1 ↦ blockSide ε F x.1.1 x.2.1) e
  have h₂ : (⟨i, t.ownNode i hi⟩ : Σ k : VertexBlock ε F v, BlockNode ε F k.1) =
      ⟨t.parent (t.parent i), t.upNode _ hj⟩ := blockNode_ext ε F hK (by
    dsimp only at h₁
    rw [t.side_ownNode i hi, h₁, t.side_upNode _ hj])
  have := congrArg t.rank (Sigma.mk.inj h₂).1
  have := t.rank_parent i hi
  have := t.rank_parent _ hj
  omega

/-- The fingers left over are those at edges. -/
theorem not_isJoined_iff (i : VertexBlock ε F v) (k : BlockNode ε F i.1) :
    ¬t.IsJoined ⟨i, k⟩ ↔ ∃ y, IsNode T v y ∧ fingerKey ε F i.1 k.1 = .inr (v, y) := by
  constructor
  · intro h
    rcases e : fingerKey ε F i.1 k.1 with x | ⟨w, y⟩
    · exact absurd (t.joined i k x e) h
    · obtain rfl : w = v := (fst_eq_blockVertex ε F k.2 e).trans i.2
      exact ⟨y, (blockSide_eq_edgeSide ε F hK k.2 e).1, rfl⟩
  · rintro ⟨y, -, e⟩ ⟨j, hj, h | h⟩
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
      obtain rfl := eq_of_heq h'
      have hs := t.side_upNode j hj
      obtain ⟨x, hx⟩ := t.fingerKey_ownNode j hj
      have hx' := sideKey_blockSide ε F hK (t.ownNode j hj).2
      rw [blockSide_of_fingerKey ε F hx, hx] at hx'
      rw [blockSide_of_fingerKey ε F hx] at hs
      have := sideKey_blockSide ε F hK (t.upNode j hj).2
      rw [hs, e] at this
      obtain ⟨(e' | _ | _) | (e' | _ | _), b⟩ := x <;> simp [sideKey] at this hx'
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
      obtain rfl := eq_of_heq h'
      obtain ⟨x, hx⟩ := t.fingerKey_ownNode i hj
      simp [hx] at e

end VertexTree

end Canon.ShadowRow
