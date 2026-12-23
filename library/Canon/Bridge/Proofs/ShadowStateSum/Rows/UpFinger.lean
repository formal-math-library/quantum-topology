import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTree

/-!
# The two sides of a pair within a vertex

One of the two fingers at a pair within a vertex is the finger of its block towards the root, and
one only.

## Main results

* `Canon.ShadowRow.upFinger_or`: one of the two;
* `Canon.ShadowRow.not_upFinger_both`: not both;
* `Canon.ShadowRow.VertexTree.eq_parent_of_upFinger`: the block at the other finger is the parent.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {ε : T.RegionOrientation} {F : T.GermFrame}
  (hK : IsSpineComplex T) {ξ η : RowBlock ε F} {k l : Fin 5} {c : RowJoint ε F} {b : Bool}

include hK

/-- A finger with a side as key is known by that side. -/
theorem eq_of_fingerKey {ξ' : RowBlock ε F} {k' : Fin 5} {x : RowJoint ε F × Bool}
    (hk : k ∈ blockFingers ε F ξ) (hk' : k' ∈ blockFingers ε F ξ')
    (e : fingerKey ε F ξ k = .inl x) (e' : fingerKey ε F ξ' k' = .inl x) : ξ = ξ' ∧ k = k' :=
  Prod.mk.inj ((existsUnique_blockSide ε F hK x).unique (y₁ := (ξ, k)) (y₂ := (ξ', k'))
    ⟨hk, blockSide_of_fingerKey ε F e⟩ ⟨hk', blockSide_of_fingerKey ε F e'⟩)

variable (hk : k ∈ blockFingers ε F ξ) (hl : l ∈ blockFingers ε F η)
  (eξ : fingerKey ε F ξ k = .inl (c, b)) (eη : fingerKey ε F η l = .inl (c, !b))

include hk hl eξ eη

/-- The two fingers at a pair are not both towards the root. -/
theorem not_upFinger_both (hξ : upFinger ε F ξ = some k) (hη : upFinger ε F η = some l) : False := by
  have key : ∀ {ξ η : RowBlock ε F} {k l : Fin 5} {b : Bool}, l ∈ blockFingers ε F η →
      fingerKey ε F ξ k = .inl (c, b) → fingerKey ε F η l = .inl (c, !b) →
      upFinger ε F ξ = some k → blockRank ε F η < blockRank ε F ξ := by
    intro ξ η k l b hl eξ eη hξ
    obtain ⟨-, c', b', η', m, h₁, hm, h₂, hlt, -⟩ := exists_lower_block ε F hK hξ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl_injective (eξ.symm.trans h₁))
    obtain ⟨rfl, -⟩ := eq_of_fingerKey hK hl hm eη h₂
    exact hlt
  have h₁ := key hl eξ eη hξ
  have h₂ := key hk eη (by rw [Bool.not_not]; exact eξ) hη
  omega

/-- One of the two fingers at a pair within a vertex is towards the root. -/
theorem upFinger_or : upFinger ε F ξ = some k ∨ upFinger ε F η = some l := by
  have hx : sideKey ε F (c, b) = .inl (c, b) := by
    have := sideKey_blockSide ε F hK hk
    rwa [blockSide_of_fingerKey ε F eξ, eξ] at this
  obtain ⟨ζ, m, b', hu, hm, e⟩ := exists_upFinger ε F hx
  by_cases hb : b' = b
  · subst hb
    obtain ⟨rfl, rfl⟩ := eq_of_fingerKey hK hk hm eξ e
    exact .inl hu
  · rw [Bool.eq_not_of_ne hb] at e
    obtain ⟨rfl, rfl⟩ := eq_of_fingerKey hK hl hm eη e
    exact .inr hu

omit hk hl eξ eη in
/-- Across the finger of a block towards the root is its parent in the tree. -/
theorem VertexTree.eq_parent_of_upFinger {v : E} (t : VertexTree ε F v) {i j : VertexBlock ε F v}
    {k : BlockNode ε F i.1} {l : BlockNode ε F j.1} (eξ : fingerKey ε F i.1 k.1 = .inl (c, b))
    (eη : fingerKey ε F j.1 l.1 = .inl (c, !b)) (hu : upFinger ε F j.1 = some l.1) :
    ∃ h : j ≠ t.root, t.ownNode j h = l ∧
      (⟨i, k⟩ : Σ i : VertexBlock ε F v, BlockNode ε F i.1) = ⟨t.parent j, t.upNode j h⟩ := by
  have hj : j ≠ t.root := by
    intro hj
    obtain ⟨j', h', e | e⟩ := t.joined j l _ eη
    · obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
      have hs := t.side_upNode j' h'
      rw [← eq_of_heq e'] at hs
      obtain ⟨⟨c', b'⟩, hx⟩ := t.fingerKey_ownNode j' h'
      rw [blockSide_of_fingerKey ε F hx, blockSide_of_fingerKey ε F eη, Prod.mk.injEq,
        Bool.not_inj_iff] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact not_upFinger_both hK (t.ownNode j' h').2 l.2 hx eη (t.upFinger_ownNode j' h') hu
    · obtain ⟨rfl, -⟩ := Sigma.mk.inj e
      exact h' hj
  obtain rfl : t.ownNode j hj = l :=
    Subtype.ext (Option.some_injective _ ((t.upFinger_ownNode j hj).symm.trans hu))
  refine ⟨hj, rfl, blockNode_ext ε F hK ?_⟩
  rw [t.side_upNode, blockSide_of_fingerKey ε F eξ, blockSide_of_fingerKey ε F eη, Bool.not_not]

end Canon.ShadowRow
