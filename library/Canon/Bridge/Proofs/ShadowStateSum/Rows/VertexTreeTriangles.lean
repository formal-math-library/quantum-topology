import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTreeBands

/-!
# The paths of bands of a vertex are its triangles

In a tree of blocks the bands run on through the joints in paths.  Every path reaches two different
edges at the vertex, and at the node of an edge each triangle of the edge has one band.  So each
triangle at the vertex has one path, which is counted by its segment nearest to the root.

## Main definitions

* `Canon.ShadowRow.VertexTree.IsTop`: a segment nearest to the root.
* `Canon.ShadowRow.VertexTree.topEnd`: where the path that ends at an end of a band begins.

## Main results

* `Canon.ShadowRow.VertexTree.mem_bandTriangle`: the triangles of the bands contain the vertex.
* `Canon.ShadowRow.bijOn_edgeNode`: the bands at the node of an edge.
* `Canon.ShadowRow.VertexTree.bijOn_bandTriangle`: one top segment for each triangle at the vertex.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines Set

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (hK : IsSpineComplex T)
include hK

/-- The triangle of a band at the node of an edge is one of that edge. -/
theorem exists_third_of_edgeNode {ξ : RowBlock ε F} {j : BlockBand ε F ξ} {b : Bool} {v y : E}
    (e : fingerKey ε F ξ (bandEnd ε F ξ j b).1 = .inr (v, y)) :
    ∃ z, T.IsOrderedFace ![v, y, z] ∧ bandTriangle ε F ξ j = toTriangle {v, y, z} := by
  obtain ⟨hn, hd⟩ := blockSide_eq_edgeSide ε F hK (bandEnd ε F ξ j b).2 e
  have hm := isSideSlot_bandSlot ε F hK ξ j b
  rw [hd (someSide ε F ξ)] at hm
  obtain ⟨z, hz, hz'⟩ := exists_triangle_of_edgeSlot ε F hK hn _ hm
  rw [← hd, fst_sideStrand_band ε F hK] at hz'
  exact ⟨z, hz, hz'⟩

/-- One band for each triangle at the node of an edge. -/
theorem existsUnique_edgeBand {ξ : RowBlock ε F} {k : BlockNode ε F ξ} {v y z : E}
    (e : fingerKey ε F ξ k.1 = .inr (v, y)) (hz : T.IsOrderedFace ![v, y, z]) :
    ∃! p : BlockBand ε F ξ × Bool,
      bandEnd ε F ξ p.1 p.2 = k ∧ bandTriangle ε F ξ p.1 = toTriangle {v, y, z} := by
  have hd := (blockSide_eq_edgeSide ε F hK k.2 e).2 (someSide ε F ξ)
  obtain ⟨m, ⟨hm, hm'⟩, hu⟩ := existsUnique_edgeSlot ε F hK hz (someSide ε F ξ)
  rw [← hd] at hm hm'
  obtain ⟨j, b, hj, rfl⟩ := exists_bandSlot ε F hK k hm
  refine ⟨(j, b), ⟨hj, ?_⟩, fun ⟨j', b'⟩ ⟨h₁, h₂⟩ ↦ ?_⟩
  · rwa [← hj, fst_sideStrand_band ε F hK] at hm'
  · have hm₁ := isSideSlot_bandSlot ε F hK ξ j' b'
    rw [h₁, hd] at hm₁
    have := hu _ ⟨hm₁, by rw [← hd, ← h₁, fst_sideStrand_band ε F hK]; exact h₂⟩
    obtain ⟨rfl, rfl⟩ := band_ext ε F (h₁.trans hj.symm) this
    rfl

/-- The bands at the node of an edge and the triangles of the edge. -/
theorem bijOn_edgeNode {ξ : RowBlock ε F} {k : BlockNode ε F ξ} {v y : E}
    (e : fingerKey ε F ξ k.1 = .inr (v, y)) :
    BijOn (bandTriangle ε F ξ) {j | ∃ b, bandEnd ε F ξ j b = k} {Δ | v ∈ Δ.1 ∧ y ∈ Δ.1} := by
  refine ⟨fun j ⟨b, hb⟩ ↦ ?_, fun j ⟨b, hb⟩ j' ⟨b', hb'⟩ h ↦ ?_, fun Δ ⟨hv, hy⟩ ↦ ?_⟩
  · obtain ⟨z, hz, hj⟩ := exists_third_of_edgeNode ε F hK (j := j) (b := b) (hb ▸ e)
    constructor <;> rw [hj, val_toTriangle hz] <;> simp
  · obtain ⟨z, hz, hj⟩ := exists_third_of_edgeNode ε F hK (j := j) (b := b) (hb ▸ e)
    exact congrArg Prod.fst ((existsUnique_edgeBand ε F hK e hz).unique (y₁ := (j, b))
      (y₂ := (j', b')) ⟨hb, hj⟩ ⟨hb', h.symm.trans hj⟩)
  · have hvy : v ≠ y := by rcases (blockSide_eq_edgeSide ε F hK k.2 e).1 with h | h <;> exact h.1
    obtain ⟨z, hzv, hzy, hΔ⟩ := exists_third Δ.2.2 hv hy hvy
    have hz : T.IsOrderedFace ![v, y, z] :=
      isOrderedFace_triple.2 ⟨hvy, hzv.symm, hzy.symm, hΔ ▸ Δ.2.1⟩
    obtain ⟨⟨j, b⟩, hj, hj'⟩ := (existsUnique_edgeBand ε F hK e hz).exists
    exact ⟨j, ⟨b, hj⟩, hj'.trans (Subtype.ext ((val_toTriangle hz).trans hΔ.symm))⟩

namespace VertexTree

variable {ε F} {v : E} (t : VertexTree ε F v)

omit hK in
/-- A segment with no end at the joint towards the parent. -/
def IsTop (x : Σ i : VertexBlock ε F v, BlockBand ε F i.1) : Prop :=
  ∀ h : x.1 ≠ t.root, ∀ b, bandEnd ε F x.1.1 x.2 b ≠ t.ownNode x.1 h

omit hK in
/-- The end of a band of the parent at the joint whose partner is given. -/
def upEnd (i : VertexBlock ε F v) (h : i ≠ t.root) (f : BlockBand ε F i.1) :
    BlockBand ε F (t.parent i).1 × Bool :=
  Classical.epsilon fun p ↦
    bandEnd ε F (t.parent i).1 p.1 p.2 = t.upNode i h ∧ t.partner i h p.1 = f

omit hK in
open Classical in
/-- The top segment and its end from which the path leaves through an end of a band. -/
def topEnd (x : Σ i : VertexBlock ε F v, BlockBand ε F i.1) (b : Bool) :
    (Σ i : VertexBlock ε F v, BlockBand ε F i.1) × Bool :=
  if h : ∃ h : x.1 ≠ t.root, bandEnd ε F x.1.1 x.2 (!b) = t.ownNode x.1 h then
    topEnd ⟨t.parent x.1, (t.upEnd x.1 h.1 x.2).1⟩ (t.upEnd x.1 h.1 x.2).2
  else (x, b)
termination_by t.rank x.1
decreasing_by exact t.rank_parent _ h.1

/-- The end before a band at its joint. -/
theorem upEnd_spec {i : VertexBlock ε F v} {h : i ≠ t.root} {f : BlockBand ε F i.1} {b : Bool}
    (hf : bandEnd ε F i.1 f b = t.ownNode i h) :
    bandEnd ε F (t.parent i).1 (t.upEnd i h f).1 (t.upEnd i h f).2 = t.upNode i h ∧
      t.partner i h (t.upEnd i h f).1 = f := by
  obtain ⟨e, ⟨c, hc⟩, he⟩ := (t.bijOn_partner hK i h).surjOn ⟨b, hf⟩
  exact Classical.epsilon_spec (p := fun p : BlockBand ε F (t.parent i).1 × Bool ↦
    bandEnd ε F (t.parent i).1 p.1 p.2 = t.upNode i h ∧ t.partner i h p.1 = f) ⟨(e, c), hc, he⟩

/-- A finger towards a child is not that towards the parent. -/
theorem upEnd_ne_ownNode {i : VertexBlock ε F v} {h : i ≠ t.root} {f : BlockBand ε F i.1}
    {b : Bool} (hf : bandEnd ε F i.1 f b = t.ownNode i h) (h' : t.parent i ≠ t.root) :
    bandEnd ε F (t.parent i).1 (t.upEnd i h f).1 (t.upEnd i h f).2 ≠
      t.ownNode (t.parent i) h' := by
  rw [(t.upEnd_spec hK hf).1]
  exact fun e ↦ t.upNode_ne hK i _ h h' (congrArg (Sigma.mk _) e)

/-- A path has one triangle. -/
theorem bandTriangle_topEnd (x : Σ i : VertexBlock ε F v, BlockBand ε F i.1) (b : Bool) :
    bandTriangle ε F (t.topEnd x b).1.1.1 (t.topEnd x b).1.2 = bandTriangle ε F x.1.1 x.2 := by
  classical
  induction hn : t.rank x.1 using Nat.strong_induction_on generalizing x b with
  | _ n ih =>
    rw [topEnd]
    by_cases h : ∃ h : x.1 ≠ t.root, bandEnd ε F x.1.1 x.2 (!b) = t.ownNode x.1 h
    · rw [dif_pos h]
      obtain ⟨h, hb⟩ := h
      obtain ⟨h₁, h₂⟩ := t.upEnd_spec hK hb
      rw [ih _ (hn ▸ t.rank_parent _ h) _ _ rfl, ← t.bandTriangle_partner hK _ h h₁, h₂]
    · rw [dif_neg h]

/-- A path starts at a top segment. -/
theorem isTop_topEnd (x : Σ i : VertexBlock ε F v, BlockBand ε F i.1) (b : Bool)
    (hb : ∀ h : x.1 ≠ t.root, bandEnd ε F x.1.1 x.2 b ≠ t.ownNode x.1 h) :
    t.IsTop (t.topEnd x b).1 := by
  classical
  induction hn : t.rank x.1 using Nat.strong_induction_on generalizing x b with
  | _ n ih =>
    rw [topEnd]
    by_cases h : ∃ h : x.1 ≠ t.root, bandEnd ε F x.1.1 x.2 (!b) = t.ownNode x.1 h
    · rw [dif_pos h]
      obtain ⟨h, hb'⟩ := h
      exact ih _ (hn ▸ t.rank_parent _ h) _ _ (t.upEnd_ne_ownNode hK hb') rfl
    · rw [dif_neg h]
      intro h' c hc
      by_cases hcb : c = b
      · exact hb h' (hcb ▸ hc)
      · rw [Bool.eq_not_of_ne hcb] at hc
        exact h ⟨h', hc⟩

omit hK in
theorem topEnd_of_isTop {x : Σ i : VertexBlock ε F v, BlockBand ε F i.1} (hx : t.IsTop x)
    (b : Bool) : t.topEnd x b = (x, b) := by
  rw [topEnd, dif_neg fun ⟨h, hb⟩ ↦ hx h _ hb]

/-- The partner continues the path. -/
theorem topEnd_partner {i : VertexBlock ε F v} {h : i ≠ t.root}
    {e : BlockBand ε F (t.parent i).1} {b b' : Bool}
    (he : bandEnd ε F (t.parent i).1 e b = t.upNode i h)
    (hb : bandEnd ε F i.1 (t.partner i h e) b' = t.ownNode i h) :
    t.topEnd ⟨i, t.partner i h e⟩ (!b') = t.topEnd ⟨t.parent i, e⟩ b := by
  obtain ⟨h₁, h₂⟩ := t.upEnd_spec hK hb
  have e₁ : (t.upEnd i h (t.partner i h e)).1 = e :=
    (t.bijOn_partner hK i h).injOn ⟨_, h₁⟩ ⟨b, he⟩ h₂
  have e₂ : (t.upEnd i h (t.partner i h e)).2 = b := by
    by_contra hne
    rw [e₁, Bool.eq_not_of_ne hne] at h₁
    exact bandEnd_not_ne ε F _ e b (h₁.trans he.symm)
  rw [topEnd, dif_pos ⟨h, by rwa [Bool.not_not]⟩]
  dsimp only
  rw [e₁, e₂]

/-- A path reaches an edge. -/
theorem exists_edge_end (x : Σ i : VertexBlock ε F v, BlockBand ε F i.1) (b : Bool)
    (hb : ∀ h : x.1 ≠ t.root, bandEnd ε F x.1.1 x.2 b ≠ t.ownNode x.1 h) :
    ∃ z : Σ i : VertexBlock ε F v, BlockBand ε F i.1, ∃ c y,
      fingerKey ε F z.1.1 (bandEnd ε F z.1.1 z.2 c).1 = .inr (v, y) ∧
        t.topEnd z c = t.topEnd x b := by
  have := finite_rowBlock ε F hK
  let S : Set ((Σ i : VertexBlock ε F v, BlockBand ε F i.1) × Bool) :=
    {q | (∀ h : q.1.1 ≠ t.root, bandEnd ε F q.1.1.1 q.1.2 q.2 ≠ t.ownNode q.1.1 h) ∧
      t.topEnd q.1 q.2 = t.topEnd x b}
  obtain ⟨⟨⟨i, j⟩, c⟩, ⟨hq, hq'⟩, hmax⟩ :=
    S.exists_max_image (fun q ↦ t.rank q.1.1) S.toFinite ⟨(x, b), hb, rfl⟩
  dsimp only at hq hq' hmax
  by_cases hj : t.IsJoined ⟨i, bandEnd ε F i.1 j c⟩
  · exfalso
    obtain ⟨l, hl, e | e⟩ := hj
    · obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
      have he := eq_of_heq e'
      obtain ⟨b', h₁, -⟩ := t.partner_spec hK l hl he
      have := hmax (⟨l, t.partner l hl j⟩, !b') ⟨fun h h' ↦
        bandEnd_not_ne ε F _ _ b' (h'.trans h₁.symm), (t.topEnd_partner hK he h₁).trans hq'⟩
      have := t.rank_parent l hl
      dsimp only at *
      omega
    · obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
      exact hq hl (eq_of_heq e')
  · obtain ⟨y, -, hy⟩ := (t.not_isJoined_iff hK i _).1 hj
    exact ⟨⟨i, j⟩, c, y, hy, hq'⟩

include t in
/-- A band's triangle contains the vertex. -/
theorem mem_bandTriangle (i : VertexBlock ε F v) (j : BlockBand ε F i.1) :
    v ∈ (bandTriangle ε F i.1 j).1 := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ h : i ≠ t.root, bandEnd ε F i.1 j b ≠ t.ownNode i h := by
    by_cases h : ∃ h : i ≠ t.root, bandEnd ε F i.1 j false = t.ownNode i h
    · obtain ⟨h, h'⟩ := h
      exact ⟨true, fun _ e ↦ bandEnd_not_ne ε F _ j false (e.trans h'.symm)⟩
    · exact ⟨false, fun h' e ↦ h ⟨h', e⟩⟩
  obtain ⟨z, c, y, hy, he⟩ := t.exists_edge_end hK ⟨i, j⟩ b hb
  obtain ⟨w, hw, hz⟩ := exists_third_of_edgeNode ε F hK hy
  have hi : bandTriangle ε F z.1.1 z.2 = bandTriangle ε F i.1 j := by
    rw [← t.bandTriangle_topEnd hK z c, he]
    exact t.bandTriangle_topEnd hK _ b
  rw [← hi, hz, val_toTriangle hw]
  simp

/-- The top segments and the triangles at the vertex. -/
theorem bijOn_bandTriangle :
    BijOn (fun x : Σ i : VertexBlock ε F v, BlockBand ε F i.1 ↦ bandTriangle ε F x.1.1 x.2)
      {x | t.IsTop x} {Δ | v ∈ Δ.1} := by
  classical
  refine ⟨fun x _ ↦ t.mem_bandTriangle hK x.1 x.2, fun x hx x' hx' hΔ ↦ ?_, fun Δ hΔ ↦ ?_⟩
  · choose z c y hy hz using fun (x : {x // t.IsTop x}) (b : Bool) ↦
      t.exists_edge_end hK x.1 b fun h ↦ x.2 h b
    have htri : ∀ (x : {x // t.IsTop x}) b,
        bandTriangle ε F (z x b).1.1 (z x b).2 = bandTriangle ε F x.1.1.1 x.1.2 := fun x b ↦ by
      rw [← t.bandTriangle_topEnd hK (z x b) (c x b), hz, topEnd_of_isTop t x.2]
    have key : ∀ (x x' : {x // t.IsTop x}) b b',
        bandTriangle ε F x.1.1.1 x.1.2 = bandTriangle ε F x'.1.1.1 x'.1.2 → y x b = y x' b' →
        x = x' ∧ b = b' := by
      intro x x' b b' h hyy
      have h₁ := htri x b
      have h₂ := htri x' b'
      have h₃ := hy x b
      have h₄ := hy x' b'
      have e₁ := (hz x b).trans (topEnd_of_isTop t x.2 b)
      have e₂ := (hz x' b').trans (topEnd_of_isTop t x'.2 b')
      rw [← hyy] at h₄
      obtain ⟨w, hw, hj⟩ := exists_third_of_edgeNode ε F hK h₃
      revert h₁ h₂ h₃ h₄ e₁ e₂ hj
      generalize z x b = q
      generalize z x' b' = q'
      obtain ⟨i, j⟩ := q
      obtain ⟨i', j'⟩ := q'
      intro h₁ h₂ h₃ h₄ e₁ e₂ hj
      dsimp only at *
      obtain ⟨rfl, hnode⟩ := Sigma.mk.inj ((existsUnique_edgeNode ε F hK
        (blockSide_eq_edgeSide ε F hK (bandEnd ε F i.1 j (c x b)).2 h₃).1).unique
        (y₁ := ⟨i, bandEnd ε F i.1 j (c x b)⟩) (y₂ := ⟨i', bandEnd ε F i'.1 j' (c x' b')⟩) h₃ h₄)
      obtain ⟨rfl, hc⟩ := Prod.mk.inj ((existsUnique_edgeBand ε F hK h₃ hw).unique
        (y₁ := (j, c x b)) (y₂ := (j', c x' b')) ⟨rfl, hj⟩
        ⟨(eq_of_heq hnode).symm, by rw [h₂, ← h, ← h₁, hj]⟩)
      rw [hc, e₂] at e₁
      obtain ⟨h, rfl⟩ := Prod.mk.inj e₁
      exact ⟨(Subtype.ext h).symm, rfl⟩
    have hmem : ∀ (x : {x // t.IsTop x}) b,
        y x b ∈ (bandTriangle ε F x.1.1.1 x.1.2).1.erase v := fun x b ↦ by
      obtain ⟨w, hw, hj⟩ := exists_third_of_edgeNode ε F hK (hy x b)
      rw [← htri, hj, val_toTriangle hw]
      exact Finset.mem_erase.2 ⟨(isOrderedFace_triple.1 hw).1.symm, by simp⟩
    let a : {x // t.IsTop x} := ⟨x, hx⟩
    have hne : y a false ≠ y a true := fun e ↦ Bool.false_ne_true (key a a _ _ rfl e).2
    have hcard : ((bandTriangle ε F x.1.1 x.2).1.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem (t.mem_bandTriangle hK x.1 x.2),
        (bandTriangle ε F x.1.1 x.2).2.2]
    have heq : {y a false, y a true} = (bandTriangle ε F x.1.1 x.2).1.erase v :=
      Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (hmem a false) (Finset.singleton_subset_iff.2 (hmem a true)))
        (by rw [hcard, Finset.card_pair hne])
    have hy' := hmem ⟨x', hx'⟩ false
    dsimp only at hy' hΔ
    rw [← hΔ, ← heq, Finset.mem_insert, Finset.mem_singleton] at hy'
    rcases hy' with h | h <;>
      exact congrArg Subtype.val (key a ⟨x', hx'⟩ _ _ hΔ h.symm).1
  · obtain ⟨y, z, hyz, hΔ'⟩ := Finset.card_eq_two.1
      (show (Δ.1.erase v).card = 2 by rw [Finset.card_erase_of_mem hΔ, Δ.2.2])
    have hset : Δ.1 = {v, y, z} := by rw [← Finset.insert_erase hΔ, hΔ']
    have hy : y ∈ Δ.1.erase v := by simp [hΔ']
    have hz : z ∈ Δ.1.erase v := by simp [hΔ']
    have hf : T.IsOrderedFace ![v, y, z] := isOrderedFace_triple.2
      ⟨(Finset.ne_of_mem_erase hy).symm, (Finset.ne_of_mem_erase hz).symm, hyz, hset ▸ Δ.2.1⟩
    have hn : IsNode T v y := (em (T.IsSingularEdge v y)).elim .inl
      fun h ↦ .inr (isRegularEdge_of_isOrderedFace hf h)
    obtain ⟨⟨i, k⟩, hk, -⟩ := existsUnique_edgeNode ε F hK hn
    obtain ⟨⟨j, b⟩, hj, hj'⟩ := (existsUnique_edgeBand ε F hK hk hf).exists
    have hb : ∀ h : i ≠ t.root, bandEnd ε F i.1 j b ≠ t.ownNode i h := fun h e ↦
      (t.not_isJoined_iff hK i k).2 ⟨y, hn, hk⟩
        ⟨i, h, .inr (congrArg (Sigma.mk i) (hj.symm.trans e))⟩
    exact ⟨_, t.isTop_topEnd hK ⟨i, j⟩ b hb, (t.bandTriangle_topEnd hK ⟨i, j⟩ b).trans
      (hj'.trans (Subtype.ext ((val_toTriangle hf).trans hset.symm)))⟩

end VertexTree

end Canon.ShadowRow
