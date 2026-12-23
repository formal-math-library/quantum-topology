/-
The nodes and bands of the blocks of a pair of balls.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.BlockCut

/-!
# Nodes and bands of the blocks of a pair

The pair of a block meets that of its parent in the node of their joint, its outer nodes are the
nodes of the pair, and its bands fill those of the pair by their labels.

## Main results

* `Canon.ShadowRow.BallPair.isCompact_support`: a pair is compact;
* `Canon.ShadowRow.BlockTree.IsBlockCut.nodePart_up`: the node at a joint is the same for both;
* `Canon.ShadowRow.BlockTree.IsBlockCut.inter_support`: two blocks at a joint meet exactly there;
* `Canon.ShadowRow.BlockTree.IsBlockCut.nodePart_outer`: the nodes of the pair;
* `Canon.ShadowRow.BlockTree.IsBlockCut.bandPart_eq`: the bands of the pair.
-/

open Set Metric

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem BallPair.isCompact_support {Y N B : Type*} [TopologicalSpace Y] (P : BallPair Y N B) :
    IsCompact P.support :=
  (P.isCompact_side true).union (P.isCompact_side false)

theorem BallPair.nodePart_subset {Y N B : Type*} [TopologicalSpace Y] (P : BallPair Y N B) (n : N) :
    P.nodePart n ⊆ P.support :=
  fun _ ⟨c, hc, _⟩ => BallPair.mem_support_iff.2 ⟨c, hc⟩

namespace BlockTree

variable {ι : Type} {Node Band : ι → Type} {G : ∀ i, RibbonFigure TwoSphere (Node i) (Band i)}
  {T : BlockTree G} {N B : Type} {Y : Type*} [TopologicalSpace Y] {S : Finset ι}
  {outer : N → Σ k, Node k} {label : (Σ k, Band k) → B} {P : BallPair Y N B}
  {Q : ∀ i : S, BallPair Y (Node i) (Band i)} {place : ι → Bool → E3 → E3}
  (h : T.IsBlockCut S outer label P Q place)

include h

theorem IsBlockCut.mem_nodePart_iff (i : S) {k : Node i} {y : Y} :
    y ∈ (Q i).nodePart k ↔ ∃ c, y ∈ (Q i).side c ∧ ∃ z ∈ closedBall (0 : ℂ) 1,
      (Q i).toBall c y = nodeMap (G := G) ⟨i, k⟩ z := by
  simp only [BallPair.nodePart, mem_ofPred_eq, h.figure_eq]
  rfl

/-- The node of a block at the joint with its parent is that of the parent. -/
theorem IsBlockCut.nodePart_up {i p : S} (hi : (i : ι) ≠ T.root) (hp : (p : ι) = T.parent i)
    {k : Node p} (hk : (⟨p, k⟩ : Σ j, Node j) = T.upNode hi) :
    (Q p).nodePart k = (Q i).nodePart (T.joint i hi).node₂ := by
  ext y
  rw [h.mem_nodePart_iff, h.mem_nodePart_iff, hk]
  constructor
  · rintro ⟨c, hy, z, hz, e⟩
    obtain ⟨h₁, h₂⟩ := (h.join i p hi hp c y z hz).1 ⟨hy, e⟩
    exact ⟨_, h₁, z, hz, h₂⟩
  · rintro ⟨c, hy, z, hz, e⟩
    obtain ⟨h₁, h₂⟩ :=
      (h.join i p hi hp (xor c (xor (T.exchanged p) (T.exchanged i))) y z hz).2 (by
        rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        exact ⟨hy, e⟩)
    exact ⟨_, h₁, z, hz, h₂⟩

/-- A block and its parent meet exactly in the node at their joint. -/
theorem IsBlockCut.inter_support {i p : S} (hi : (i : ι) ≠ T.root)
    (hp : (p : ι) = T.parent i) :
    (Q i).support ∩ (Q p).support = (Q i).nodePart (T.joint i hi).node₂ := by
  have hrank : ∀ {j : ι}, j ≠ T.root → j ≠ T.parent j := fun {j} hj e =>
    (T.rank_parent j hj).ne (congrArg T.rank e).symm
  ext y
  constructor
  · rintro ⟨hyi, hyp⟩
    have hne : i ≠ p := fun e => hrank hi ((congrArg Subtype.val e).trans hp)
    obtain ⟨k, hk, hik | hpk, c, hc, w, hw, e⟩ := h.meet i p hne y hyi hyp
    · -- the joint of the parent would go back to the child
      exfalso
      obtain ⟨h₁, h₂⟩ := hik
      rw [← h₂, hp] at h₁
      have e1 := T.rank_parent (T.parent i) (by rw [← hp, h₂]; exact hk)
      have e2 := T.rank_parent i hi
      rw [← h₁] at e1
      omega
    · obtain ⟨-, rfl⟩ := hpk
      exact (h.mem_nodePart_iff i).2 ⟨c, hc, w, hw, e⟩
  · intro hy
    refine ⟨(Q i).nodePart_subset _ hy, ?_⟩
    obtain ⟨i, hi'⟩ := i
    obtain ⟨p, hp'⟩ := p
    dsimp only at hp hi
    subst hp
    rw [← h.nodePart_up (p := ⟨T.parent i, hp'⟩) hi rfl (k := (T.joint i hi).node₁) rfl] at hy
    exact (Q _).nodePart_subset _ hy

/-- The outer node of a block is the node of the pair. -/
theorem IsBlockCut.nodePart_outer (n : N) :
    (Q ⟨(outer n).1, (h.outer_mem n).1⟩).nodePart (outer n).2 = P.nodePart n := by
  ext y
  rw [h.mem_nodePart_iff]
  constructor
  · rintro ⟨c, hy, z, hz, e⟩
    obtain ⟨h₁, _, hw, e'⟩ := (h.mem_node_iff n).1 ⟨hy, z, hz, e.symm⟩
    exact ⟨_, h₁, _, hw, e'.symm⟩
  · rintro ⟨b, hy, z, hz, e⟩
    obtain ⟨h₁, w, hw, e'⟩ := (h.mem_node_iff n (c := xor b (T.exchanged (outer n).1))).2 (by
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact ⟨hy, z, hz, e.symm⟩)
    exact ⟨_, h₁, w, hw, e'.symm⟩

/-- A band of the pair is made of the bands of blocks with its label. -/
theorem IsBlockCut.bandPart_eq (β : B) :
    P.bandPart β = {y | ∃ (i : S) (e : Band i), label ⟨i, e⟩ = β ∧ y ∈ (Q i).bandPart e} := by
  ext y
  simp only [BallPair.bandPart, mem_ofPred_eq, h.figure_eq]
  constructor
  · rintro ⟨b, hy, p, hp, e⟩
    obtain ⟨⟨i, f⟩, hi, hl, q, hq, e'⟩ := h.band_surj b β p hp
    dsimp only at hi e'
    obtain ⟨h₁, h₂⟩ := (h.toBall_iff ⟨i, hi⟩ (xor b (T.exchanged i)) y _
      (sphere_subset_closedBall ((G i).band f q).2)).1 (by
        rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        exact ⟨hy, e.trans e'.symm⟩)
    exact ⟨⟨i, hi⟩, f, hl, _, h₁, q, hq, h₂⟩
  · rintro ⟨i, f, hl, c, hy, q, hq, e⟩
    obtain ⟨lo, hi', σ, -, hlo, hhi, hp⟩ := h.band_eq ⟨i, f⟩ i.2
    obtain ⟨h₁, h₂⟩ := (h.mem_band_iff (hp c) hq).1 ⟨hy, e⟩
    exact ⟨_, h₁, _, bandPlace_mem hlo hhi hq, hl ▸ h₂⟩

end BlockTree

end Canon.ShadowRow

end
