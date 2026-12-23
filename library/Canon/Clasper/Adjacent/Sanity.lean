/-
Tests of the definitions of adjacent constituents of a clasper.
-/
import Canon.Clasper.Adjacent
import Canon.Clasper.Graph.Sanity
import Canon.Lemmas.Clasper.EdgeIncidence
import Canon.Lemmas.Clasper.LeafEdge
import Canon.Lemmas.Clasper.YTree
import Canon.Lemmas.Clasper.BoxExample
import Canon.Topology.Knot.Clasper.Basic

/-!
# Tests for adjacent constituents

* Both relations are symmetric in the two constituents, and an edge that connects two
  constituents makes them adjacent; they depend on the surface and its pieces only, not on
  which discs are boxes.
* In terms of an atlas of star charts: an edge connects `P` and `Q` exactly when `P` is the
  constituent at one of its two ends and so is `Q`; for different `P` and `Q`, exactly when they
  are the constituents at its two ends.  An edge is incident to at most two constituents, a leaf
  and a disk-leaf have one incident edge each, and every constituent is adjacent to itself.
* The relation agrees with the one for claspers given by parametrised pieces, which is read off
  from the ends of the bands, when the constituents are different and the sets are the same.
* Examples in `ℝ × ℂ`: the two disk-leaves of the strict tree clasper of degree one are
  adjacent; in the tree clasper without nodes made of an annulus, a band and a disc, the leaf
  and the disk-leaf are adjacent; in the Y-tree the node is adjacent to each of the three
  disk-leaves, each edge connects the node with one disk-leaf, and two different disk-leaves
  are not adjacent; the same holds for the box of the Y-tree with its disc read as a box.
-/

namespace Clasper

open scoped Manifold ContDiff

namespace BoxedClasper

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- An edge connects `P` and `Q` exactly when it connects `Q` and `P`. -/
theorem connectedBy_comm (G : BoxedClasper o γ) (e : Fin G.numEdges)
    (P Q : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :
    G.ConnectedBy e P Q ↔ G.ConnectedBy e Q P :=
  and_comm

/-- Adjacency is symmetric. -/
theorem adjacent_comm (G : BoxedClasper o γ)
    (P Q : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :
    G.Adjacent P Q ↔ G.Adjacent Q P :=
  exists_congr fun e => connectedBy_comm G e P Q

/-- Two constituents are adjacent exactly when some edge meets both. -/
theorem adjacent_iff_exists_inter (G : BoxedClasper o γ)
    (P Q : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :
    G.Adjacent P Q ↔
      ∃ e, (G.edge e ∩ G.constituent P).Nonempty ∧ (G.edge e ∩ G.constituent Q).Nonempty :=
  Iff.rfl

/-- Whether an edge connects two constituents depends only on the surface and its pieces, not
on which of the discs are boxes. -/
theorem connectedBy_toBoxedClasper_iff (G : BoxedClasper o γ) (e : Fin G.numEdges)
    (P Q : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :
    G.toGraphClasper.toBoxedClasper.ConnectedBy e P Q ↔ G.ConnectedBy e P Q :=
  Iff.rfl

/-- Adjacency depends only on the surface and its pieces, not on which of the discs are
boxes. -/
theorem adjacent_toBoxedClasper_iff (G : BoxedClasper o γ)
    (P Q : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :
    G.toGraphClasper.toBoxedClasper.Adjacent P Q ↔ G.Adjacent P Q :=
  Iff.rfl

/-- The constituents of a clasper are its leaves, its disk-leaves, and its nodes and boxes. -/
theorem constituent_apply (G : BoxedClasper o γ) (l : Fin G.numLeaves) (d : Fin G.numDiskLeaves)
    (v : Fin G.numNodes) :
    G.constituent (Sum.inl l) = G.leaf l ∧ G.constituent (Sum.inr (Sum.inl d)) = G.diskLeaf d ∧
      G.constituent (Sum.inr (Sum.inr v)) = G.node v :=
  ⟨rfl, rfl, rfl⟩

/-- In terms of an atlas of star charts: an edge connects `P` and `Q` exactly when `P` is the
constituent at one of its two ends, and `Q` is the constituent at one of its two ends. -/
theorem connectedBy_iff_of_isAtlas (G : BoxedClasper o γ)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) (e : Fin G.numEdges)
    (P Q : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :
    G.ConnectedBy e P Q ↔ (∃ b, endConstituent (ends.symm (e, b)) = P) ∧
      ∃ b, endConstituent (ends.symm (e, b)) = Q :=
  and_congr (h.edge_inter_nonempty_iff_exists e P) (h.edge_inter_nonempty_iff_exists e Q)

/-- In terms of an atlas of star charts: an edge connects two different constituents exactly
when they are the constituents at its two ends. -/
theorem connectedBy_iff_of_isAtlas_of_ne (G : BoxedClasper o γ)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) (e : Fin G.numEdges)
    {P Q : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes} (hPQ : P ≠ Q) :
    G.ConnectedBy e P Q ↔ ∃ b, endConstituent (ends.symm (e, b)) = P ∧
      endConstituent (ends.symm (e, !b)) = Q := by
  rw [connectedBy_iff_of_isAtlas G h]
  constructor
  · rintro ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩
    have hbb : b' = !b := by
      cases b <;> cases b'
      · exact absurd (hb.symm.trans hb') hPQ
      · rfl
      · rfl
      · exact absurd (hb.symm.trans hb') hPQ
    exact ⟨b, hb, hbb ▸ hb'⟩
  · rintro ⟨b, hb, hb'⟩
    exact ⟨⟨b, hb⟩, ⟨!b, hb'⟩⟩

/-- Every constituent is adjacent to itself: it has an incident edge. -/
theorem adjacent_self (G : BoxedClasper o γ)
    (P : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) : G.Adjacent P P := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  have hx : endConstituent (Sum.map id (Sum.map id fun v => (v, (0 : Fin 3))) P) = P := by
    rcases P with l | d | v <;> rfl
  have key := h.edge_inter_endConstituent_nonempty
    (Sum.map id (Sum.map id fun v => (v, (0 : Fin 3))) P)
  rw [hx] at key
  exact ⟨_, key, key⟩

/-- An edge is incident to at most two constituents: if it connects two different constituents
`P` and `Q`, then every constituent that it meets is `P` or `Q`. -/
theorem ConnectedBy.eq_or_eq {G : BoxedClasper o γ} {e : Fin G.numEdges}
    {P Q R : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes} (h : G.ConnectedBy e P Q)
    (hPQ : P ≠ Q) (hR : (G.edge e ∩ G.constituent R).Nonempty) : R = P ∨ R = Q := by
  obtain ⟨ends, twist, χ, hA⟩ := G.exists_atlas'
  obtain ⟨b, hb, hb'⟩ := (connectedBy_iff_of_isAtlas_of_ne G hA e hPQ).1 h
  obtain ⟨c, hc⟩ := (hA.edge_inter_nonempty_iff_exists e R).1 hR
  by_cases hcb : c = b
  · exact Or.inl (by rw [← hc, hcb, hb])
  · have : c = !b := by
      cases b <;> cases c <;> simp_all
    exact Or.inr (by rw [← hc, this, hb'])

/-- A leaf has just one incident edge: two edges that connect it with other constituents are
equal. -/
theorem ConnectedBy.edge_eq_of_leaf {G : BoxedClasper o γ} {e e' : Fin G.numEdges}
    {l : Fin G.numLeaves} {Q Q' : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes}
    (h : G.ConnectedBy e (Sum.inl l) Q) (h' : G.ConnectedBy e' (Sum.inl l) Q') : e = e' := by
  obtain ⟨ends, twist, χ, hA⟩ := G.exists_atlas'
  have key : ∀ e₁ : Fin G.numEdges, (∃ b, endConstituent (ends.symm (e₁, b)) = Sum.inl l) →
      e₁ = (ends (Sum.inl l)).1 := by
    rintro e₁ ⟨b, hb⟩
    have hx : ends.symm (e₁, b) = Sum.inl l := by
      generalize ends.symm (e₁, b) = x at hb
      rcases x with l' | d | v
      · exact congrArg Sum.inl (Sum.inl.inj hb)
      · exact absurd hb (by simp [endConstituent])
      · exact absurd hb (by simp [endConstituent])
    rw [← hx, Equiv.apply_symm_apply]
  rw [key e ((connectedBy_iff_of_isAtlas G hA e _ _).1 h).1,
    key e' ((connectedBy_iff_of_isAtlas G hA e' _ _).1 h').1]

/-- A disk-leaf has just one incident edge. -/
theorem ConnectedBy.edge_eq_of_diskLeaf {G : BoxedClasper o γ} {e e' : Fin G.numEdges}
    {d : Fin G.numDiskLeaves} {Q Q' : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes}
    (h : G.ConnectedBy e (Sum.inr (Sum.inl d)) Q)
    (h' : G.ConnectedBy e' (Sum.inr (Sum.inl d)) Q') : e = e' := by
  obtain ⟨ends, twist, χ, hA⟩ := G.exists_atlas'
  have key : ∀ e₁ : Fin G.numEdges,
      (∃ b, endConstituent (ends.symm (e₁, b)) = Sum.inr (Sum.inl d)) →
        e₁ = (ends (Sum.inr (Sum.inl d))).1 := by
    rintro e₁ ⟨b, hb⟩
    have hx : ends.symm (e₁, b) = Sum.inr (Sum.inl d) := by
      generalize ends.symm (e₁, b) = x at hb
      rcases x with l' | d' | v
      · exact absurd hb (by simp [endConstituent])
      · exact congrArg (fun d => Sum.inr (Sum.inl d)) (Sum.inl.inj (Sum.inr.inj hb))
      · exact absurd hb (by simp [endConstituent])
    rw [← hx, Equiv.apply_symm_apply]
  rw [key e ((connectedBy_iff_of_isAtlas G hA e _ _).1 h).1,
    key e' ((connectedBy_iff_of_isAtlas G hA e' _ _).1 h').1]

omit [IsManifold I 1 M] in
/-- For claspers given by parametrised pieces, boxes allowed, where an edge connects the
constituents at the two ends of its band: it connects two different constituents exactly when
its band meets both. -/
theorem _root_.Clasper.connectedBy_iff_inter [IsManifold I ∞ M] {L : LinkPattern I M}
    {γ' : L.Link} (G' : Clasper γ') (e : G'.Edge) {c c' : G'.Constituent} (hne : c ≠ c') :
    G'.ConnectedBy e c c' ↔
      (Set.range (G'.band e).toFun ∩ Set.range (G'.piece c)).Nonempty ∧
        (Set.range (G'.band e).toFun ∩ Set.range (G'.piece c')).Nonempty := by
  have hmeet : ∀ b, (Set.range (G'.band e).toFun ∩
      Set.range (G'.piece (G'.target (e, b)))).Nonempty := by
    intro b
    obtain ⟨z, -, hz⟩ := G'.end_mem e b 0
    exact ⟨_, ⟨_, rfl⟩, ⟨z, hz⟩⟩
  have hend : ∀ c₁, (Set.range (G'.band e).toFun ∩ Set.range (G'.piece c₁)).Nonempty →
      G'.target (e, false) = c₁ ∨ G'.target (e, true) = c₁ := by
    rintro c₁ ⟨_, ⟨p, rfl⟩, ⟨z, hz⟩⟩
    rcases G'.band_meets e p c₁ z hz.symm with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hmeet false, hmeet true⟩
    · exact ⟨hmeet true, hmeet false⟩
  · rintro ⟨h1, h2⟩
    rcases hend c h1 with h1 | h1 <;> rcases hend c' h2 with h2 | h2
    · exact absurd (h1.symm.trans h2) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (h1.symm.trans h2) hne

/-- Link with the relation for claspers given by parametrised pieces: an edge of a clasper
connects two constituents which are, as sets, a band and two different constituents of such a
clasper exactly when that band connects those constituents. -/
theorem connectedBy_iff_clasper [IsManifold I ∞ M] {L : LinkPattern I M} {γ' : L.Link}
    (G' : Clasper γ') (e' : G'.Edge) {c c' : G'.Constituent} (hne : c ≠ c')
    (G : BoxedClasper o (Set.range γ'.toFun)) (e : Fin G.numEdges)
    (P Q : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes)
    (he : G.edge e = Set.range (G'.band e').toFun) (hP : G.constituent P = Set.range (G'.piece c))
    (hQ : G.constituent Q = Set.range (G'.piece c')) :
    G.ConnectedBy e P Q ↔ G'.ConnectedBy e' c c' := by
  rw [Clasper.connectedBy_iff_inter G' e' hne, ← he, ← hP, ← hQ]
  exact Iff.rfl

end General

/-! ### Examples in `ℝ × ℂ` -/

/-- In a flat graph clasper on the hexagonal lattice an edge connects `P` and `Q` exactly when
each of them is the constituent at one of its two ends. -/
theorem connectedBy_hexLatticeClasper_iff {nl nd nn ne : ℕ} {γ : Set (ℝ × ℂ)}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
    {k m n : Fin nl ⊕ Fin nd ⊕ Fin nn → ℤ} {h : IsHexLayout ends k m n}
    {hl : ∀ l, ∀ p ∈ leafDomain,
      hexChart (k (Sum.inl l)) (m (Sum.inl l)) (n (Sum.inl l)) p ∉ γ}
    {hn : ∀ v, ∀ p ∈ nodeDomain, hexChart (k (Sum.inr (Sum.inr v))) (m (Sum.inr (Sum.inr v)))
      (n (Sum.inr (Sum.inr v))) p ∉ γ}
    {hd : ∀ d, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ ∀ p ∈ diskLeafDomain,
      hexChart (k (Sum.inr (Sum.inl d))) (m (Sum.inr (Sum.inl d))) (n (Sum.inr (Sum.inl d))) p ∈
        γ ↔ p.2 ∈ F}
    (e : Fin ne) (P Q : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    (hexLatticeClasper γ ends k m n h hl hn hd).toBoxedClasper.ConnectedBy e P Q ↔
      (∃ b, endConstituent (ends.symm (e, b)) = P) ∧
        ∃ b, endConstituent (ends.symm (e, b)) = Q :=
  connectedBy_iff_of_isAtlas (hexLatticeClasper γ ends k m n h hl hn hd).toBoxedClasper
    (isAtlas_hexLattice γ ends k m n h hl hn hd) e P Q

/-- The edge of the two discs joined by the standard band connects the two disk-leaves. -/
theorem connectedBy_edgeTree (γ : Set (ℝ × ℂ))
    (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F) :
    (edgeTree γ hγ).toBoxedClasper.ConnectedBy (0 : Fin 1) (Sum.inr (Sum.inl (0 : Fin 2)))
      (Sum.inr (Sum.inl (1 : Fin 2))) := by
  have key : (∃ b, endConstituent (exEnds.symm ((0 : Fin 1), b)) =
      (Sum.inr (Sum.inl (0 : Fin 2)) : Fin 0 ⊕ Fin 2 ⊕ Fin 0)) ∧
        ∃ b, endConstituent (exEnds.symm ((0 : Fin 1), b)) =
          (Sum.inr (Sum.inl (1 : Fin 2)) : Fin 0 ⊕ Fin 2 ⊕ Fin 0) := by
    decide
  exact (connectedBy_iff_of_isAtlas (edgeTree γ hγ).toBoxedClasper (isAtlas_example γ hγ) _ _ _).2 key

/-- The two disk-leaves of the standard strict tree clasper of degree one are adjacent. -/
theorem adjacent_stdTree :
    stdTree.toBoxedClasper.Adjacent (Sum.inr (Sum.inl (0 : Fin 2))) (Sum.inr (Sum.inl (1 : Fin 2))) :=
  ⟨(0 : Fin 1), connectedBy_edgeTree _ _⟩

/-- The annulus joined by the standard band to a disc is a tree clasper with no node. -/
theorem isTree_leafEdge (γ : Set (ℝ × ℂ)) (hl : ∀ p ∈ leafDomain, p ∉ γ)
    (hd : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ ↔ p.2 ∈ F) :
    (leafEdge γ hl hd).IsTree ∧ (leafEdge γ hl hd).numNodes = 0 := by
  refine ⟨⟨isConnected_leafEdge_carrier, ?_⟩, rfl⟩
  have h : (⋃ v, (leafEdge γ hl hd).node v) ∪ ⋃ e, (leafEdge γ hl hd).edge e = stdBand := by
    ext p
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨v, -⟩ | ⟨e, he⟩)
      · exact v.elim0
      · exact (leafEdge_edge e).subset he
    · exact fun h => Or.inr ⟨(0 : Fin 1), (leafEdge_edge 0).superset h⟩
  rw [h]
  have := convex_stdBand.contractibleSpace ⟨_, two_mem_stdBand⟩
  infer_instance

/-- In the tree clasper with no node made of an annulus, a band and a disc, the edge connects
the leaf and the disk-leaf. -/
theorem connectedBy_leafEdge (γ : Set (ℝ × ℂ)) (hl : ∀ p ∈ leafDomain, p ∉ γ)
    (hd : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ ↔ p.2 ∈ F) :
    (leafEdge γ hl hd).toBoxedClasper.ConnectedBy (0 : Fin 1) (Sum.inl (0 : Fin 1))
      (Sum.inr (Sum.inl (0 : Fin 1))) := by
  have key : (∃ b, endConstituent (leafEdgeEnds.symm ((0 : Fin 1), b)) =
      (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1 ⊕ Fin 0)) ∧
        ∃ b, endConstituent (leafEdgeEnds.symm ((0 : Fin 1), b)) =
          (Sum.inr (Sum.inl (0 : Fin 1)) : Fin 1 ⊕ Fin 1 ⊕ Fin 0) := by
    decide
  exact (connectedBy_hexLatticeClasper_iff _ _ _).2 key

/-- In the tree clasper with no node made of an annulus, a band and a disc, the disk-leaf is
adjacent to the leaf. -/
theorem adjacent_leafEdge (γ : Set (ℝ × ℂ)) (hl : ∀ p ∈ leafDomain, p ∉ γ)
    (hd : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ ↔ p.2 ∈ F) :
    (leafEdge γ hl hd).toBoxedClasper.Adjacent (Sum.inr (Sum.inl (0 : Fin 1))) (Sum.inl (0 : Fin 1)) :=
  ⟨(0 : Fin 1), (connectedBy_comm _ _ _ _).1 (connectedBy_leafEdge γ hl hd)⟩

/-- In the Y-tree the edge `e` connects the node with the disk-leaf `e`, and it is incident to
no other constituent. -/
theorem connectedBy_yTree_iff (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F)
    (e : Fin 3) (P Q : Fin 0 ⊕ Fin 3 ⊕ Fin 1) :
    (yTree γ hn hd).toBoxedClasper.ConnectedBy e P Q ↔
      (P = Sum.inr (Sum.inr 0) ∨ P = Sum.inr (Sum.inl e)) ∧
        (Q = Sum.inr (Sum.inr 0) ∨ Q = Sum.inr (Sum.inl e)) := by
  have key : ∀ (e : Fin 3) (P : Fin 0 ⊕ Fin 3 ⊕ Fin 1),
      (∃ b, endConstituent (yEnds.symm (e, b)) = P) ↔
        (P = Sum.inr (Sum.inr 0) ∨ P = Sum.inr (Sum.inl e)) := by
    decide
  exact (connectedBy_hexLatticeClasper_iff e P Q).trans (and_congr (key e P) (key e Q))

/-- The node of the Y-tree, a strict tree clasper, is adjacent to each of its three
disk-leaves. -/
theorem adjacent_yTree_node_diskLeaf (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) (d : Fin 3) :
    (yTree γ hn hd).toBoxedClasper.Adjacent (Sum.inr (Sum.inr (0 : Fin 1))) (Sum.inr (Sum.inl d)) :=
  ⟨d, (connectedBy_yTree_iff γ hn hd d _ _).2 ⟨Or.inl rfl, Or.inr rfl⟩⟩

/-- Two different disk-leaves of the Y-tree are not adjacent. -/
theorem not_adjacent_yTree_diskLeaf (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) (d d' : Fin 3)
    (h : d ≠ d') :
    ¬ (yTree γ hn hd).toBoxedClasper.Adjacent (Sum.inr (Sum.inl d)) (Sum.inr (Sum.inl d')) := by
  rintro ⟨e, he⟩
  obtain ⟨h1, h2⟩ := (connectedBy_yTree_iff γ hn hd e _ _).1 he
  have e1 : d = e := by
    rcases h1 with h1 | h1
    · exact absurd (Sum.inr.inj h1) Sum.inl_ne_inr
    · exact Sum.inl.inj (Sum.inr.inj h1)
  have e2 : d' = e := by
    rcases h2 with h2 | h2
    · exact absurd (Sum.inr.inj h2) Sum.inl_ne_inr
    · exact Sum.inl.inj (Sum.inr.inj h2)
  exact h (e1.trans e2.symm)

/-- Adjacency in the Y-tree: two constituents are adjacent exactly when they are equal or one
of them is the node. -/
theorem adjacent_yTree_iff (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F)
    (P Q : Fin 0 ⊕ Fin 3 ⊕ Fin 1) :
    (yTree γ hn hd).toBoxedClasper.Adjacent P Q ↔ P = Q ∨ P = Sum.inr (Sum.inr 0) ∨ Q = Sum.inr (Sum.inr 0) := by
  have key : (yTree γ hn hd).toBoxedClasper.Adjacent P Q ↔ ∃ e : Fin 3,
      (P = Sum.inr (Sum.inr 0) ∨ P = Sum.inr (Sum.inl e)) ∧
        (Q = Sum.inr (Sum.inr 0) ∨ Q = Sum.inr (Sum.inl e)) :=
    exists_congr fun e => connectedBy_yTree_iff γ hn hd e P Q
  have hself : ∀ R : Fin 0 ⊕ Fin 3 ⊕ Fin 1, ∃ e : Fin 3,
      R = Sum.inr (Sum.inr 0) ∨ R = Sum.inr (Sum.inl e) := by
    decide
  rw [key]
  constructor
  · rintro ⟨e, rfl | rfl, hQ⟩
    · exact Or.inr (Or.inl rfl)
    · rcases hQ with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · obtain ⟨e, he⟩ := hself P
      exact ⟨e, he, he⟩
    · obtain ⟨e, he⟩ := hself Q
      exact ⟨e, Or.inl rfl, he⟩
    · obtain ⟨e, he⟩ := hself P
      exact ⟨e, he, Or.inl rfl⟩

/-- In the Y-tree with its disc read as a box the edge `e` connects the box with the disk-leaf
`e`, and it is incident to no other constituent. -/
theorem connectedBy_yBox_iff (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F)
    (k e : Fin 3) (P Q : Fin 0 ⊕ Fin 3 ⊕ Fin 1) :
    (yBox γ hn hd k).ConnectedBy e P Q ↔
      (P = Sum.inr (Sum.inr 0) ∨ P = Sum.inr (Sum.inl e)) ∧
        (Q = Sum.inr (Sum.inr 0) ∨ Q = Sum.inr (Sum.inl e)) :=
  connectedBy_yTree_iff γ hn hd e P Q

/-- Adjacency in the Y-tree with its disc read as a box: two constituents are adjacent exactly
when they are equal or one of them is the box.  So the box is adjacent to each of the three
disk-leaves, and two different disk-leaves are not adjacent. -/
theorem adjacent_yBox_iff (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F)
    (k : Fin 3) (P Q : Fin 0 ⊕ Fin 3 ⊕ Fin 1) :
    (yBox γ hn hd k).Adjacent P Q ↔ P = Q ∨ P = Sum.inr (Sum.inr 0) ∨ Q = Sum.inr (Sum.inr 0) :=
  adjacent_yTree_iff γ hn hd P Q

end BoxedClasper

end Clasper
