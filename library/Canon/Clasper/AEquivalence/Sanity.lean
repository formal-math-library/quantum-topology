/-
Tests of the `A`-degree of a graph clasper, of `A_k`-moves and of `A_k`-equivalence: the count of
disk-leaves and nodes component by component on a decomposed subset of the line, the `A`-degree
of connected and of admissible graph claspers and of a clasper with two components (the split
Y-clasper), the moves of `A`-degree zero and in dimensions
other than three, the generated equivalence relation, a real `A_2`-move: surgery on the
standard edge clasps the link of two loops, which is not an equivalence of links, a real
`A_1`-move: surgery on an edge from a leaf to a disk-leaf, which clasps the same two loops, and
an `A_4`-move: surgery on the Y-tree, with three disk-leaves and a node; in a Hausdorff
manifold, the `A`-degree of a tree clasper, twice the degree when the tree clasper is strict, so
that a `C_k`-move is an `A_{2k}`-move; and `A_1`- and `A_2`-moves between string links in a
thickened surface, a manifold with boundary: on a trivial string link on two strings over two
points of an embedded plane, around every point of an oriented surface without boundary, in the
thickened 2-sphere and in the thickening of a compact connected oriented surface.
-/
import Canon.Clasper.AEquivalence
import Canon.Clasper.Graph.Sanity
import Canon.Clasper.CMove.Sanity
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Clasper.ClaspLinking
import Canon.Lemmas.Clasper.LeafEdge
import Canon.Lemmas.Clasper.SplitY
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.Clasper.CylinderEdge
import Canon.Clasper.StringLink
import Canon.Surface.CompactConnectedOriented

namespace Clasper.AEquivalenceSanity

open scoped Manifold ContDiff
open Set

/-! ### Counting disk-leaves and nodes component by component

The pieces are intervals of the line: the component `[0, 1]` is made of the disk-leaf
`[0, 1/2]` and the node `[1/2, 1]`, the component `[2, 5]` of the disk-leaves `[2, 3]`, `[3, 4]`
and the node `[4, 5]`. -/

/-- The component `[0, 1]` contains one disk-leaf and one node: the count is `2`. -/
theorem componentADegree_line_left {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    componentADegree (Icc (0 : ℝ) 1 ∪ Icc 2 5) ![Icc (0 : ℝ) (1 / 2), Icc 2 3, Icc 3 4]
      ![Icc (1 / 2 : ℝ) 1, Icc 4 5] x = 2 := by
  unfold componentADegree
  rw [connectedComponentIn_line_left hx, setOf_first_subset_line_left,
    setOf_second_subset_line_left, ncard_singleton, ncard_singleton]

/-- The component `[2, 5]` contains two disk-leaves and one node: the count is `3`. -/
theorem componentADegree_line_right {x : ℝ} (hx : x ∈ Icc (2 : ℝ) 5) :
    componentADegree (Icc (0 : ℝ) 1 ∪ Icc 2 5) ![Icc (0 : ℝ) (1 / 2), Icc 2 3, Icc 3 4]
      ![Icc (1 / 2 : ℝ) 1, Icc 4 5] x = 3 := by
  unfold componentADegree
  rw [connectedComponentIn_line_right hx, setOf_first_subset_line_right,
    setOf_second_subset_line_right, ncard_singleton, ncard_pair (by decide)]

/-- The least count over the two components `[0, 1]` (one disk-leaf, one node) and `[2, 5]` (two
disk-leaves, one node) is `2`: the minimum is taken, and nodes are counted. -/
theorem minComponentADegree_line :
    minComponentADegree (Icc (0 : ℝ) 1 ∪ Icc 2 5) ![Icc (0 : ℝ) (1 / 2), Icc 2 3, Icc 3 4]
      ![Icc (1 / 2 : ℝ) 1, Icc 4 5] = 2 := by
  unfold minComponentADegree
  rw [image_union_eq_pair (nonempty_Icc.2 zero_le_one) (nonempty_Icc.2 (by norm_num))
    (fun x hx => componentADegree_line_left hx) (fun x hx => componentADegree_line_right hx)]
  exact sInf_pair_nat (by norm_num)

/-- Without any piece the least count is `0`. -/
theorem minComponentADegree_empty {X : Type*} [TopologicalSpace X] {nd nn : ℕ}
    (diskLeaf : Fin nd → Set X) (node : Fin nn → Set X) :
    minComponentADegree (∅ : Set X) diskLeaf node = 0 := by
  unfold minComponentADegree
  rw [image_empty, Nat.sInf_empty]

/-! ### The `A`-degree of a graph clasper -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M} {γ : Set M}

/-- The `A`-degree of a connected graph clasper is the number of its disk-leaves plus the number
of its nodes. -/
theorem aDegree_of_isConnected (G : GraphClasper o γ) (h : IsConnected G.carrier) :
    G.aDegree = G.numDiskLeaves + G.numNodes := by
  have key : ∀ x ∈ G.carrier, componentADegree G.carrier G.diskLeaf G.node x =
      G.numDiskLeaves + G.numNodes := by
    intro x hx
    unfold componentADegree
    rw [h.isPreconnected.connectedComponentIn hx]
    have h1 : {d : Fin G.numDiskLeaves | G.diskLeaf d ⊆ G.carrier} = univ :=
      eq_univ_of_forall fun d => G.diskLeaf_subset_carrier d
    have h2 : {v : Fin G.numNodes | G.node v ⊆ G.carrier} = univ :=
      eq_univ_of_forall fun v => G.node_subset_carrier v
    rw [h1, h2, ncard_univ, ncard_univ, Nat.card_fin, Nat.card_fin]
  obtain ⟨x, hx⟩ := h.nonempty
  have himage : componentADegree G.carrier G.diskLeaf G.node '' G.carrier =
      {G.numDiskLeaves + G.numNodes} := by
    ext m
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact key y hy
    · rintro rfl
      exact ⟨x, hx, key x hx⟩
  unfold GraphClasper.aDegree minComponentADegree
  rw [himage, csInf_singleton]

/-- The `A`-degree of a graph clasper is at most the number of disk-leaves and nodes of each of
its components. -/
theorem aDegree_le_componentADegree (G : GraphClasper o γ) {x : M} (hx : x ∈ G.carrier) :
    G.aDegree ≤ componentADegree G.carrier G.diskLeaf G.node x :=
  Nat.sInf_le (mem_image_of_mem _ hx)

/-- The `A`-degree of a graph clasper with at least one constituent is the number of disk-leaves
and nodes of one of its components. -/
theorem exists_aDegree_eq (G : GraphClasper o γ) (h : G.carrier.Nonempty) :
    ∃ x ∈ G.carrier, G.aDegree = componentADegree G.carrier G.diskLeaf G.node x := by
  obtain ⟨x, hx, hx'⟩ := Nat.sInf_mem (h.image (componentADegree G.carrier G.diskLeaf G.node))
  exact ⟨x, hx, hx'.symm⟩

/-- The `A`-degree of the graph clasper without constituents is `0`. -/
theorem aDegree_emptyClasper (o : Manifold.Orientation I M) (γ : Set M) :
    (GraphClasper.emptyClasper o γ).aDegree = 0 := by
  unfold GraphClasper.aDegree
  rw [GraphClasper.carrier_emptyClasper]
  exact minComponentADegree_empty _ _

/-- An admissible graph clasper has `A`-degree `0` only if it has no constituents; otherwise
every component contains a disk-leaf, so that the `A`-degree is at least `1`. -/
theorem aDegree_eq_zero_iff (G : GraphClasper o γ) (hadm : G.IsAdmissible) :
    G.aDegree = 0 ↔ G.carrier = ∅ := by
  constructor
  · intro h0
    by_contra hne
    obtain ⟨x, hx, hdeg⟩ := exists_aDegree_eq G (nonempty_iff_ne_empty.2 hne)
    obtain ⟨d, hd⟩ := hadm x hx
    have hpos : 0 < {d : Fin G.numDiskLeaves |
        G.diskLeaf d ⊆ connectedComponentIn G.carrier x}.ncard :=
      (ncard_pos).2 ⟨d, hd⟩
    rw [h0] at hdeg
    unfold componentADegree at hdeg
    omega
  · intro h
    unfold GraphClasper.aDegree
    rw [h]
    exact minComponentADegree_empty _ _

/-- The graph clasper `stdTree` of the space `ℝ × ℂ`, two disk-leaves joined by an edge, is
connected, so its `A`-degree is `2 + 0`. -/
theorem aDegree_stdTree : stdTree.aDegree = 2 := by
  rw [aDegree_of_isConnected stdTree isConnected_stdTree_carrier, stdTree_counts.2.1,
    stdTree_counts.2.2.1]

/-- The `A`-degree is the least count over the components, not the count of all disk-leaves and
nodes.  The split Y-clasper has two components: a Y-clasper, a node joined to three leaves,
which counts `1`, and a basic clasper, two leaves joined by an edge, which counts `0`.  Its
`A`-degree is `0`. -/
theorem aDegree_splitY : splitY.aDegree = 0 := by
  have h := aDegree_le_componentADegree splitY splitY_mem_carrier
  have h0 : componentADegree splitY.carrier splitY.diskLeaf splitY.node
      (hexChart 0 0 4 (0, 1)) = 0 := by
    unfold componentADegree
    have h1 : {d : Fin splitY.numDiskLeaves | splitY.diskLeaf d ⊆
        connectedComponentIn splitY.carrier (hexChart 0 0 4 (0, 1))} = ∅ :=
      eq_empty_of_forall_notMem fun d => (show Fin 0 from d).elim0
    have h2 : {v : Fin splitY.numNodes | splitY.node v ⊆
        connectedComponentIn splitY.carrier (hexChart 0 0 4 (0, 1))} = ∅ :=
      eq_empty_of_forall_notMem fun v hv => splitY_node_not_subset v hv
    rw [h1, h2, ncard_empty, ncard_empty]
  omega

/-- An admissible graph clasper with a constituent has `A`-degree at least `1`, as `stdTree`. -/
theorem one_le_aDegree (G : GraphClasper o γ) (hadm : G.IsAdmissible) (h : G.carrier.Nonempty) :
    1 ≤ G.aDegree := by
  rcases Nat.eq_zero_or_pos G.aDegree with h0 | h0
  · exact absurd ((aDegree_eq_zero_iff G hadm).1 h0) (nonempty_iff_ne_empty.1 h)
  · exact h0

/-- In a Hausdorff manifold, the `A`-degree of a tree clasper and the number of its leaves add
up to twice its number of nodes plus two, twice its degree: a tree clasper with `n` nodes has
`n + 2` leaves and disk-leaves. -/
theorem aDegree_add_numLeaves_of_isTree [T2Space M] (T : GraphClasper o γ) (hT : T.IsTree) :
    T.aDegree + T.numLeaves = 2 * T.degree := by
  have h := hT.numLeaves_add_numDiskLeaves
  rw [aDegree_of_isConnected T hT.1]
  unfold GraphClasper.degree
  omega

/-- In a Hausdorff manifold, the `A`-degree of a strict tree clasper is twice its degree: a
strict tree clasper of degree `k` has `k - 1` nodes and `k + 1` disk-leaves. -/
theorem aDegree_of_isTree_of_isStrict [T2Space M] (T : GraphClasper o γ) (hT : T.IsTree)
    (hS : T.IsStrict) : T.aDegree = 2 * T.degree := by
  have h := aDegree_add_numLeaves_of_isTree T hT
  have h' := hS.2
  omega

/-! ### `A_k`-moves -/

/-- An `A_0`-move is an equivalence of links: the only admissible graph clasper of `A`-degree `0`
is the one without constituents, and surgery on it changes nothing. -/
theorem isAMove_zero_iff (o : Manifold.Orientation I M) (γ γ' : Link I M P c) :
    γ.IsAMove o 0 γ' ↔ γ.Equivalent γ' := by
  constructor
  · rintro ⟨G, γ₁, hadm, hdeg, hsurg, heq⟩
    have h1 := G.isEmpty_of_carrier_eq_empty ((aDegree_eq_zero_iff G hadm).1 hdeg)
    rw [hsurg.eq_of_isEmpty h1] at heq
    exact heq
  · intro h
    exact ⟨GraphClasper.emptyClasper o γ.carrier, γ, GraphClasper.isStrict_emptyClasper.1,
      aDegree_emptyClasper o _, ⟨id, (GraphClasper.isSurgeryMap_emptyClasper_iff id).2 rfl,
        fun _ _ => rfl, fun _ _ => rfl⟩, h⟩

/-- Claspers live in manifolds of dimension three: in any other dimension there is no `A_k`-move
for `k ≥ 1`. -/
theorem not_isAMove_of_finrank_ne (h : Module.finrank ℝ E ≠ 3) {k : ℕ} (hk : 1 ≤ k)
    (γ γ' : Link I M P c) : ¬ γ.IsAMove o k γ' := by
  rintro ⟨G, γ₁, hadm, hdeg, -, -⟩
  rw [(aDegree_eq_zero_iff G hadm).2 (hadm.carrier_eq_empty_of_finrank_ne h)] at hdeg
  omega

/-- An `A_k`-move followed by an equivalence of links is an `A_k`-move. -/
theorem isAMove_of_isAMove_of_equivalent {k : ℕ} {γ γ' γ'' : Link I M P c}
    (h : γ.IsAMove o k γ') (h' : γ'.Equivalent γ'') : γ.IsAMove o k γ'' := by
  obtain ⟨G, γ₁, hadm, hdeg, hsurg, heq⟩ := h
  exact ⟨G, γ₁, hadm, hdeg, hsurg, heq.trans h'⟩

/-- In a Hausdorff manifold, a `C_k`-move is an `A_{2k}`-move: a strict tree clasper of degree
`k` is an admissible graph clasper of `A`-degree `2k`. -/
theorem isAMove_of_isCMove [T2Space M] {k : ℕ} {γ γ' : Link I M P c} (h : γ.IsCMove o k γ') :
    γ.IsAMove o (2 * k) γ' := by
  obtain ⟨T, γ₁, hT, hS, hdeg, hsurg, heq⟩ := h
  exact ⟨T, γ₁, hS.1, by rw [aDegree_of_isTree_of_isStrict T hT hS, hdeg], hsurg, heq⟩

/-! ### `A_k`-equivalence -/

/-- `A_k`-equivalence is an equivalence relation. -/
theorem aEquivalent_equivalence (o : Manifold.Orientation I M) (k : ℕ) :
    Equivalence (Link.AEquivalent (P := P) (c := c) o k) :=
  Relation.EqvGen.is_equivalence _

/-- Equivalent links are `A_k`-equivalent. -/
theorem aEquivalent_of_equivalent (o : Manifold.Orientation I M) (k : ℕ) {γ γ' : Link I M P c}
    (h : γ.Equivalent γ') : γ.AEquivalent o k γ' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- Links related by an `A_k`-move are `A_k`-equivalent. -/
theorem aEquivalent_of_isAMove {k : ℕ} {γ γ' : Link I M P c} (h : γ.IsAMove o k γ') :
    γ.AEquivalent o k γ' :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- `A_k`-equivalence is the smallest equivalence relation that contains the `A_k`-moves and the
equivalence of links. -/
theorem of_aEquivalent_of_equivalence (o : Manifold.Orientation I M) (k : ℕ)
    {r : Link I M P c → Link I M P c → Prop} (hr : Equivalence r)
    (hmove : ∀ γ₁ γ₂ : Link I M P c, γ₁.IsAMove o k γ₂ → r γ₁ γ₂)
    (hequiv : ∀ γ₁ γ₂ : Link I M P c, γ₁.Equivalent γ₂ → r γ₁ γ₂) {γ γ' : Link I M P c}
    (h : γ.AEquivalent o k γ') : r γ γ' := by
  induction h with
  | rel γ₁ γ₂ h =>
    rcases h with h | h
    · exact hmove γ₁ γ₂ h
    · exact hequiv γ₁ γ₂ h
  | refl γ₁ => exact hr.refl γ₁
  | symm γ₁ γ₂ _ ih => exact hr.symm ih
  | trans γ₁ γ₂ γ₃ _ _ ih₁ ih₂ => exact hr.trans ih₁ ih₂

/-- If every `A_k`-move is an equivalence of links, then `A_k`-equivalence is equivalence of
links. -/
theorem aEquivalent_iff_equivalent_of_forall (o : Manifold.Orientation I M) (k : ℕ)
    (hmove : ∀ γ₁ γ₂ : Link I M P c, γ₁.IsAMove o k γ₂ → γ₁.Equivalent γ₂) (γ γ' : Link I M P c) :
    γ.AEquivalent o k γ' ↔ γ.Equivalent γ' :=
  ⟨of_aEquivalent_of_equivalence o k
    ⟨Link.Equivalent.refl, Link.Equivalent.symm, Link.Equivalent.trans⟩ hmove fun _ _ h => h,
    aEquivalent_of_equivalent o k⟩

/-- `A_0`-equivalence is equivalence of links. -/
theorem aEquivalent_zero_iff (o : Manifold.Orientation I M) (γ γ' : Link I M P c) :
    γ.AEquivalent o 0 γ' ↔ γ.Equivalent γ' :=
  aEquivalent_iff_equivalent_of_forall o 0 (fun γ₁ γ₂ h => (isAMove_zero_iff o γ₁ γ₂).1 h) γ γ'

/-- In a manifold whose dimension is not three, `A_k`-equivalence is equivalence of links. -/
theorem aEquivalent_iff_equivalent_of_finrank_ne (h : Module.finrank ℝ E ≠ 3)
    (o : Manifold.Orientation I M) (k : ℕ) (γ γ' : Link I M P c) :
    γ.AEquivalent o k γ' ↔ γ.Equivalent γ' := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact aEquivalent_zero_iff o γ γ'
  · exact aEquivalent_iff_equivalent_of_forall o k
      (fun γ₁ γ₂ h' => absurd h' (not_isAMove_of_finrank_ne h hk γ₁ γ₂)) γ γ'

/-- In a Hausdorff manifold, `C_k`-equivalent links are `A_{2k}`-equivalent. -/
theorem aEquivalent_of_cEquivalent [T2Space M] {k : ℕ} {γ γ' : Link I M P c}
    (h : γ.CEquivalent o k γ') : γ.AEquivalent o (2 * k) γ' :=
  Relation.EqvGen.mono (fun _ _ h' => h'.imp isAMove_of_isCMove id) _ _ h

end

/-! ### A real `A_2`-move

The standard edge for the link of two loops has two disk-leaves and no node, and surgery on it
clasps the two loops. -/

/-- The standard edge for the link of two loops is connected, with two disk-leaves and no node:
its `A`-degree is `2`. -/
theorem aDegree_loopTree : Link.loopTree.aDegree = 2 :=
  aDegree_of_isConnected _ (isConnected_edgeTree_carrier _ _)

/-- **An `A_2`-move that is not an equivalence.**  Surgery on the standard edge from the link of
two loops, realised by the map `claspSurgery`, is an `A_2`-move; the Gauss linking integral of
the two components is `0` before the move and `4π` after it, so the linking number changes from
`0` to `1` and the result is not equivalent to the link of two loops. -/
theorem exists_isAMove_loopLink_not_equivalent :
    ∃ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      Link.loopLink.IsAMove stdOr 2 γ' ∧ Link.loopLink.AEquivalent stdOr 2 γ' ∧
      modelLinking (Link.loopLink.toFun 0) (Link.loopLink.toFun 1) = 0 ∧
      modelLinking (γ'.toFun 0) (γ'.toFun 1) = 4 * Real.pi ∧ ¬ γ'.Equivalent Link.loopLink := by
  obtain ⟨γ', h, -, h0, h1, hne⟩ := Link.exists_isSimpleCMove_loopLink_not_equivalent
  have hmove : Link.loopLink.IsAMove stdOr 2 γ' :=
    ⟨Link.loopTree, γ', Link.loopTree_spec.2.1.1, aDegree_loopTree, h, Link.Equivalent.refl γ'⟩
  exact ⟨γ', hmove, aEquivalent_of_isAMove hmove, h0, h1, hne⟩

/-- `A_2`-equivalence is strictly coarser than equivalence of links: the link of two loops and
its image under surgery on the standard edge are `A_2`-equivalent and not equivalent. -/
theorem exists_aEquivalent_not_equivalent :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      γ.AEquivalent stdOr 2 γ' ∧ ¬ γ.Equivalent γ' := by
  obtain ⟨γ', -, h, -, -, hne⟩ := exists_isAMove_loopLink_not_equivalent
  exact ⟨Link.loopLink, γ', h, fun h' => hne h'.symm⟩

/-- The relation `IsAMove` depends on `k`: the link of two loops is related to its clasped image
by an `A_2`-move and not by an `A_0`-move. -/
theorem exists_isAMove_two_not_isAMove_zero :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      γ.IsAMove stdOr 2 γ' ∧ ¬ γ.IsAMove stdOr 0 γ' := by
  obtain ⟨γ', h, -, -, -, hne⟩ := exists_isAMove_loopLink_not_equivalent
  exact ⟨Link.loopLink, γ', h, fun h' => hne ((isAMove_zero_iff stdOr _ _).1 h').symm⟩

/-! ### A real `A_1`-move

An admissible graph clasper may have leaves.  The edge from a leaf to a disk-leaf is placed so
that the first of the two loops runs through the hole of the leaf and the second loop through
the disk-leaf.  It has one disk-leaf and no node, and surgery on it clasps the two loops. -/

/-- The edge from a leaf to a disk-leaf as a graph clasper for the link of two loops: the first
loop runs through the hole of the leaf, without meeting the chart of the leaf, and the second
loop runs once through the disk-leaf. -/
noncomputable def loopLeafEdge : GraphClasper stdOr Link.loopLink.carrier :=
  leafEdge Link.loopLink.carrier
    (fun p hp h => by
      have h0 := (Link.mem_carrier_loopLink_iff hp.1).1 h
      have h2 : (2 : ℝ) / 5 < ‖p.2‖ := hp.2
      rw [h0, norm_zero] at h2
      norm_num at h2)
    ⟨{0}, fun ζ hζ => by rw [Finset.mem_singleton.1 hζ]; norm_num, fun p hp => by
      rw [Finset.mem_singleton]
      exact Link.stdFlip_mem_carrier_loopLink_iff hp⟩

/-- The clasper `loopLeafEdge` is admissible and not strict: it is connected, with one leaf, one
disk-leaf and no node, so its `A`-degree is `1`; the leaf is not counted. -/
theorem loopLeafEdge_spec :
    loopLeafEdge.IsAdmissible ∧ ¬ loopLeafEdge.IsStrict ∧ loopLeafEdge.numLeaves = 1 ∧
      loopLeafEdge.numDiskLeaves = 1 ∧ loopLeafEdge.numNodes = 0 ∧ loopLeafEdge.aDegree = 1 := by
  refine ⟨isAdmissible_leafEdge, fun h => ?_, rfl, rfl, rfl,
    aDegree_of_isConnected _ isConnected_leafEdge_carrier⟩
  have h1 : (1 : ℕ) = 0 := h.2
  exact one_ne_zero h1

/-- **An `A_1`-move that is not an equivalence.**  Surgery on the edge from a leaf to a
disk-leaf from the link of two loops, realised by the map `claspSurgery`, is an `A_1`-move.  It
drags the loop through the disk-leaf once around the leaf, through whose hole the other loop
runs: the Gauss linking integral of the two components becomes `4π`, and the result is not
equivalent to the link of two loops.  The same link results from the `A_2`-move of surgery on
the standard edge: a leaf around a strand acts as a disk-leaf crossed by the strand. -/
theorem exists_isAMove_one_loopLink_not_equivalent :
    ∃ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      Link.loopLink.IsSurgery loopLeafEdge γ' ∧ Link.loopLink.IsAMove stdOr 1 γ' ∧
      Link.loopLink.IsAMove stdOr 2 γ' ∧
      modelLinking (γ'.toFun 0) (γ'.toFun 1) = 4 * Real.pi ∧ ¬ γ'.Equivalent Link.loopLink := by
  obtain ⟨γ', h, -, hγ'⟩ := Link.exists_isSurgery_of_isSurgeryMap (γ := Link.loopLink)
    (G := loopLeafEdge) (isSurgeryMap_leafEdge_claspSurgery _ _ _)
  have h2 : Link.loopLink.IsSurgery Link.loopTree γ' :=
    ⟨claspSurgery, Link.isSurgeryMap_loopTree_claspSurgery, fun i => i.elim0, hγ'⟩
  have e0 : γ'.toFun 0 = fun t => claspSurgery (leafLoops 0 t) := funext (hγ' 0)
  have e1 : γ'.toFun 1 = fun t => claspSurgery (leafLoops 1 t) := funext (hγ' 1)
  refine ⟨γ', h, ⟨loopLeafEdge, γ', loopLeafEdge_spec.1, loopLeafEdge_spec.2.2.2.2.2, h,
    Link.Equivalent.refl γ'⟩, ⟨Link.loopTree, γ', Link.loopTree_spec.2.1.1, aDegree_loopTree, h2,
    Link.Equivalent.refl γ'⟩, ?_, Link.not_equivalent_of_eq_claspSurgery (fun _ _ => rfl) hγ'⟩
  rw [e0, e1]
  exact modelLinking_claspSurgery_leafLoops

/-- An `A_1`-move need not be an equivalence of links: the link of two loops and its image under
surgery on the edge from a leaf to a disk-leaf are related by an `A_1`-move and not
equivalent. -/
theorem exists_isAMove_one_not_equivalent :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      γ.IsAMove stdOr 1 γ' ∧ ¬ γ.Equivalent γ' := by
  obtain ⟨γ', -, h, -, -, hne⟩ := exists_isAMove_one_loopLink_not_equivalent
  exact ⟨Link.loopLink, γ', h, fun h' => hne h'.symm⟩

/-- `A_1`-equivalence is strictly coarser than equivalence of links. -/
theorem exists_aEquivalent_one_not_equivalent :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      γ.AEquivalent stdOr 1 γ' ∧ ¬ γ.Equivalent γ' := by
  obtain ⟨γ, γ', h, hne⟩ := exists_isAMove_one_not_equivalent
  exact ⟨γ, γ', aEquivalent_of_isAMove h, hne⟩

/-! ### An `A_4`-move: the Y-tree

The Y-tree for the link of three loops is connected, with three disk-leaves and one node. -/

/-- The Y-tree, for any set in standard position, is connected, with three disk-leaves and one
node: its `A`-degree is `4`, the node being counted. -/
theorem aDegree_yTree (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) :
    (yTree γ hn hd).aDegree = 4 :=
  aDegree_of_isConnected _ isConnected_yTree_carrier

/-- The Y-tree for the link of three loops has `A`-degree `4`. -/
theorem aDegree_yLinkTree : Link.yLinkTree.aDegree = 4 :=
  aDegree_yTree _ _ _

/-- Surgery on the Y-tree from the link of three loops is an `A_4`-move, and it is a `C_2`-move:
the `A`-degree counts the three disk-leaves and the node, the degree counts the node. -/
theorem exists_isAMove_yLink :
    ∃ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3,
      Link.yLink.IsAMove stdOr 4 γ' ∧ Link.yLink.AEquivalent stdOr 4 γ' ∧
      Link.yLink.IsCMove stdOr 2 γ' := by
  obtain ⟨γ', h, -, hc, -⟩ := Link.exists_isSimpleCMove_yLink
  have hmove : Link.yLink.IsAMove stdOr 4 γ' :=
    ⟨Link.yLinkTree, γ', Link.yLinkTree_spec.2.1.1, aDegree_yLinkTree, h, Link.Equivalent.refl γ'⟩
  exact ⟨γ', hmove, aEquivalent_of_isAMove hmove, hc⟩

/-! ### `A_k`-moves between string links

A thickened surface `S × [0, 1]` is a manifold with boundary, and the string links in it are
links made of arcs.  The trivial string link on two strings is changed there by an `A_1`-move,
surgery on the image of the edge from a leaf to a disk-leaf, and by an `A_2`-move, surgery on
the image of the standard edge. -/

section StringLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] [IsManifold I 1 S] [BoundarylessManifold I S]

/-- Example (`A_1`- and `A_2`-moves between string links in a thickened surface).  Let `e` be a
smooth embedding of the plane in an oriented surface `S` without boundary which preserves
orientation, and give the thickened surface `S × [0, 1]` the product orientation.  The trivial
string link on two strings over the points `e 0` and `e (26/5)` is related by an `A_1`-move to a
string link over the same points: the image of the edge from a leaf to a disk-leaf is an
admissible graph clasper for it with one disk-leaf and no node, the first string running through
the hole of the leaf and the second through the disk-leaf, and it is tame.  It is also related
by an `A_2`-move to a string link, by surgery on the image of the standard edge. -/
theorem exists_isAMove_trivialStringLink_of_isEmbedding [IsManifold I ∞ S]
    {o : Manifold.Orientation I S} {e : ℂ → S} (he : ContMDiff 𝓘(ℝ, ℂ) I ∞ e)
    (hemb : Topology.IsEmbedding e)
    (hor : PlanarDomain.planeOrientation.Preserves o e) (x : Fin 2 → S)
    (hx : Function.Injective x) (h0 : x 0 = e 0) (h1 : x 1 = e (26 / 5)) :
    ∃ γ₁ γ₂ : StringLink I x,
      (trivialStringLink (I := I) x hx).IsAMove (o.prod (Manifold.Orientation.icc 0 1)) 1 γ₁ ∧
        (trivialStringLink (I := I) x hx).AEquivalent
          (o.prod (Manifold.Orientation.icc 0 1)) 1 γ₁ ∧
        (trivialStringLink (I := I) x hx).IsAMove (o.prod (Manifold.Orientation.icc 0 1)) 2 γ₂ ∧
        (trivialStringLink (I := I) x hx).AEquivalent
          (o.prod (Manifold.Orientation.icc 0 1)) 2 γ₂ := by
  obtain ⟨γ₂, -, hc, -⟩ := Link.exists_isSimpleCMove_trivialStringLink_of_isEmbedding he hemb hor
    x hx h0 h1
  have hmove₂ := isAMove_of_isCMove hc
  obtain rfl : x = cylinderPoints e := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  obtain ⟨hadm, hconn, -, -, -, htame⟩ := stdLeafEdge_spec
  obtain ⟨f, hf⟩ := exists_isSurgeryMap_cylinderClasper he hemb hor htame
  obtain ⟨γ₁, hs, -⟩ := Link.exists_isSurgery_of_isSurgeryMap hf
  have hdeg : (cylinderClasper he hemb hor stdLeafEdge).aDegree = 1 :=
    aDegree_of_isConnected _ (isConnected_carrier_cylinderClasper he hemb hor hconn)
  have hmove₁ : (trivialStringLink (I := I) (cylinderPoints e) hx).IsAMove
      (o.prod (Manifold.Orientation.icc 0 1)) 1 γ₁ :=
    ⟨cylinderClasper he hemb hor stdLeafEdge, γ₁, isAdmissible_cylinderClasper he hemb hor hadm,
      hdeg, hs, Link.Equivalent.refl γ₁⟩
  exact ⟨γ₁, γ₂, hmove₁, aEquivalent_of_isAMove hmove₁, hmove₂, aEquivalent_of_isAMove hmove₂⟩

/-- Example (string links in every thickened surface).  Let `S` be an oriented surface without
boundary, modelled on an inner product space of dimension two, and `x₀` a point of `S`.  In the
thickened surface `S × [0, 1]` with the product orientation there is a trivial string link on
two strings, one of them over `x₀`, which is related by an `A_1`-move to a string link and by an
`A_2`-move to a string link. -/
theorem exists_isAMove_trivialStringLink_surface {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {S : Type*}
    [TopologicalSpace S] [T2Space S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
    (o : Manifold.Orientation 𝓘(ℝ, E) S) (x₀ : S) :
    ∃ (x : Fin 2 → S) (hx : Function.Injective x) (γ₁ γ₂ : StringLink 𝓘(ℝ, E) x),
      x 0 = x₀ ∧
        (trivialStringLink (I := 𝓘(ℝ, E)) x hx).IsAMove
          (o.prod (Manifold.Orientation.icc 0 1)) 1 γ₁ ∧
        (trivialStringLink (I := 𝓘(ℝ, E)) x hx).AEquivalent
          (o.prod (Manifold.Orientation.icc 0 1)) 1 γ₁ ∧
        (trivialStringLink (I := 𝓘(ℝ, E)) x hx).IsAMove
          (o.prod (Manifold.Orientation.icc 0 1)) 2 γ₂ ∧
        (trivialStringLink (I := 𝓘(ℝ, E)) x hx).AEquivalent
          (o.prod (Manifold.Orientation.icc 0 1)) 2 γ₂ := by
  obtain ⟨e, he, hemb, hor, he0⟩ := exists_planeEmbedding hE o x₀
  obtain ⟨γ₁, γ₂, h⟩ := exists_isAMove_trivialStringLink_of_isEmbedding he hemb hor
    (cylinderPoints e) (injective_cylinderPoints hemb.injective) rfl rfl
  exact ⟨cylinderPoints e, injective_cylinderPoints hemb.injective, γ₁, γ₂, he0, h⟩

/-- Example (string links in the thickened sphere).  In the thickened 2-sphere `S² × [0, 1]`, the
thickening of a compact connected oriented surface, with the product of the orientation of the
sphere and of the orientation of the interval, there is over every point of the sphere and a
second point a trivial string link on two strings which is related by an `A_1`-move to a string
link and by an `A_2`-move to a string link. -/
theorem exists_isAMove_trivialStringLink_sphere
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (x : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (hx : Function.Injective x) (γ₁ γ₂ : StringLink (𝓡 2) x),
      x 0 = x₀ ∧
        (trivialStringLink (I := 𝓡 2) x hx).IsAMove
          ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.icc 0 1)) 1 γ₁ ∧
        (trivialStringLink (I := 𝓡 2) x hx).AEquivalent
          ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.icc 0 1)) 1 γ₁ ∧
        (trivialStringLink (I := 𝓡 2) x hx).IsAMove
          ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.icc 0 1)) 2 γ₂ ∧
        (trivialStringLink (I := 𝓡 2) x hx).AEquivalent
          ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.icc 0 1)) 2 γ₂ :=
  exists_isAMove_trivialStringLink_surface finrank_euclideanSpace_fin _ x₀

/-- Example (the thickening of a compact connected oriented surface).  Let `T` be a compact
connected oriented surface without boundary, over an inner product space of dimension two as
model; the 2-sphere is one.  In the thickened surface, with the product of the orientation of
`T` and of the orientation of the interval, there is over every point and a second point a
trivial string link on two strings which is related by an `A_1`-move to a string link and by an
`A_2`-move to a string link. -/
theorem exists_isAMove_trivialStringLink_compactConnectedOriented {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Type*}
    [TopologicalSpace S] [T2Space S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
    (T : Surface.CompactConnectedOriented 𝓘(ℝ, E) S) (x₀ : S) :
    ∃ (x : Fin 2 → S) (hx : Function.Injective x) (γ₁ γ₂ : StringLink 𝓘(ℝ, E) x),
      x 0 = x₀ ∧
        (trivialStringLink (I := 𝓘(ℝ, E)) x hx).IsAMove
          (T.orientation.prod (Manifold.Orientation.icc 0 1)) 1 γ₁ ∧
        (trivialStringLink (I := 𝓘(ℝ, E)) x hx).AEquivalent
          (T.orientation.prod (Manifold.Orientation.icc 0 1)) 1 γ₁ ∧
        (trivialStringLink (I := 𝓘(ℝ, E)) x hx).IsAMove
          (T.orientation.prod (Manifold.Orientation.icc 0 1)) 2 γ₂ ∧
        (trivialStringLink (I := 𝓘(ℝ, E)) x hx).AEquivalent
          (T.orientation.prod (Manifold.Orientation.icc 0 1)) 2 γ₂ :=
  exists_isAMove_trivialStringLink_surface T.finrank_eq_two T.orientation x₀

end StringLink

end Clasper.AEquivalenceSanity
