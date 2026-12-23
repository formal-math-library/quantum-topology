/-
Tests of the `A_k`-moves as surgeries: the claspers of the moves (the standard edge, the edge for
the link of two loops in the 3-sphere, the edge from a leaf to a disk-leaf, the Y-tree, the
hexagonal ring, the caterpillars of every degree, and claspers which are not admissible); the
degree of a clasper with several components; the link with the relation `IsAMove` of the library,
which is a move followed by an equivalence; the moves of degree zero and in dimensions other than
three; real `A_1`-, `A_2`- and `A_4`-moves, of which the first two clasp the link of two loops and
change the linking number; the descent from `A_k`-moves to `A_l`-moves for `l ≤ k`; and moves on
string links in thickened surfaces.
-/
import Canon.Clasper.AMove
import Canon.Clasper.AEquivalence.Sanity
import Canon.Lemmas.Clasper.ADegree
import Canon.Lemmas.Clasper.Caterpillar
import Canon.Lemmas.Clasper.MoveDescent
import Canon.Lemmas.Clasper.SphereEdge

namespace Clasper.AMoveSanity

open scoped Manifold ContDiff

/-! ### The claspers of the `A_k`-moves -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M} {γ : Set M}

/-- Property. A connected graph clasper is a clasper of an `A_k`-move exactly when it has a
disk-leaf and its disk-leaves and nodes are `k` in all. -/
theorem isAMoveClasper_iff_of_isConnected (k : ℕ) (G : GraphClasper o γ)
    (hc : IsConnected G.carrier) :
    G.IsAMoveClasper k ↔ 0 < G.numDiskLeaves ∧ G.numDiskLeaves + G.numNodes = k := by
  unfold GraphClasper.IsAMoveClasper
  rw [GraphClasper.isAdmissible_iff_of_isConnected hc, G.aDegree_of_isConnected hc]

/-- Property. A graph clasper is a clasper of an `A_k`-move for at most one `k`. -/
theorem eq_of_isAMoveClasper {k l : ℕ} (G : GraphClasper o γ) (hk : G.IsAMoveClasper k)
    (hl : G.IsAMoveClasper l) : k = l :=
  hk.2.symm.trans hl.2

/-- Property (the source's range `k ≥ 1`). A clasper of an `A_k`-move with at least one
constituent has `k ≥ 1`, and the only clasper of an `A_0`-move is the one without
constituents. -/
theorem isAMoveClasper_zero_iff (G : GraphClasper o γ) :
    G.IsAMoveClasper 0 ↔ G.carrier = ∅ := by
  constructor
  · rintro ⟨hadm, h0⟩
    exact (AEquivalenceSanity.aDegree_eq_zero_iff G hadm).1 h0
  · intro h
    refine ⟨fun x hx => ?_, G.aDegree_of_carrier_eq_empty h⟩
    rw [h] at hx
    exact hx.elim

/-- Property (several components: the least count). The union of a connected graph clasper
with `d ≥ 1` disk-leaves and `n` nodes and of an admissible graph clasper each of whose
components has at least `d + n` disk-leaves and nodes is a clasper of an `A_{d+n}`-move: the
degree is the least count over the components, not the count of all disk-leaves and nodes. -/
theorem isAMoveClasper_sum {G₁ G₂ : GraphClasper o γ}
    (h : ∃ (N₁ : Set M) (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M) (N₂ : Set M)
      (κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M),
      G₁.IsSurgeryTube N₁ κ₁ ∧ G₂.IsSurgeryTube N₂ κ₂ ∧ Disjoint N₁ N₂)
    (hconn : IsConnected G₁.carrier) (hdl : 0 < G₁.numDiskLeaves) (hadm : G₂.IsAdmissible)
    (hle : G₁.numDiskLeaves + G₁.numNodes ≤ G₂.aDegree) :
    (G₁.sum G₂ h).IsAMoveClasper (G₁.numDiskLeaves + G₁.numNodes) :=
  ⟨GraphClasper.isAdmissible_sum_of_isConnected h hconn hdl hadm,
    GraphClasper.aDegree_sum_of_isConnected h hconn hle⟩

/-- Non-example. A graph clasper without disk-leaves whose surface is not empty is not
admissible: it is a clasper of no `A_k`-move. -/
theorem not_isAMoveClasper_of_numDiskLeaves_eq_zero (k : ℕ) (G : GraphClasper o γ)
    (h0 : G.numDiskLeaves = 0) (hne : G.carrier.Nonempty) : ¬ G.IsAMoveClasper k := by
  rintro ⟨hadm, -⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨d, -⟩ := hadm x hx
  exact absurd h0 d.pos.ne'

end General

/-- Example. The standard edge for the two lines, two disk-leaves joined by an edge, is a
clasper of an `A_2`-move. -/
theorem isAMoveClasper_stdTree : stdTree.IsAMoveClasper 2 :=
  (isAMoveClasper_iff_of_isConnected 2 stdTree isConnected_stdTree_carrier).2
    ⟨Nat.two_pos, rfl⟩

/-- Example, in the setting of the source. In the 3-sphere, the clasper with one edge for the link
of two loops, one loop through each of its two disk-leaves, is a clasper of an `A_2`-move. -/
theorem isAMoveClasper_sphereEdge : sphereEdge.IsAMoveClasper 2 :=
  (isAMoveClasper_iff_of_isConnected 2 sphereEdge sphereEdge_spec.1.1).2 ⟨Nat.two_pos, rfl⟩

/-- Example (leaves are allowed and not counted). The edge from a leaf to a disk-leaf for the
two lines is a clasper of an `A_1`-move. -/
theorem isAMoveClasper_stdLeafEdge : stdLeafEdge.IsAMoveClasper 1 :=
  (isAMoveClasper_iff_of_isConnected 1 stdLeafEdge isConnected_leafEdge_carrier).2
    ⟨Nat.one_pos, rfl⟩

/-- Example (nodes are counted). The Y-tree, three disk-leaves joined to a node, for any set in
standard position, is a clasper of an `A_4`-move. -/
theorem isAMoveClasper_yTree (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) :
    (yTree γ hn hd).IsAMoveClasper 4 :=
  (isAMoveClasper_iff_of_isConnected 4 _ isConnected_yTree_carrier).2 ⟨Nat.succ_pos 2, rfl⟩

/-- Example (a graph clasper that is not a tree). The hexagonal ring, six nodes on a ring, each
joined to a disk-leaf, is a clasper of an `A_12`-move. -/
theorem isAMoveClasper_hexRing : hexRing.IsAMoveClasper 12 ∧ ¬ hexRing.IsTree :=
  ⟨(isAMoveClasper_iff_of_isConnected 12 hexRing isConnected_hexRing_carrier).2
    ⟨Nat.succ_pos 5, rfl⟩, not_isTree_hexRing⟩

/-- Example (every degree `k ≥ 1` occurs). The caterpillar with `m` nodes, `m + 1` disk-leaves
and a root which is a leaf (`nl = 1`) or one more disk-leaf (`nr = 1`) is a clasper of an
`A_k`-move for `k = 2m + 1 + nr`. -/
theorem isAMoveClasper_caterpillar (m : ℕ) {nl nr : ℕ} (h : nl + nr = 1) :
    (caterpillar m h).IsAMoveClasper (2 * m + 1 + nr) := by
  refine (isAMoveClasper_iff_of_isConnected _ _ (isConnected_caterpillar_carrier m h)).2
    ⟨?_, ?_⟩
  · show 0 < m + 1 + nr
    omega
  · show m + 1 + nr + m = 2 * m + 1 + nr
    omega

/-- Non-example. The Y-clasper in the 3-sphere, a node joined to three leaves, has no
disk-leaf: it is a clasper of no `A_k`-move. -/
theorem not_isAMoveClasper_sphereY (k : ℕ) : ¬ sphereY.IsAMoveClasper k :=
  not_isAMoveClasper_of_numDiskLeaves_eq_zero k sphereY rfl isConnected_sphereY_carrier.nonempty

/-- Non-example. The split Y-clasper, a Y-clasper and a basic clasper, has no disk-leaf: it is a
clasper of no `A_k`-move, although the least count over its components is `0`. -/
theorem not_isAMoveClasper_splitY (k : ℕ) : ¬ splitY.IsAMoveClasper k :=
  not_isAMoveClasper_of_numDiskLeaves_eq_zero k splitY rfl ⟨_, splitY_mem_carrier⟩

/-! ### `A_k`-moves -/

section Move

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- Property (one notion). Two links are related by an `A_k`-move in the sense of the library
exactly when an `A_k`-move on the first link results in a link equivalent to the second. -/
theorem isAMove_iff_exists_isAMoveResult (k : ℕ) (γ γ' : Link I M P c) :
    γ.IsAMove o k γ' ↔ ∃ γ₁ : Link I M P c, γ.IsAMoveResult o k γ₁ ∧ γ₁.Equivalent γ' := by
  constructor
  · rintro ⟨G, γ₁, hadm, hdeg, hsurg, heq⟩
    exact ⟨γ₁, ⟨G, ⟨hadm, hdeg⟩, hsurg⟩, heq⟩
  · rintro ⟨γ₁, ⟨G, ⟨hadm, hdeg⟩, hsurg⟩, heq⟩
    exact ⟨G, γ₁, hadm, hdeg, hsurg, heq⟩

/-- Property (the clasper of a move). A connected graph clasper for a link is a clasper of an
`A_k`-move exactly when it has a disk-leaf and its disk-leaves and nodes are `k` in all, its
leaves not being counted; surgery on such a clasper is an `A_k`-move on the link. -/
theorem isAMoveResult_of_isConnected (k : ℕ) (γ γ' : Link I M P c)
    (G : GraphClasper o γ.carrier) (hc : IsConnected G.carrier) :
    (G.IsAMoveClasper k ↔ 0 < G.numDiskLeaves ∧ G.numDiskLeaves + G.numNodes = k) ∧
      (G.IsAMoveClasper k → γ.IsSurgery G γ' → γ.IsAMoveResult o k γ') :=
  ⟨isAMoveClasper_iff_of_isConnected k G hc, fun hG hs => ⟨G, hG, hs⟩⟩

/-- Property. The result of an `A_k`-move is related to the link by an `A_k`-move, and is
`A_k`-equivalent to it. -/
theorem isAMove_of_isAMoveResult {k : ℕ} {γ γ' : Link I M P c} (h : γ.IsAMoveResult o k γ') :
    γ.IsAMove o k γ' ∧ γ.AEquivalent o k γ' :=
  have h' : γ.IsAMove o k γ' :=
    (isAMove_iff_exists_isAMoveResult k γ γ').2 ⟨γ', h, Link.Equivalent.refl γ'⟩
  ⟨h', AEquivalenceSanity.aEquivalent_of_isAMove h'⟩

/-- Property (degree zero). An `A_0`-move does nothing: the only admissible graph clasper of
`A`-degree `0` is the one without constituents, and surgery on it gives the link back. -/
theorem isAMoveResult_zero_iff (γ γ' : Link I M P c) : γ.IsAMoveResult o 0 γ' ↔ γ' = γ := by
  constructor
  · rintro ⟨G, hG, hsurg⟩
    exact hsurg.eq_of_isEmpty
      (G.isEmpty_of_carrier_eq_empty ((isAMoveClasper_zero_iff G).1 hG))
  · rintro rfl
    exact ⟨GraphClasper.emptyClasper o γ'.carrier,
      (isAMoveClasper_zero_iff _).2 GraphClasper.carrier_emptyClasper,
      id, (GraphClasper.isSurgeryMap_emptyClasper_iff id).2 rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Non-example. Claspers live in manifolds of dimension three: in any other dimension there is
no `A_k`-move for `k ≥ 1`. -/
theorem not_isAMoveResult_of_finrank_ne (h : Module.finrank ℝ E ≠ 3) {k : ℕ} (hk : 1 ≤ k)
    (γ γ' : Link I M P c) : ¬ γ.IsAMoveResult o k γ' := fun h' =>
  AEquivalenceSanity.not_isAMove_of_finrank_ne h hk γ γ' (isAMove_of_isAMoveResult h').1

/-- Property (the moves descend). In a Hausdorff manifold the result of an `A_k`-move on a link
is the result of an `A_l`-move on it, for `1 ≤ l ≤ k`: a component with `l` disk-leaves and
nodes in all is added to the clasper, far from it and from the link, and the `A`-degree is the
least count over the components. -/
theorem isAMoveResult_of_le [T2Space M] {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    {γ γ' : Link I M P c} (h : γ.IsAMoveResult o k γ') : γ.IsAMoveResult o l γ' := by
  obtain ⟨T, fT, hT, hconn, hdl, rfl⟩ := exists_isSurgeryMap_caterpillar l hl
  obtain ⟨G, ⟨hadm, rfl⟩, f, hf, harc, hcirc⟩ := h
  obtain ⟨G', f', hf', hadm', hdeg', hγ⟩ := hf.exists_lower_aDegree hadm hT hconn hdl hlk
  exact ⟨G', ⟨hadm', hdeg'⟩, f', hf',
    fun i t => (harc i t).trans (hγ _ (γ.arc_mem_carrier i t)).symm,
    fun j s => (hcirc j s).trans (hγ _ (γ.circle_mem_carrier j s)).symm⟩

end Move

/-! ### Real moves -/

/-- Example (an `A_2`-move that is not an equivalence). Surgery on the standard edge from the
link of two loops, a clasper with two disk-leaves and no node, is an `A_2`-move; the Gauss
linking integral of the two components is `0` before the move and `4π` after it, so the result
is not equivalent to the link of two loops. -/
theorem exists_isAMoveResult_two_loopLink :
    ∃ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      Link.loopLink.IsAMoveResult stdOr 2 γ' ∧
      modelLinking (Link.loopLink.toFun 0) (Link.loopLink.toFun 1) = 0 ∧
      modelLinking (γ'.toFun 0) (γ'.toFun 1) = 4 * Real.pi ∧ ¬ γ'.Equivalent Link.loopLink := by
  obtain ⟨γ', h, -, h0, h1, hne⟩ := Link.exists_isSimpleCMove_loopLink_not_equivalent
  exact ⟨γ', ⟨Link.loopTree, ⟨Link.loopTree_spec.2.1.1, AEquivalenceSanity.aDegree_loopTree⟩, h⟩,
    h0, h1, hne⟩

/-- Example (an `A_1`-move that is not an equivalence). Surgery on the edge from a leaf to a
disk-leaf from the link of two loops, a clasper with one disk-leaf, one leaf and no node, is an
`A_1`-move.  It clasps the two loops: the Gauss linking integral of the two components becomes
`4π`, and the result is not equivalent to the link of two loops. -/
theorem exists_isAMoveResult_one_loopLink :
    ∃ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      Link.loopLink.IsAMoveResult stdOr 1 γ' ∧
      modelLinking (γ'.toFun 0) (γ'.toFun 1) = 4 * Real.pi ∧ ¬ γ'.Equivalent Link.loopLink := by
  obtain ⟨γ', h, -, -, h1, hne⟩ := AEquivalenceSanity.exists_isAMove_one_loopLink_not_equivalent
  exact ⟨γ', ⟨AEquivalenceSanity.loopLeafEdge, ⟨AEquivalenceSanity.loopLeafEdge_spec.1,
    AEquivalenceSanity.loopLeafEdge_spec.2.2.2.2.2⟩, h⟩, h1, hne⟩

/-- Example (the relation depends on `k`). The link of two loops has a result of an `A_2`-move
which is not a result of an `A_0`-move on it. -/
theorem exists_isAMoveResult_two_not_zero :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      γ.IsAMoveResult stdOr 2 γ' ∧ ¬ γ.IsAMoveResult stdOr 0 γ' := by
  obtain ⟨γ', h, -, -, hne⟩ := exists_isAMoveResult_two_loopLink
  refine ⟨Link.loopLink, γ', h, fun h0 => hne ?_⟩
  rw [(isAMoveResult_zero_iff Link.loopLink γ').1 h0]
  exact Link.Equivalent.refl _

/-- Example (an `A_4`-move). Surgery on the Y-tree from the link of three loops, a clasper with
three disk-leaves and a node, is an `A_4`-move. -/
theorem exists_isAMoveResult_yLink :
    ∃ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3,
      Link.yLink.IsAMoveResult stdOr 4 γ' := by
  obtain ⟨γ', h, -⟩ := Link.exists_isSimpleCMove_yLink
  exact ⟨γ', Link.yLinkTree, ⟨Link.yLinkTree_spec.2.1.1, AEquivalenceSanity.aDegree_yLinkTree⟩, h⟩

/-- Example (string links in the thickened sphere). In the thickened 2-sphere `S² × [0, 1]`, a
3-manifold with boundary, with the product orientation, there is over every point of the sphere
and a second point a trivial string link on two strings on which an `A_1`-move and an
`A_2`-move result in string links. -/
theorem exists_isAMoveResult_trivialStringLink_sphere
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (x : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (hx : Function.Injective x) (γ₁ γ₂ : StringLink (𝓡 2) x),
      x 0 = x₀ ∧
        (trivialStringLink (I := 𝓡 2) x hx).IsAMoveResult
          ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.icc 0 1)) 1 γ₁ ∧
        (trivialStringLink (I := 𝓡 2) x hx).IsAMoveResult
          ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.icc 0 1)) 2 γ₂ := by
  obtain ⟨x, hx, γ₁, γ₂, h0, h1, -, h2, -⟩ :=
    AEquivalenceSanity.exists_isAMove_trivialStringLink_sphere x₀
  obtain ⟨γ₁', h1', -⟩ := (isAMove_iff_exists_isAMoveResult 1 _ _).1 h1
  obtain ⟨γ₂', h2', -⟩ := (isAMove_iff_exists_isAMoveResult 2 _ _).1 h2
  exact ⟨x, hx, γ₁', γ₂', h0, h1', h2'⟩

end Clasper.AMoveSanity
