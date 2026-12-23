/-
Tests of the `A`-degree and `S`-degree of a connected graph clasper and of the degree of a strict
graph clasper: the link with the `A`-degree that `A_k`-moves use and with the degree of a tree
clasper; the integrality of the `S`-degree; the bounds for connected allowable and for admissible
graph claspers; the values on the standard edge, on the edge with one loop through each disk-leaf
in the 3-sphere, on the edge from a leaf to a disk-leaf, on the Y-tree, on the Y-clasper in the
3-sphere, on the H-tree, on the hexagonal ring, which is not a tree, and on the caterpillars,
which realise every `A`-degree; the degree of a clasper with several components, which is a
minimum over the components and not a total count.
-/
import Canon.Clasper.GraphDegree
import Canon.Clasper.AEquivalence.Sanity
import Canon.Clasper.YSurgery
import Canon.Lemmas.Clasper.ADegree
import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.Clasper.Caterpillar
import Canon.Lemmas.Clasper.HTree
import Canon.Lemmas.Clasper.MoveDescent
import Canon.Lemmas.Clasper.SphereEdge

namespace Clasper.GraphDegreeSanity

open scoped Manifold ContDiff

/-! ### The `A`-degree and the `S`-degree of a connected graph clasper -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- Property. The first entry is the `A`-degree that `A_k`-moves use: for a connected graph
clasper the least count of disk-leaves and nodes over the components is the count of all of
them. -/
theorem bidegree_fst_eq_aDegree (G : GraphClasper o γ) (hG : IsConnected G.carrier) :
    (G.bidegree hG).1 = G.aDegree :=
  (G.aDegree_of_isConnected hG).symm

/-- Property. The `S`-degree is half of the `A`-degree minus half of the number of leaves. -/
theorem bidegree_snd_eq_aDegree (G : GraphClasper o γ) (hG : IsConnected G.carrier) :
    (G.bidegree hG).2 = (G.aDegree : ℚ) / 2 - (G.numLeaves : ℚ) / 2 := by
  rw [G.aDegree_of_isConnected hG]
  unfold GraphClasper.bidegree
  push_cast
  ring

/-- Property (the claspers of a 3-manifold without link). For a connected graph clasper without
disk-leaves the `A`-degree is the number of nodes, and the `S`-degree is half the result of
subtracting the number of leaves from the number of nodes. -/
theorem bidegree_of_numDiskLeaves_eq_zero (G : GraphClasper o γ) (hG : IsConnected G.carrier)
    (hd : G.numDiskLeaves = 0) :
    G.bidegree hG = (G.numNodes, (G.numNodes : ℚ) / 2 - (G.numLeaves : ℚ) / 2) := by
  unfold GraphClasper.bidegree
  rw [hd]
  refine Prod.ext (Nat.zero_add _) ?_
  show (((0 : ℕ) : ℚ) + (G.numNodes : ℚ) - (G.numLeaves : ℚ)) / 2 =
    (G.numNodes : ℚ) / 2 - (G.numLeaves : ℚ) / 2
  push_cast
  ring

/-- Property. The `S`-degree is an integer: counting the ends of the edges, one at each leaf
and disk-leaf and three at each node, it is the number of edges minus the numbers of nodes and
of leaves. -/
theorem bidegree_snd_eq_numEdges (G : GraphClasper o γ) (hG : IsConnected G.carrier) :
    (G.bidegree hG).2 = (G.numEdges : ℚ) - (G.numNodes : ℚ) - (G.numLeaves : ℚ) := by
  have h : ((2 * G.numEdges : ℕ) : ℚ) =
      ((G.numLeaves + G.numDiskLeaves + 3 * G.numNodes : ℕ) : ℚ) :=
    congrArg _ G.two_mul_numEdges
  push_cast at h
  unfold GraphClasper.bidegree
  linarith

/-- Property. In a Hausdorff manifold a tree clasper with `n` nodes has `n + 2` leaves and
disk-leaves: its `A`-degree and its number of leaves add up to `2 (n + 1)`, and its `S`-degree
is `n + 1` minus the number of leaves. -/
theorem bidegree_of_isTree [T2Space M] (T : GraphClasper o γ) (hT : T.IsTree) :
    (T.bidegree hT.1).1 + T.numLeaves = 2 * (T.numNodes + 1) ∧
      (T.bidegree hT.1).2 = ((T.numNodes : ℚ) + 1) - (T.numLeaves : ℚ) := by
  have h := hT.numLeaves_add_numDiskLeaves
  have hq : ((T.numLeaves + T.numDiskLeaves : ℕ) : ℚ) = ((T.numNodes + 2 : ℕ) : ℚ) :=
    congrArg _ h
  push_cast at hq
  refine ⟨?_, ?_⟩
  · show T.numDiskLeaves + T.numNodes + T.numLeaves = 2 * (T.numNodes + 1)
    omega
  · unfold GraphClasper.bidegree
    linarith

/-- Property. In a Hausdorff manifold a strict tree clasper of degree `k`, with `k - 1` nodes
and `k + 1` disk-leaves, has `A`-degree `2k` and `S`-degree `k`. -/
theorem bidegree_of_isTree_of_isStrict [T2Space M] (T : GraphClasper o γ) (hT : T.IsTree)
    (hS : T.IsStrict) : T.bidegree hT.1 = (2 * T.degree, (T.degree : ℚ)) := by
  obtain ⟨h1, h2⟩ := bidegree_of_isTree T hT
  have hl : T.numLeaves = 0 := hS.2
  rw [hl] at h1 h2
  refine Prod.ext ?_ ?_
  · exact h1
  · rw [h2]
    unfold GraphClasper.degree
    push_cast
    ring

/-- Property (the bounds of the source). A connected allowable graph clasper in a Hausdorff
manifold has no disk-leaf, at least one node and at most two leaves more than nodes: its
`A`-degree is its number of nodes and is at least `1`, and its `S`-degree is at least `-1`. -/
theorem bidegree_of_isAllowable [T2Space M] (G : GraphClasper o γ) (hG : IsConnected G.carrier)
    (h : G.IsAllowable) :
    (G.bidegree hG).1 = G.numNodes ∧ 1 ≤ (G.bidegree hG).1 ∧ -1 ≤ (G.bidegree hG).2 := by
  have hd : G.numDiskLeaves = 0 := h.1
  have hn := h.numNodes_pos hG.nonempty
  have hl : ((G.numLeaves : ℕ) : ℚ) ≤ ((G.numNodes + 2 : ℕ) : ℚ) :=
    Nat.cast_le.2 (h.numLeaves_le hG)
  push_cast at hl
  have e : G.bidegree hG = (G.numNodes, (G.numNodes : ℚ) / 2 - (G.numLeaves : ℚ) / 2) :=
    bidegree_of_numDiskLeaves_eq_zero G hG hd
  rw [e]
  refine ⟨rfl, hn, ?_⟩
  show (-1 : ℚ) ≤ (G.numNodes : ℚ) / 2 - (G.numLeaves : ℚ) / 2
  linarith

/-- Property. A connected admissible graph clasper has a disk-leaf, so its `A`-degree is at
least `1`. -/
theorem one_le_bidegree_fst_of_isAdmissible (G : GraphClasper o γ) (hG : IsConnected G.carrier)
    (h : G.IsAdmissible) : 1 ≤ (G.bidegree hG).1 := by
  obtain ⟨x, hx⟩ := hG.nonempty
  obtain ⟨d, -⟩ := h x hx
  have := d.pos
  show 1 ≤ G.numDiskLeaves + G.numNodes
  omega

end General

/-! ### Values of the two degrees -/

/-- Value. The standard edge, two disk-leaves joined by an edge, is connected: `A`-degree `2`
and `S`-degree `1`. -/
theorem bidegree_stdTree :
    ∃ h : IsConnected stdTree.carrier, stdTree.bidegree h = (2, 1) := by
  refine ⟨isConnected_stdTree_carrier, Prod.ext rfl ?_⟩
  show (((2 : ℕ) : ℚ) + ((0 : ℕ) : ℚ) - ((0 : ℕ) : ℚ)) / 2 = 1
  norm_num

/-- Value, in the setting of the source. In the 3-sphere, the clasper with one edge for the link
of two loops, one loop through each of its two disk-leaves, is connected: `A`-degree `2` and
`S`-degree `1`. -/
theorem bidegree_sphereEdge :
    ∃ h : IsConnected sphereEdge.carrier, sphereEdge.bidegree h = (2, 1) := by
  refine ⟨sphereEdge_spec.1.1, Prod.ext rfl ?_⟩
  show (((2 : ℕ) : ℚ) + ((0 : ℕ) : ℚ) - ((0 : ℕ) : ℚ)) / 2 = 1
  norm_num

/-- Value. The edge from a leaf to a disk-leaf for the two lines is connected: `A`-degree `1`,
the leaf not being counted, and `S`-degree `0`, the leaf being subtracted. -/
theorem bidegree_stdLeafEdge :
    ∃ h : IsConnected stdLeafEdge.carrier, stdLeafEdge.bidegree h = (1, 0) := by
  refine ⟨isConnected_leafEdge_carrier, Prod.ext rfl ?_⟩
  show (((1 : ℕ) : ℚ) + ((0 : ℕ) : ℚ) - ((1 : ℕ) : ℚ)) / 2 = 0
  norm_num

/-- Value. The Y-tree, three disk-leaves joined to a node, for any set in standard position:
the node is counted, the `A`-degree is `4` and the `S`-degree is `2`. -/
theorem bidegree_yTree (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) :
    ∃ h : IsConnected (yTree γ hn hd).carrier, (yTree γ hn hd).bidegree h = (4, 2) := by
  refine ⟨isConnected_yTree_carrier, Prod.ext rfl ?_⟩
  show (((3 : ℕ) : ℚ) + ((1 : ℕ) : ℚ) - ((0 : ℕ) : ℚ)) / 2 = 2
  norm_num

/-- Value. The Y-clasper in the 3-sphere, a node joined to three leaves, for the empty link:
`A`-degree `1` and `S`-degree `-1`, the least values for a connected allowable graph clasper. -/
theorem bidegree_sphereY :
    ∃ h : IsConnected sphereY.carrier, sphereY.bidegree h = (1, -1) := by
  refine ⟨isConnected_sphereY_carrier, Prod.ext rfl ?_⟩
  show (((0 : ℕ) : ℚ) + ((1 : ℕ) : ℚ) - ((3 : ℕ) : ℚ)) / 2 = -1
  norm_num

/-- Value. The H-tree, two nodes and four leaves: `A`-degree `2` and `S`-degree `-1`. -/
theorem bidegree_hTree : ∃ h : IsConnected hTree.carrier, hTree.bidegree h = (2, -1) := by
  refine ⟨isConnected_hTree_carrier, Prod.ext rfl ?_⟩
  show (((0 : ℕ) : ℚ) + ((2 : ℕ) : ℚ) - ((4 : ℕ) : ℚ)) / 2 = -1
  norm_num

/-- Value. The hexagonal ring, six nodes on a ring, each joined to a disk-leaf; it is connected
and not a tree.  Its `A`-degree is `12` and its `S`-degree is `6`. -/
theorem bidegree_hexRing :
    ¬ hexRing.IsTree ∧ ∃ h : IsConnected hexRing.carrier, hexRing.bidegree h = (12, 6) := by
  refine ⟨not_isTree_hexRing, isConnected_hexRing_carrier, Prod.ext rfl ?_⟩
  show (((6 : ℕ) : ℚ) + ((6 : ℕ) : ℚ) - ((0 : ℕ) : ℚ)) / 2 = 6
  norm_num

/-- Value (every `A`-degree occurs). The caterpillar with `m` nodes has `m + 1` disk-leaves and
a root which is a leaf (`nl = 1`) or one more disk-leaf (`nr = 1`); it is connected, its
`A`-degree is `2m + 1 + nr` and its `S`-degree is `m + nr`. -/
theorem bidegree_caterpillar (m : ℕ) {nl nr : ℕ} (h : nl + nr = 1) :
    ∃ hc : IsConnected (caterpillar m h).carrier,
      (caterpillar m h).bidegree hc = (2 * m + 1 + nr, (m : ℚ) + (nr : ℚ)) := by
  have hq : ((nl + nr : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := congrArg _ h
  push_cast at hq
  refine ⟨isConnected_caterpillar_carrier m h, Prod.ext ?_ ?_⟩
  · show m + 1 + nr + m = 2 * m + 1 + nr
    omega
  · show (((m + 1 + nr : ℕ) : ℚ) + ((m : ℕ) : ℚ) - ((nl : ℕ) : ℚ)) / 2 =
      (m : ℚ) + (nr : ℚ)
    push_cast
    linarith

/-! ### The degree of a strict graph clasper -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- Property. The degree of a connected graph clasper is half the number of its disk-leaves and
nodes. -/
theorem strictDegree_of_isConnected (G : GraphClasper o γ) (hG : IsConnected G.carrier) :
    G.strictDegree = ((G.numDiskLeaves : ℚ) + (G.numNodes : ℚ)) / 2 := by
  unfold GraphClasper.strictDegree
  rw [G.aDegree_of_isConnected hG]
  push_cast
  rfl

/-- Property. The degree of a connected graph clasper without leaves, in particular of a
connected strict graph clasper, is its `S`-degree. -/
theorem strictDegree_eq_bidegree_snd (G : GraphClasper o γ) (hG : IsConnected G.carrier)
    (hl : G.numLeaves = 0) : G.strictDegree = (G.bidegree hG).2 := by
  rw [strictDegree_of_isConnected G hG]
  unfold GraphClasper.bidegree
  rw [hl]
  push_cast
  ring

/-- Property. The degree of a connected strict graph clasper is an integer, the number of its
edges minus the number of its nodes: the ends of the edges are one at each disk-leaf and three
at each node. -/
theorem strictDegree_eq_numEdges_sub_numNodes (G : GraphClasper o γ)
    (hG : IsConnected G.carrier) (hS : G.IsStrict) :
    G.strictDegree = (G.numEdges : ℚ) - (G.numNodes : ℚ) := by
  have hl : G.numLeaves = 0 := hS.2
  rw [strictDegree_eq_bidegree_snd G hG hl, bidegree_snd_eq_numEdges G hG, hl]
  push_cast
  ring

/-- Property. In a Hausdorff manifold the degree of a strict tree clasper as a graph clasper is
its degree as a tree clasper, the number of its nodes plus one. -/
theorem strictDegree_of_isTree [T2Space M] (T : GraphClasper o γ) (hT : T.IsTree)
    (hS : T.IsStrict) : T.strictDegree = (T.degree : ℚ) := by
  rw [strictDegree_eq_bidegree_snd T hT.1 hS.2, bidegree_of_isTree_of_isStrict T hT hS]

/-- Property. The degree is at most half the number of disk-leaves and nodes of each
component. -/
theorem strictDegree_le (G : GraphClasper o γ) {x : M} (hx : x ∈ G.carrier) :
    G.strictDegree ≤ (componentADegree G.carrier G.diskLeaf G.node x : ℚ) / 2 := by
  unfold GraphClasper.strictDegree
  have h : (G.aDegree : ℚ) ≤ (componentADegree G.carrier G.diskLeaf G.node x : ℚ) :=
    Nat.cast_le.2 (G.aDegree_le_componentADegree hx)
  linarith

/-- Property. The degree of a graph clasper with at least one constituent is half the combined count of
disk-leaves and nodes of one of its components: with the bound for every component, it is the
least of the degrees of the components. -/
theorem exists_strictDegree_eq (G : GraphClasper o γ) (h : G.carrier.Nonempty) :
    ∃ x ∈ G.carrier,
      G.strictDegree = (componentADegree G.carrier G.diskLeaf G.node x : ℚ) / 2 := by
  obtain ⟨x, hx, hx'⟩ := AEquivalenceSanity.exists_aDegree_eq G h
  exact ⟨x, hx, by unfold GraphClasper.strictDegree; rw [hx']⟩

/-- Property (several components). The union of a connected graph clasper with `d` disk-leaves
and `n` nodes and of a graph clasper each of whose components has at least `d + n` disk-leaves
and nodes has degree `(d + n) / 2`: the least degree of a component, not half the count of all
disk-leaves and nodes. -/
theorem strictDegree_sum {G₁ G₂ : GraphClasper o γ}
    (h : ∃ (N₁ : Set M) (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M) (N₂ : Set M)
      (κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M),
      G₁.IsSurgeryTube N₁ κ₁ ∧ G₂.IsSurgeryTube N₂ κ₂ ∧ Disjoint N₁ N₂)
    (hconn : IsConnected G₁.carrier) (hle : G₁.numDiskLeaves + G₁.numNodes ≤ G₂.aDegree) :
    (G₁.sum G₂ h).strictDegree = ((G₁.numDiskLeaves : ℚ) + (G₁.numNodes : ℚ)) / 2 := by
  unfold GraphClasper.strictDegree
  rw [GraphClasper.aDegree_sum_of_isConnected h hconn hle]
  push_cast
  rfl

/-- Property. A strict graph clasper with at least one constituent has positive degree: each of
its components contains a disk-leaf. -/
theorem strictDegree_pos (G : GraphClasper o γ) (hS : G.IsStrict) (h : G.carrier.Nonempty) :
    0 < G.strictDegree := by
  have h1 : ((1 : ℕ) : ℚ) ≤ (G.aDegree : ℚ) :=
    Nat.cast_le.2 (AEquivalenceSanity.one_le_aDegree G hS.1 h)
  unfold GraphClasper.strictDegree
  push_cast at h1
  linarith

/-- Value (degenerate). The graph clasper without constituents has degree `0`. -/
theorem strictDegree_empty (o : Manifold.Orientation I M) (γ : Set M) :
    (GraphClasper.empty o γ).strictDegree = 0 := by
  unfold GraphClasper.strictDegree
  rw [GraphClasper.aDegree_of_carrier_eq_empty _ (GraphClasper.carrier_empty o γ)]
  norm_num

end General

/-- Value. The standard edge, two disk-leaves joined by an edge, is a strict graph clasper of
degree `1`. -/
theorem strictDegree_stdTree : stdTree.IsStrict ∧ stdTree.strictDegree = 1 := by
  refine ⟨isStrict_stdTree, ?_⟩
  rw [strictDegree_of_isConnected stdTree isConnected_stdTree_carrier]
  show (((2 : ℕ) : ℚ) + ((0 : ℕ) : ℚ)) / 2 = 1
  norm_num

/-- Value, in the setting of the source. In the 3-sphere, the clasper with one edge for the link
of two loops is a strict graph clasper of degree `1`. -/
theorem strictDegree_sphereEdge : sphereEdge.IsStrict ∧ sphereEdge.strictDegree = 1 := by
  refine ⟨sphereEdge_spec.2.1, ?_⟩
  rw [strictDegree_of_isConnected sphereEdge sphereEdge_spec.1.1]
  show (((2 : ℕ) : ℚ) + ((0 : ℕ) : ℚ)) / 2 = 1
  norm_num

/-- Value. The Y-tree, for any set in standard position, is a connected graph clasper without
leaves, of degree `(3 + 1) / 2 = 2`. -/
theorem strictDegree_yTree (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) :
    (yTree γ hn hd).strictDegree = 2 := by
  rw [strictDegree_of_isConnected _ isConnected_yTree_carrier]
  show (((3 : ℕ) : ℚ) + ((1 : ℕ) : ℚ)) / 2 = 2
  norm_num

/-- Value (a graph clasper that is not a tree). The hexagonal ring, six nodes on a ring, each
joined to a disk-leaf, is a connected strict graph clasper and not a tree clasper; its degree is
`(6 + 6) / 2 = 6`, not the number of its nodes plus one. -/
theorem strictDegree_hexRing :
    hexRing.IsStrict ∧ ¬ hexRing.IsTree ∧ hexRing.strictDegree = 6 := by
  refine ⟨isStrict_hexRing, not_isTree_hexRing, ?_⟩
  rw [strictDegree_of_isConnected hexRing isConnected_hexRing_carrier]
  show (((6 : ℕ) : ℚ) + ((6 : ℕ) : ℚ)) / 2 = 6
  norm_num

/-- Value (every degree occurs). The caterpillar with `m` nodes and `m + 2` disk-leaves is a
connected graph clasper without leaves, of degree `m + 1`. -/
theorem strictDegree_caterpillar (m : ℕ) :
    (caterpillar m (nl := 0) (nr := 1) rfl).numLeaves = 0 ∧
      (caterpillar m (nl := 0) (nr := 1) rfl).strictDegree = (m : ℚ) + 1 := by
  refine ⟨rfl, ?_⟩
  rw [strictDegree_of_isConnected _ (isConnected_caterpillar_carrier m rfl)]
  show (((m + 1 + 1 : ℕ) : ℚ) + ((m : ℕ) : ℚ)) / 2 = (m : ℚ) + 1
  push_cast
  ring

/-- Value (the minimum over the components is taken). The split Y-clasper has two components, a
Y-clasper with one node and a basic clasper with neither node nor disk-leaf.  The least count
over its components is `0`, so the number attached to it is `0`, while half the count of all its
disk-leaves and nodes is `1 / 2`. -/
theorem strictDegree_splitY :
    splitY.strictDegree = 0 ∧
      ((splitY.numDiskLeaves : ℚ) + (splitY.numNodes : ℚ)) / 2 = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · unfold GraphClasper.strictDegree
    rw [AEquivalenceSanity.aDegree_splitY]
    norm_num
  · show (((0 : ℕ) : ℚ) + ((1 : ℕ) : ℚ)) / 2 = 1 / 2
    norm_num

end Clasper.GraphDegreeSanity
