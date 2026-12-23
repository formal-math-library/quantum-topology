/-
Tests for tree claspers and for the admissible, strict and simple ones among them.
-/
import Canon.Clasper.TreeClasper
import Canon.Lemmas.Clasper.TreeExamples
import Canon.Lemmas.Clasper.PatternEdge
import Canon.Lemmas.Clasper.DiskLeafRetract
import Canon.Lemmas.Clasper.CaterpillarTree
import Canon.Lemmas.Topology.Knot.Clasper.ConnectedSurface
import Canon.Clasper.CMove.Sanity
import Canon.Clasper.Graph.Sanity

/-!
# Tests for tree claspers

* The type `Clasper.TreeClasper`: its members are the graph claspers with the property
  `Clasper.GraphClasper.IsTree`; a tree clasper has an edge, lives in dimension three, and in a
  Hausdorff manifold has the counts of a tree.  Examples: the standard edge, the Y-tree, the edge
  from a leaf to a disk-leaf, the flat Y-clasper with three annular leaves, an edge in the
  3-sphere, the caterpillars with any number of nodes.  The empty clasper, the hexagonal ring and
  the folded clasper are not tree claspers.
* Admissible tree claspers: agreement with `Clasper.GraphClasper.IsAdmissible`; the edge from a
  leaf to a disk-leaf is admissible, and so are the caterpillars whose root is a leaf, with any
  number of nodes; the flat Y-clasper is not.
* Strict tree claspers: agreement with `Clasper.GraphClasper.IsStrict`; the counts `n + 2` and
  `2 n + 1` of disk-leaves and edges on `n` nodes; in a Hausdorff manifold having no leaves is
  enough; the standard edge and the Y-tree are strict, and so is the edge between two disk-leaves
  for any number of lines through them, and the caterpillars whose root is a disk-leaf, with
  any number of nodes; the surface of a strict tree clasper is simply connected, as a disc is;
  the edge from a leaf to a disk-leaf is not strict, and its surface is not simply connected.
* Simple tree claspers: a simple tree clasper with `n` nodes meets the link in `n + 2` points;
  the edge between two disk-leaves is simple exactly when one line crosses each of them; the
  Y-tree for three loops and the edge in the 3-sphere are simple, and so is the caterpillar with
  any number of nodes for the lines through the centres of its disk-leaves; the edge from a leaf
  to a disk-leaf is not.
* Agreement with the tree claspers among the claspers for links of link patterns
  (`Clasper.IsTree`, `Clasper.IsStrictTree`, `Clasper.IsSimpleTree`, and
  `Clasper.Component.IsAdmissible` for the admissible ones): such a clasper and a graph clasper for
  the image of the link with the same constituents are tree claspers together, and then
  admissible, strict and simple together.  The edge between two disk-leaves is such a pair for
  every link in standard position: strict and not simple in both families for the empty link,
  simple in both for a loop through the two disk-leaves.
* `C_k`-moves are surgeries on strict tree claspers with `k - 1` nodes, and simple `C_k`-moves
  on simple ones.
-/

namespace Clasper

open scoped Manifold ContDiff

namespace TreeClasper

/-! ### The type of tree claspers -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The graph claspers that underlie tree claspers are those with the property
`Clasper.GraphClasper.IsTree`. -/
theorem exists_toGraphClasper_eq_iff (G : GraphClasper o γ) :
    (∃ T : TreeClasper o γ, T.toGraphClasper = G) ↔ G.IsTree :=
  ⟨fun ⟨T, h⟩ => h ▸ T.isTree, fun h => ⟨⟨G, h⟩, rfl⟩⟩

/-- A tree clasper is determined by its graph clasper. -/
theorem toGraphClasper_injective :
    Function.Injective (toGraphClasper : TreeClasper o γ → GraphClasper o γ) := by
  rintro ⟨G, hG⟩ ⟨G', hG'⟩ h
  cases h
  rfl

/-- The surface of a tree clasper is connected; in particular it is not empty. -/
theorem isConnected_carrier (T : TreeClasper o γ) : IsConnected T.carrier :=
  T.isTree.1

/-- A tree clasper has an edge. -/
theorem numEdges_pos (T : TreeClasper o γ) : 0 < T.numEdges := by
  by_contra h
  have h2 := T.toGraphClasper.two_mul_numEdges
  obtain ⟨x, hx⟩ := T.isTree.1.nonempty
  simp only [GraphClasper.carrier, Set.mem_union, Set.mem_iUnion] at hx
  rcases hx with ((⟨l, -⟩ | ⟨d, -⟩) | ⟨v, -⟩) | ⟨e, -⟩
  · have := l.pos
    omega
  · have := d.pos
    omega
  · have := v.pos
    omega
  · exact h e.pos

/-- Tree claspers exist only in manifolds of dimension three. -/
theorem finrank_eq_three (T : TreeClasper o γ) : Module.finrank ℝ E = 3 :=
  T.toGraphClasper.finrank_eq_three T.numEdges_pos

/-- The shape of a tree: in a Hausdorff manifold a tree clasper has one edge less than it has
leaves, disk-leaves and nodes, and its leaves and disk-leaves together are two more than its
nodes. -/
theorem counts [T2Space M] (T : TreeClasper o γ) :
    T.numEdges + 1 = T.numLeaves + T.numDiskLeaves + T.numNodes ∧
      T.numLeaves + T.numDiskLeaves = T.numNodes + 2 :=
  T.isTree.counts

/-- The empty graph clasper underlies no tree clasper. -/
theorem not_exists_emptyClasper :
    ¬ ∃ T : TreeClasper o γ, T.toGraphClasper = GraphClasper.emptyClasper o γ :=
  fun ⟨T, h⟩ => GraphClasper.not_isTree_emptyClasper (h ▸ T.isTree)

end General

/-- The standard edge, two disk-leaves joined by a band, is a tree clasper for the two lines. -/
theorem exists_stdTree : ∃ T : TreeClasper stdOr stdLines, T.toGraphClasper = stdTree :=
  ⟨⟨stdTree, isTree_stdTree⟩, rfl⟩

/-- The edge from a leaf to a disk-leaf is a tree clasper, though its surface contains an
annulus: only the nodes and the edges have to form a simply connected set. -/
theorem exists_stdLeafEdge : ∃ T : TreeClasper stdOr stdLines, T.toGraphClasper = stdLeafEdge :=
  ⟨⟨stdLeafEdge, isTree_stdLeafEdge⟩, rfl⟩

/-- The surface of the hexagonal ring is connected, but its six nodes are joined in a ring: it
underlies no tree clasper. -/
theorem not_exists_hexRing :
    ¬ ∃ T : TreeClasper stdOr (∅ : Set (ℝ × ℂ)), T.toGraphClasper = hexRing :=
  fun ⟨T, h⟩ => not_simplyConnectedSpace_hexRing (h ▸ T.isTree.2)

/-- The folded clasper, a node joined with itself and with a disk-leaf, underlies no tree
clasper. -/
theorem not_exists_moebiusLoop :
    ¬ ∃ T : TreeClasper stdOr (∅ : Set (ℝ × ℂ)), T.toGraphClasper = moebiusLoop :=
  fun ⟨T, h⟩ => not_isTree_moebiusLoop (h ▸ T.isTree)

/-- The edge in the 3-sphere, for the link of two loops, is a tree clasper. -/
theorem exists_sphereEdge :
    ∃ T : TreeClasper (Manifold.sphereOrientation 3) sphereLoops.carrier,
      T.toGraphClasper = sphereEdge :=
  ⟨⟨sphereEdge, sphereEdge_spec.1⟩, rfl⟩

section Flat

variable {γ : Set (ℝ × ℂ)} {hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, slotRot k (stdFlip false p) ∉ γ}
  {hn : ∀ p ∈ nodeDomain, p ∉ γ}
  {hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F}

/-- The flat Y-clasper, a node joined to three annular leaves, is a tree clasper. -/
theorem exists_flatY : ∃ T : TreeClasper stdOr γ, T.toGraphClasper = flatY γ hl hn :=
  ⟨⟨flatY γ hl hn, isTree_flatY⟩, rfl⟩

/-- The Y-tree, a node joined to three disk-leaves, is a tree clasper. -/
theorem exists_yTree : ∃ T : TreeClasper stdOr γ, T.toGraphClasper = yTree γ hn hd :=
  ⟨⟨yTree γ hn hd, isTree_yTree.1⟩, rfl⟩

end Flat

/-- The caterpillars are tree claspers for the empty link with any number `m` of nodes: the
nodes lie along a zigzag line, each carries a disk-leaf, the first is joined to a root, which is
a leaf or a disk-leaf, and the last to one more disk-leaf. -/
theorem exists_caterpillar (m : ℕ) {nl nr : ℕ} (h : nl + nr = 1) :
    ∃ T : TreeClasper stdOr (∅ : Set (ℝ × ℂ)),
      T.toGraphClasper = caterpillar m h ∧ T.numNodes = m :=
  ⟨⟨caterpillar m h, isTree_caterpillar m h⟩, rfl, rfl⟩

/-! ### Admissible tree claspers -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- On a tree clasper, admissibility is the property `Clasper.GraphClasper.IsAdmissible` of its
graph clasper: the one component of its surface contains a disk-leaf. -/
theorem isAdmissible_iff (T : TreeClasper o γ) :
    T.IsAdmissible ↔ T.toGraphClasper.IsAdmissible :=
  T.isTree.isAdmissible_iff.symm

/-- A tree clasper which is not admissible has at least two leaves, in a Hausdorff manifold: all
ends of its branches are leaves. -/
theorem two_le_numLeaves_of_not_isAdmissible [T2Space M] (T : TreeClasper o γ)
    (h : ¬ T.IsAdmissible) : 2 ≤ T.numLeaves := by
  have h1 := T.counts.2
  have h2 : T.numDiskLeaves = 0 := Nat.eq_zero_of_not_pos h
  omega

end General

/-- The edge from a leaf to a disk-leaf, a tree clasper without nodes, is admissible. -/
theorem isAdmissible_stdLeafEdge :
    (⟨stdLeafEdge, isTree_stdLeafEdge⟩ : TreeClasper stdOr stdLines).IsAdmissible :=
  Nat.one_pos

/-- The standard edge, with its two disk-leaves, is an admissible tree clasper. -/
theorem isAdmissible_stdTree :
    (⟨stdTree, isTree_stdTree⟩ : TreeClasper stdOr stdLines).IsAdmissible :=
  Nat.two_pos

/-- The caterpillar whose root is a leaf is an admissible tree clasper with `m` nodes, `m + 1`
disk-leaves and one leaf, for every `m`, and it is not strict: a tree clasper with nodes,
disk-leaves and a leaf, as are the tree claspers obtained by cutting an edge of a strict tree
clasper in the proof of Proposition 3.7 of the source. -/
theorem isAdmissible_caterpillar_leaf (m : ℕ) :
    (⟨caterpillar m (nl := 1) (nr := 0) rfl, isTree_caterpillar m rfl⟩ :
        TreeClasper stdOr (∅ : Set (ℝ × ℂ))).IsAdmissible ∧
      ¬ (⟨caterpillar m (nl := 1) (nr := 0) rfl, isTree_caterpillar m rfl⟩ :
        TreeClasper stdOr (∅ : Set (ℝ × ℂ))).IsStrict ∧
      (caterpillar m (nl := 1) (nr := 0) rfl).numNodes = m ∧
      (caterpillar m (nl := 1) (nr := 0) rfl).numDiskLeaves = m + 1 ∧
      (caterpillar m (nl := 1) (nr := 0) rfl).numLeaves = 1 :=
  ⟨Nat.succ_pos m, fun h => absurd h.2 Nat.one_ne_zero, rfl, rfl, rfl⟩

/-- The flat Y-clasper is a tree clasper which is not admissible: it has three leaves, which are
annuli, and no disk-leaf. -/
theorem not_isAdmissible_flatY {γ : Set (ℝ × ℂ)}
    {hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, slotRot k (stdFlip false p) ∉ γ}
    {hn : ∀ p ∈ nodeDomain, p ∉ γ} :
    ¬ (⟨flatY γ hl hn, isTree_flatY⟩ : TreeClasper stdOr γ).IsAdmissible :=
  Nat.lt_irrefl 0

/-! ### Strict tree claspers -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- On a tree clasper, strictness is the property `Clasper.GraphClasper.IsStrict` of its graph
clasper. -/
theorem isStrict_iff (T : TreeClasper o γ) : T.IsStrict ↔ T.toGraphClasper.IsStrict :=
  and_congr T.isAdmissible_iff Iff.rfl

/-- A strict tree clasper is admissible. -/
theorem IsStrict.isAdmissible {T : TreeClasper o γ} (h : T.IsStrict) : T.IsAdmissible :=
  h.1

/-- A strict tree clasper with `n` nodes, in a Hausdorff manifold, has `n + 2` disk-leaves and
`2 n + 1` edges. -/
theorem IsStrict.counts [T2Space M] {T : TreeClasper o γ} (h : T.IsStrict) :
    T.numDiskLeaves = T.numNodes + 2 ∧ T.numEdges = 2 * T.numNodes + 1 := by
  have h1 := T.counts
  have h2 := h.2
  omega

/-- In a Hausdorff manifold a tree clasper without leaves is strict: the ends of its branches,
of which there are at least two, are then disk-leaves. -/
theorem isStrict_iff_numLeaves [T2Space M] (T : TreeClasper o γ) :
    T.IsStrict ↔ T.numLeaves = 0 := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 := T.counts.2
  show 0 < T.numDiskLeaves
  omega

/-- The surface of a strict tree clasper, in a Hausdorff manifold, is simply connected, as a disc
is: the nodes and the edges form a simply connected set, and the disk-leaves, which make up the
rest of the surface, can be pushed into the edges. -/
theorem IsStrict.simplyConnectedSpace_carrier [T2Space M] {T : TreeClasper o γ}
    (h : T.IsStrict) : SimplyConnectedSpace T.carrier :=
  T.toGraphClasper.simplyConnectedSpace_carrier h.2 T.isTree.2

end General

/-- The standard edge is a strict tree clasper. -/
theorem isStrict_stdTree : (⟨stdTree, isTree_stdTree⟩ : TreeClasper stdOr stdLines).IsStrict :=
  ⟨Nat.two_pos, rfl⟩

/-- The edge between two disk-leaves is a strict tree clasper for the vertical lines through any
finite sets of points of the two disk-leaves near their centres: a disk-leaf of a strict tree
clasper may meet the link in several points, or in none. -/
theorem isStrict_edgeLines {F₀ F₁ : Finset ℂ} (h₀ : ∀ ζ ∈ F₀, ‖ζ‖ < 1 / 2)
    (h₁ : ∀ ζ ∈ F₁, ‖ζ‖ < 1 / 2) :
    (⟨edgeTree (edgeLines F₀ F₁) (exChart_mem_edgeLines h₀ h₁), isTree_edgeTree _ _⟩ :
      TreeClasper stdOr (edgeLines F₀ F₁)).IsStrict :=
  ⟨Nat.two_pos, rfl⟩

/-- The Y-tree, a node joined to three disk-leaves, is a strict tree clasper. -/
theorem isStrict_yTree {γ : Set (ℝ × ℂ)} {hn : ∀ p ∈ nodeDomain, p ∉ γ}
    {hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F} :
    (⟨yTree γ hn hd, isTree_yTree.1⟩ : TreeClasper stdOr γ).IsStrict :=
  ⟨Nat.succ_pos 2, rfl⟩

/-- **Strict tree claspers with any number of nodes.**  The caterpillar with `m` nodes whose
root is a disk-leaf is a strict tree clasper with `m + 2` disk-leaves, for the empty link and
for the `m + 2` vertical lines through the centres of its disk-leaves. -/
theorem isStrict_caterpillar (m : ℕ) :
    (⟨caterpillar m (nl := 0) (nr := 1) rfl, isTree_caterpillar m rfl⟩ :
        TreeClasper stdOr (∅ : Set (ℝ × ℂ))).IsStrict ∧
      (⟨lineCaterpillar m, isTree_lineCaterpillar m⟩ : TreeClasper stdOr (catLines m)).IsStrict ∧
      (lineCaterpillar m).numNodes = m ∧ (lineCaterpillar m).numDiskLeaves = m + 2 :=
  ⟨⟨Nat.succ_pos (m + 1), rfl⟩, ⟨Nat.succ_pos (m + 1), rfl⟩, rfl, rfl⟩

/-- The tree clasper `T₇` of Figure 35b of the source, of degree `6`: the caterpillar with five
nodes is a strict tree clasper with seven disk-leaves, for the seven vertical lines through the
centres of its disk-leaves, which stand for the components of the unlink `U₇`; each of the
lines crosses one disk-leaf, once. -/
theorem isStrict_lineCaterpillar_five :
    (⟨lineCaterpillar 5, isTree_lineCaterpillar 5⟩ : TreeClasper stdOr (catLines 5)).IsStrict ∧
      (lineCaterpillar 5).numNodes = 5 ∧ (lineCaterpillar 5).numDiskLeaves = 7 ∧
      ∀ d, ∃ x, (lineCaterpillar 5).diskLeaf d ∩ catLines 5 = {x} :=
  ⟨⟨Nat.succ_pos 6, rfl⟩, rfl, rfl, Clasper.isSimple_lineCaterpillar 5⟩

/-- The edge from a leaf to a disk-leaf is admissible but not strict: it has a leaf. -/
theorem not_isStrict_stdLeafEdge :
    ¬ (⟨stdLeafEdge, isTree_stdLeafEdge⟩ : TreeClasper stdOr stdLines).IsStrict :=
  fun h => absurd h.2 Nat.one_ne_zero

/-- The surface of the edge from a leaf to a disk-leaf, an admissible tree clasper which is not
strict, is not simply connected, so it is not a disc. -/
theorem not_simplyConnectedSpace_carrier_stdLeafEdge :
    ¬ SimplyConnectedSpace
      ↥(⟨stdLeafEdge, isTree_stdLeafEdge⟩ : TreeClasper stdOr stdLines).carrier :=
  not_simplyConnectedSpace_stdLeafEdge_carrier

/-! ### Simple tree claspers -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A tree clasper is simple exactly when its graph clasper is strict and simple. -/
theorem isSimple_iff (T : TreeClasper o γ) :
    T.IsSimple ↔ T.toGraphClasper.IsStrict ∧ T.toGraphClasper.IsSimple :=
  and_congr T.isStrict_iff Iff.rfl

/-- A simple tree clasper is strict. -/
theorem IsSimple.isStrict {T : TreeClasper o γ} (h : T.IsSimple) : T.IsStrict :=
  h.1

/-- The points in which a simple tree clasper meets `γ` correspond to its disk-leaves: no other
piece of the surface meets `γ`, and each disk-leaf does so once. -/
theorem IsSimple.ncard_carrier_inter {T : TreeClasper o γ} (h : T.IsSimple) :
    (T.carrier ∩ γ).ncard = T.numDiskLeaves := by
  choose x hx using h.2
  have hmem : ∀ d, x d ∈ T.diskLeaf d ∩ γ := fun d => by rw [hx d]; rfl
  have hinj : Function.Injective x := by
    intro d d' hdd
    by_contra hne
    exact Set.disjoint_left.1 (T.toGraphClasper.disjoint_constituents.2.1 d d' hne) (hmem d).1
      (hdd ▸ (hmem d').1)
  have hrange : T.carrier ∩ γ = Set.range x := by
    ext p
    constructor
    · rintro ⟨hp, hpγ⟩
      simp only [GraphClasper.carrier, Set.mem_union, Set.mem_iUnion] at hp
      rcases hp with ((⟨l, hl⟩ | ⟨d, hd⟩) | ⟨v, hv⟩) | ⟨e, he⟩
      · exact absurd hpγ (Set.disjoint_left.1 (T.toGraphClasper.leaf_disjoint l) hl)
      · have : p ∈ T.diskLeaf d ∩ γ := ⟨hd, hpγ⟩
        rw [hx d] at this
        exact ⟨d, this.symm⟩
      · exact absurd hpγ (Set.disjoint_left.1 (T.toGraphClasper.node_disjoint v) hv)
      · exact absurd hpγ (Set.disjoint_left.1 (T.toGraphClasper.edge_disjoint e) he)
    · rintro ⟨d, rfl⟩
      exact ⟨Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨d, (hmem d).1⟩))), (hmem d).2⟩
  rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_fin]

/-- A simple tree clasper with `n` nodes, in a Hausdorff manifold, meets `γ` in exactly `n + 2`
points. -/
theorem IsSimple.ncard_carrier_inter_eq [T2Space M] {T : TreeClasper o γ} (h : T.IsSimple) :
    (T.carrier ∩ γ).ncard = T.numNodes + 2 :=
  h.ncard_carrier_inter.trans h.1.counts.1

/-- There is no simple tree clasper for the empty set. -/
theorem not_isSimple_of_link_empty (T : TreeClasper o (∅ : Set M)) : ¬ T.IsSimple :=
  fun h => T.toGraphClasper.not_isSimple_of_link_empty h.1.1 h.2

end General

/-- The standard edge is a simple tree clasper for the two lines: one line crosses each of its
two disk-leaves. -/
theorem isSimple_stdTree : (⟨stdTree, isTree_stdTree⟩ : TreeClasper stdOr stdLines).IsSimple :=
  ⟨isStrict_stdTree, Clasper.isSimple_stdTree⟩

/-- The edge between two disk-leaves is a simple tree clasper for the vertical lines through the
points of `F₀` in the first disk-leaf and of `F₁` in the second exactly when each of the two
sets has one point: every disk-leaf has to be crossed, and crossed once only. -/
theorem isSimple_edgeLines_iff {F₀ F₁ : Finset ℂ} (h₀ : ∀ ζ ∈ F₀, ‖ζ‖ < 1 / 2)
    (h₁ : ∀ ζ ∈ F₁, ‖ζ‖ < 1 / 2) :
    (⟨edgeTree (edgeLines F₀ F₁) (exChart_mem_edgeLines h₀ h₁), isTree_edgeTree _ _⟩ :
      TreeClasper stdOr (edgeLines F₀ F₁)).IsSimple ↔ F₀.card = 1 ∧ F₁.card = 1 :=
  ⟨fun h => (isSimple_edgeTree_edgeLines_iff h₀ h₁).1 h.2,
    fun h => ⟨isStrict_edgeLines h₀ h₁, (isSimple_edgeTree_edgeLines_iff h₀ h₁).2 h⟩⟩

/-- The Y-tree for the link of three loops is a simple tree clasper with one node: each of its
three disk-leaves is crossed once by one of the loops. -/
theorem isSimple_yLinkTree :
    (⟨Link.yLinkTree, Link.yLinkTree_spec.1⟩ : TreeClasper stdOr Link.yLink.carrier).IsSimple ∧
      Link.yLinkTree.numNodes = 1 :=
  ⟨⟨⟨Nat.succ_pos 2, rfl⟩, Link.yLinkTree_spec.2.2.1⟩, rfl⟩

/-- **Simple tree claspers of every degree.**  The caterpillar with `m` nodes and `m + 2`
disk-leaves is a simple tree clasper for the `m + 2` vertical lines through the centres of its
disk-leaves: the tree clasper `T_k` of Figure 35b of the source for `k = m + 1`, with a line
through each disk-leaf in place of a component of the unlink.  The lines meet its surface in
`m + 2` points, one in each disk-leaf. -/
theorem isSimple_lineCaterpillar (m : ℕ) :
    (⟨lineCaterpillar m, isTree_lineCaterpillar m⟩ : TreeClasper stdOr (catLines m)).IsSimple ∧
      (lineCaterpillar m).numNodes = m ∧
      ((lineCaterpillar m).carrier ∩ catLines m).ncard = m + 2 := by
  have hs : (⟨lineCaterpillar m, isTree_lineCaterpillar m⟩ :
      TreeClasper stdOr (catLines m)).IsSimple :=
    ⟨⟨Nat.succ_pos (m + 1), rfl⟩, Clasper.isSimple_lineCaterpillar m⟩
  exact ⟨hs, rfl, hs.ncard_carrier_inter_eq⟩

/-- The edge in the 3-sphere is a simple tree clasper for the link of two loops. -/
theorem isSimple_sphereEdge :
    (⟨sphereEdge, sphereEdge_spec.1⟩ :
      TreeClasper (Manifold.sphereOrientation 3) sphereLoops.carrier).IsSimple :=
  ⟨⟨Nat.two_pos, rfl⟩, sphereEdge_spec.2.2.1⟩

/-- The standard edge is a strict tree clasper for the knot through its first disk-leaf which
is not simple: the knot does not meet the second disk-leaf. -/
theorem not_isSimple_oneLoopTree :
    ¬ (⟨Link.oneLoopTree, Link.oneLoopTree_spec.1⟩ :
      TreeClasper stdOr Link.oneLoopLink.carrier).IsSimple :=
  fun h => Link.oneLoopTree_spec.2.2.2.2 h.2

/-- The edge from a leaf to a disk-leaf is not a simple tree clasper for the two lines, although
a line crosses its disk-leaf once: it is not strict. -/
theorem not_isSimple_stdLeafEdge :
    ¬ (⟨stdLeafEdge, isTree_stdLeafEdge⟩ : TreeClasper stdOr stdLines).IsSimple :=
  fun h => not_isStrict_stdLeafEdge h.1

end TreeClasper

/-! ### Tree claspers over link patterns

The library has a second family of claspers, the claspers `Clasper γ` for a link `γ` of a link
pattern, with tree claspers of its own: `Clasper.IsTree`, `Clasper.IsStrictTree` and
`Clasper.IsSimpleTree`; a tree clasper of that family is admissible when its components are
(`Clasper.Component.IsAdmissible`).  A clasper of that family and a graph clasper for the image of
the link which have the same constituents are tree claspers together, and then they are
admissible, strict and simple together. -/

section LinkPattern

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P : LinkPattern I M} {γ : P.Link} {o : Manifold.Orientation I M}

/-- The graph clasper `G'` for the image of the link `γ` of a link pattern has the constituents
of the clasper `G` for `γ`: `G` has no box, and the leaves, the disk-leaves, the nodes and the
edges of `G`, as subsets of the manifold, are those of `G'`. -/
def GraphClasper.HasConstituentsOf (G' : GraphClasper o (range γ.toFun)) (G : Clasper γ) :
    Prop :=
  (∀ c, G.kind c ≠ .box) ∧
    (range fun c : {c // G.kind c = .leaf} => range (G.piece c)) = range G'.leaf ∧
    (range fun c : {c // G.kind c = .diskLeaf} => range (G.piece c)) = range G'.diskLeaf ∧
    (range fun c : {c // G.kind c = .node} => range (G.piece c)) = range G'.node ∧
    (range fun e => range (G.band e).toFun) = range G'.edge

namespace GraphClasper.HasConstituentsOf

variable {G' : GraphClasper o (range γ.toFun)} {G : Clasper γ}

/-- Each leaf of the clasper is a leaf of the graph clasper. -/
theorem exists_leaf_eq (h : G'.HasConstituentsOf G) {c : G.Constituent}
    (hk : G.kind c = .leaf) : ∃ l, G'.leaf l = range (G.piece c) :=
  (Set.ext_iff.1 h.2.1 _).1 (mem_range_self (⟨c, hk⟩ : {c // G.kind c = .leaf}))

/-- Each leaf of the graph clasper is a leaf of the clasper. -/
theorem exists_kind_eq_leaf (h : G'.HasConstituentsOf G) (l : Fin G'.numLeaves) :
    ∃ c, G.kind c = .leaf ∧ range (G.piece c) = G'.leaf l :=
  let ⟨c, hc⟩ := (Set.ext_iff.1 h.2.1 _).2 (mem_range_self l)
  ⟨c.1, c.2, hc⟩

/-- Each disk-leaf of the clasper is a disk-leaf of the graph clasper. -/
theorem exists_diskLeaf_eq (h : G'.HasConstituentsOf G) {c : G.Constituent}
    (hk : G.kind c = .diskLeaf) : ∃ d, G'.diskLeaf d = range (G.piece c) :=
  (Set.ext_iff.1 h.2.2.1 _).1 (mem_range_self (⟨c, hk⟩ : {c // G.kind c = .diskLeaf}))

/-- Each disk-leaf of the graph clasper is a disk-leaf of the clasper. -/
theorem exists_kind_eq_diskLeaf (h : G'.HasConstituentsOf G) (d : Fin G'.numDiskLeaves) :
    ∃ c, G.kind c = .diskLeaf ∧ range (G.piece c) = G'.diskLeaf d :=
  let ⟨c, hc⟩ := (Set.ext_iff.1 h.2.2.1 _).2 (mem_range_self d)
  ⟨c.1, c.2, hc⟩

/-- Each node of the clasper is a node of the graph clasper. -/
theorem exists_node_eq (h : G'.HasConstituentsOf G) {c : G.Constituent}
    (hk : G.kind c = .node) : ∃ v, G'.node v = range (G.piece c) :=
  (Set.ext_iff.1 h.2.2.2.1 _).1 (mem_range_self (⟨c, hk⟩ : {c // G.kind c = .node}))

/-- Each node of the graph clasper is a node of the clasper. -/
theorem exists_kind_eq_node (h : G'.HasConstituentsOf G) (v : Fin G'.numNodes) :
    ∃ c, G.kind c = .node ∧ range (G.piece c) = G'.node v :=
  let ⟨c, hc⟩ := (Set.ext_iff.1 h.2.2.2.1 _).2 (mem_range_self v)
  ⟨c.1, c.2, hc⟩

/-- Each edge of the clasper is an edge of the graph clasper. -/
theorem exists_edge_eq (h : G'.HasConstituentsOf G) (e : G.Edge) :
    ∃ e', G'.edge e' = range (G.band e).toFun :=
  (Set.ext_iff.1 h.2.2.2.2 _).1 (mem_range_self e)

/-- Each edge of the graph clasper is an edge of the clasper. -/
theorem exists_band_eq (h : G'.HasConstituentsOf G) (e' : Fin G'.numEdges) :
    ∃ e, range (G.band e).toFun = G'.edge e' :=
  (Set.ext_iff.1 h.2.2.2.2 _).2 (mem_range_self e')

/-- A clasper and a graph clasper with the same constituents have the same surface. -/
theorem surface_eq (h : G'.HasConstituentsOf G) : G.surface = G'.carrier := by
  ext x
  simp only [Clasper.surface, GraphClasper.carrier, mem_union, mem_iUnion]
  constructor
  · rintro (⟨c, hx⟩ | ⟨e, hx⟩)
    · cases hk : G.kind c with
      | leaf =>
        obtain ⟨l, hl⟩ := h.exists_leaf_eq hk
        exact Or.inl (Or.inl (Or.inl ⟨l, hl ▸ hx⟩))
      | diskLeaf =>
        obtain ⟨d, hd⟩ := h.exists_diskLeaf_eq hk
        exact Or.inl (Or.inl (Or.inr ⟨d, hd ▸ hx⟩))
      | node =>
        obtain ⟨v, hv⟩ := h.exists_node_eq hk
        exact Or.inl (Or.inr ⟨v, hv ▸ hx⟩)
      | box => exact (h.1 c hk).elim
    · obtain ⟨e', he⟩ := h.exists_edge_eq e
      exact Or.inr ⟨e', he ▸ hx⟩
  · rintro (((⟨l, hx⟩ | ⟨d, hx⟩) | ⟨v, hx⟩) | ⟨e, hx⟩)
    · obtain ⟨c, -, hc⟩ := h.exists_kind_eq_leaf l
      exact Or.inl ⟨c, hc ▸ hx⟩
    · obtain ⟨c, -, hc⟩ := h.exists_kind_eq_diskLeaf d
      exact Or.inl ⟨c, hc ▸ hx⟩
    · obtain ⟨c, -, hc⟩ := h.exists_kind_eq_node v
      exact Or.inl ⟨c, hc ▸ hx⟩
    · obtain ⟨e', he⟩ := h.exists_band_eq e
      exact Or.inr ⟨e', he ▸ hx⟩

/-- A clasper and a graph clasper with the same constituents have the same union of the nodes
and the edges. -/
theorem kindSet_node_union_edgeSet (h : G'.HasConstituentsOf G) :
    G.kindSet .node ∪ G.edgeSet = (⋃ v, G'.node v) ∪ ⋃ e, G'.edge e := by
  ext x
  simp only [Clasper.kindSet, Clasper.edgeSet, mem_union, mem_iUnion]
  constructor
  · rintro (⟨c, hk, hx⟩ | ⟨e, hx⟩)
    · obtain ⟨v, hv⟩ := h.exists_node_eq hk
      exact Or.inl ⟨v, hv ▸ hx⟩
    · obtain ⟨e', he⟩ := h.exists_edge_eq e
      exact Or.inr ⟨e', he ▸ hx⟩
  · rintro (⟨v, hx⟩ | ⟨e, hx⟩)
    · obtain ⟨c, hk, hc⟩ := h.exists_kind_eq_node v
      exact Or.inl ⟨c, hk, hc ▸ hx⟩
    · obtain ⟨e', he⟩ := h.exists_band_eq e
      exact Or.inr ⟨e', he ▸ hx⟩

/-- A clasper for a link of a link pattern and a graph clasper for the image of the link with
the same constituents are tree claspers together: the first is a tree clasper in the sense of
`Clasper.IsTree` exactly when the second underlies a tree clasper. -/
theorem isTree_iff (h : G'.HasConstituentsOf G) :
    G.IsTree ↔ ∃ T : TreeClasper o (range γ.toFun), T.toGraphClasper = G' := by
  rw [TreeClasper.exists_toGraphClasper_eq_iff]
  constructor
  · rintro ⟨hc, hK⟩
    obtain ⟨K⟩ := Component.nonempty_of_isConnected hc
    refine ⟨h.surface_eq ▸ hc, ?_⟩
    have h2 := (hK K).2
    rw [Component.carrier_inter_kindSet_node_union_edgeSet hc K,
      h.kindSet_node_union_edgeSet] at h2
    exact h2
  · rintro ⟨hc, hs⟩
    have hc' : IsConnected G.surface := h.surface_eq ▸ hc
    refine ⟨hc', fun K => ⟨fun c _ => h.1 c, ?_⟩⟩
    rw [Component.carrier_inter_kindSet_node_union_edgeSet hc' K,
      h.kindSet_node_union_edgeSet]
    exact hs

end GraphClasper.HasConstituentsOf

variable {T : TreeClasper o (range γ.toFun)} {G : Clasper γ}

/-- A clasper for a link of a link pattern with the constituents of a tree clasper `T`, which
is then a tree clasper in the sense of `Clasper.IsTree`, has admissible components
exactly when `T` is admissible. -/
theorem TreeClasper.isAdmissibleForest_iff_of_hasConstituentsOf
    (h : T.toGraphClasper.HasConstituentsOf G) : (∀ K : G.Component, K.IsAdmissible) ↔ T.IsAdmissible := by
  have hT : G.IsTree := h.isTree_iff.2 ⟨T, rfl⟩
  constructor
  · intro hK
    obtain ⟨K⟩ := Component.nonempty_of_isConnected hT.1
    obtain ⟨c, -, hk⟩ := (hK K).2
    obtain ⟨d, -⟩ := h.exists_diskLeaf_eq hk
    exact d.pos
  · intro hd K
    refine ⟨hT.2 K, ?_⟩
    obtain ⟨c, hk, -⟩ := h.exists_kind_eq_diskLeaf ⟨0, hd⟩
    exact ⟨c, Component.mem_constituents hT.1 K c, hk⟩

/-- A clasper for a link of a link pattern with the constituents of a tree clasper `T` is a
strict tree clasper in the sense of `Clasper.IsStrictTree` exactly when `T` is strict. -/
theorem TreeClasper.isStrictTree_iff_of_hasConstituentsOf
    (h : T.toGraphClasper.HasConstituentsOf G) : G.IsStrictTree ↔ T.IsStrict := by
  constructor
  · rintro ⟨hc, hK⟩
    obtain ⟨K⟩ := Component.nonempty_of_isConnected hc
    refine ⟨(isAdmissibleForest_iff_of_hasConstituentsOf h).1 fun K => (hK K).1, ?_⟩
    by_contra hl
    obtain ⟨c, hk, -⟩ := h.exists_kind_eq_leaf ⟨0, Nat.pos_of_ne_zero hl⟩
    exact (hK K).2 c (Component.mem_constituents hc K c) hk
  · rintro ⟨hadm, hl⟩
    have hc : IsConnected G.surface := (h.isTree_iff.2 ⟨T, rfl⟩).1
    have hK := (isAdmissibleForest_iff_of_hasConstituentsOf h).2 hadm
    refine ⟨hc, fun K => ⟨hK K, fun c _ hk => ?_⟩⟩
    obtain ⟨l, -⟩ := h.exists_leaf_eq hk
    exact absurd l.pos (by rw [hl]; exact lt_irrefl 0)

/-- A clasper for a link of a link pattern with the constituents of a tree clasper `T` is a
simple tree clasper in the sense of `Clasper.IsSimpleTree` exactly when `T` is simple. -/
theorem TreeClasper.isSimpleTree_iff_of_hasConstituentsOf
    (h : T.toGraphClasper.HasConstituentsOf G) : G.IsSimpleTree ↔ T.IsSimple := by
  constructor
  · rintro ⟨hc, hK⟩
    obtain ⟨K⟩ := Component.nonempty_of_isConnected hc
    refine ⟨(isStrictTree_iff_of_hasConstituentsOf h).1 ⟨hc, fun K => (hK K).1⟩, fun d => ?_⟩
    obtain ⟨c, hk, hcd⟩ := h.exists_kind_eq_diskLeaf d
    obtain ⟨-, p, hp⟩ := (hK K).2 c (Component.mem_constituents hc K c) hk
    exact ⟨p, hcd ▸ hp⟩
  · rintro ⟨hs, hsim⟩
    obtain ⟨hc, hK⟩ := (isStrictTree_iff_of_hasConstituentsOf h).2 hs
    refine ⟨hc, fun K => ⟨hK K, fun c _ hk => ⟨hk, ?_⟩⟩⟩
    obtain ⟨d, hd⟩ := h.exists_diskLeaf_eq hk
    obtain ⟨x, hx⟩ := hsim d
    exact ⟨x, hd ▸ hx⟩

/-! The edge between two disk-leaves is a clasper of both families, with the same disk-leaves
and the same edge (`Clasper.patternEdge`), for every link of a link pattern on `ℝ × ℂ` that is
in standard position: so the agreement above is about a real pair, for the empty link, where
the edge is strict and not simple, and for a rectangular loop through the two disk-leaves,
where it is simple. -/

/-- For a link `γ` of a link pattern on `ℝ × ℂ` in standard position, the clasper
`Clasper.patternEdge` for `γ` has the constituents of the graph clasper `Clasper.edgeTree` for
the image of `γ`. -/
theorem GraphClasper.hasConstituentsOf_edgeTree_patternEdge
    {P : LinkPattern 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} (γ : P.Link)
    (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ range γ.toFun ↔ p.2 ∈ F) :
    (edgeTree (range γ.toFun) hγ).HasConstituentsOf (patternEdge γ hγ) := by
  refine ⟨fun c => by rw [patternEdge_kind]; simp, ?_, ?_, ?_, ?_⟩
  · ext S
    constructor
    · rintro ⟨c, -⟩
      exact absurd c.2 (by rw [patternEdge_kind]; simp)
    · rintro ⟨l, -⟩
      exact l.elim0
  · ext S
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c.1, (range_patternEdge_piece γ hγ c.1).symm⟩
    · rintro ⟨d, rfl⟩
      exact ⟨⟨d, rfl⟩, range_patternEdge_piece γ hγ d⟩
  · ext S
    constructor
    · rintro ⟨c, -⟩
      exact absurd c.2 (by rw [patternEdge_kind]; simp)
    · rintro ⟨v, -⟩
      exact v.elim0
  · ext S
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨(0 : Fin 1), (range_patternEdge_band γ hγ e).symm⟩
    · rintro ⟨e, rfl⟩
      exact ⟨(), range_patternEdge_band γ hγ ()⟩

/-- For every link `γ` of a link pattern on `ℝ × ℂ` in standard position, the edge between two
disk-leaves is a strict tree clasper `T` for the image of `γ`, the clasper
`Clasper.patternEdge` for `γ` has its constituents, and this clasper is a tree clasper,
admissible and strict, in the sense of `Clasper.IsTree`, `Clasper.Component.IsAdmissible` and
`Clasper.IsStrictTree`. -/
theorem TreeClasper.exists_hasConstituentsOf_patternEdge
    {P : LinkPattern 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} (γ : P.Link)
    (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ range γ.toFun ↔ p.2 ∈ F) :
    ∃ T : TreeClasper stdOr (range γ.toFun),
      T.toGraphClasper.HasConstituentsOf (patternEdge γ hγ) ∧ T.IsAdmissible ∧ T.IsStrict ∧
        (patternEdge γ hγ).IsTree ∧ (∀ K : (patternEdge γ hγ).Component, K.IsAdmissible) ∧
        (patternEdge γ hγ).IsStrictTree := by
  have h := GraphClasper.hasConstituentsOf_edgeTree_patternEdge γ hγ
  have hS : (⟨edgeTree _ hγ, isTree_edgeTree _ hγ⟩ :
      TreeClasper stdOr (range γ.toFun)).IsStrict :=
    (TreeClasper.isStrict_iff _).2 (isStrict_edgeTree _ hγ)
  exact ⟨⟨edgeTree _ hγ, isTree_edgeTree _ hγ⟩, h, hS.1, hS,
    h.isTree_iff.2 ⟨⟨edgeTree _ hγ, isTree_edgeTree _ hγ⟩, rfl⟩,
    (TreeClasper.isAdmissibleForest_iff_of_hasConstituentsOf h).2 hS.1,
    (TreeClasper.isStrictTree_iff_of_hasConstituentsOf h).2 hS⟩

/-- A strict tree clasper that is not simple, in both families: for the empty link of `ℝ × ℂ`
the edge between two disk-leaves is a strict tree clasper and not a simple one, and the clasper
with its constituents is a strict tree clasper in the sense of `Clasper.IsStrictTree` and not a
simple one in the sense of `Clasper.IsSimpleTree`. -/
theorem TreeClasper.exists_isStrictTree_not_isSimpleTree_hasConstituentsOf :
    ∃ (T : TreeClasper stdOr (range freeLink.toFun)) (G : Clasper freeLink),
      T.toGraphClasper.HasConstituentsOf G ∧ T.IsStrict ∧ G.IsStrictTree ∧ ¬ T.IsSimple ∧
        ¬ G.IsSimpleTree := by
  obtain ⟨T, h, hA, hS, -, -, hST⟩ :=
    TreeClasper.exists_hasConstituentsOf_patternEdge freeLink exChart_mem_range_freeLink
  have hns : ¬ T.IsSimple := fun hs => by
    obtain ⟨x, hx⟩ := hs.2 ⟨0, hA⟩
    have hx' : x ∈ T.diskLeaf ⟨0, hA⟩ ∩ range freeLink.toFun := hx ▸ mem_singleton x
    obtain ⟨y, -⟩ := hx'.2
    exact isEmptyElim y
  exact ⟨T, _, h, hS, hST, hns,
    fun hg => hns ((TreeClasper.isSimpleTree_iff_of_hasConstituentsOf h).1 hg)⟩

/-- A simple tree clasper in both families: for the rectangular loop `Clasper.rectLink`, which
runs once through each of the two disk-leaves of the edge between two disk-leaves, the edge is a
simple tree clasper, and the clasper with its constituents is a simple tree clasper in the sense
of `Clasper.IsSimpleTree`. -/
theorem TreeClasper.exists_isSimpleTree_hasConstituentsOf :
    ∃ (T : TreeClasper stdOr (range rectLink.toFun)) (G : Clasper rectLink),
      T.toGraphClasper.HasConstituentsOf G ∧ T.IsSimple ∧ G.IsSimpleTree := by
  have hγ := exChart_mem_iff_of_segments (γ := range rectLink.toFun)
    (fun _ hp => mem_range_rectLink_iff hp) fun _ hp => stdFlip_mem_range_rectLink_iff hp
  have h := GraphClasper.hasConstituentsOf_edgeTree_patternEdge rectLink hγ
  have hS : (⟨edgeTree _ hγ, isTree_edgeTree _ hγ⟩ :
      TreeClasper stdOr (range rectLink.toFun)).IsSimple :=
    ⟨(TreeClasper.isStrict_iff _).2 (isStrict_edgeTree _ hγ),
      isSimple_edgeTree (fun _ hp => mem_range_rectLink_iff hp)
        fun _ hp => stdFlip_mem_range_rectLink_iff hp⟩
  exact ⟨⟨edgeTree _ hγ, isTree_edgeTree _ hγ⟩, patternEdge rectLink hγ, h, hS,
    (TreeClasper.isSimpleTree_iff_of_hasConstituentsOf h).2 hS⟩

end LinkPattern

/-! ### `C_k`-moves -/

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M}

/-- Two links are related by a `C_k`-move exactly when surgery on a strict tree clasper with
`k - 1` nodes for the first gives a link equivalent to the second. -/
theorem isCMove_iff_exists_treeClasper (o : Manifold.Orientation I M) (k : ℕ)
    (γ γ' : Link I M P c) :
    γ.IsCMove o k γ' ↔ ∃ (T : TreeClasper o γ.carrier) (γ₁ : Link I M P c),
      T.IsStrict ∧ T.numNodes + 1 = k ∧ γ.IsSurgery T.toGraphClasper γ₁ ∧ γ₁.Equivalent γ' :=
  ⟨fun ⟨T, γ₁, hT, hS, hk, hs, he⟩ =>
      ⟨⟨T, hT⟩, γ₁, (TreeClasper.isStrict_iff _).2 hS, hk, hs, he⟩,
    fun ⟨T, γ₁, hS, hk, hs, he⟩ =>
      ⟨T.toGraphClasper, γ₁, T.isTree, T.isStrict_iff.1 hS, hk, hs, he⟩⟩

/-- Two links are related by a simple `C_k`-move exactly when surgery on a simple tree clasper
with `k - 1` nodes for the first gives a link equivalent to the second. -/
theorem isSimpleCMove_iff_exists_treeClasper (o : Manifold.Orientation I M) (k : ℕ)
    (γ γ' : Link I M P c) :
    γ.IsSimpleCMove o k γ' ↔ ∃ (T : TreeClasper o γ.carrier) (γ₁ : Link I M P c),
      T.IsSimple ∧ T.numNodes + 1 = k ∧ γ.IsSurgery T.toGraphClasper γ₁ ∧ γ₁.Equivalent γ' :=
  ⟨fun ⟨T, γ₁, hT, hS, hs, hk, hsur, he⟩ =>
      ⟨⟨T, hT⟩, γ₁, ⟨(TreeClasper.isStrict_iff _).2 hS, hs⟩, hk, hsur, he⟩,
    fun ⟨T, γ₁, hS, hk, hsur, he⟩ =>
      ⟨T.toGraphClasper, γ₁, T.isTree, T.isStrict_iff.1 hS.1, hS.2, hk, hsur, he⟩⟩

end Link

end Clasper
