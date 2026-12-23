/-
Tests of the admissible, strict and simple graph claspers: what each flag asks, the link with the
admissibility, strictness and simplicity of graph claspers used by tree claspers and moves, with
graph schemes and with simple disk-leaves; the standard edge between two disk-leaves, which has
all three properties, as has the edge for the link of two loops in the 3-sphere; an edge from a
leaf to a disk-leaf, which is admissible and simple and not strict; claspers for the empty link
and for three lines, which are strict and not simple; the Y-clasper with three leaves, which is
simple and not admissible; the hexagonal ring, which is strict and not a tree.
-/
import Canon.Clasper.GraphKind
import Canon.Clasper.Graph.Sanity
import Canon.Clasper.GraphScheme
import Canon.Clasper.SimpleDiskLeaf
import Canon.Lemmas.Clasper.BoxExample
import Canon.Lemmas.Clasper.SchemeExamples
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.SphereEdge
import Canon.Lemmas.Clasper.PairedLines

namespace Clasper.GraphKindSanity

open scoped Manifold ContDiff

/-! ### What the flags ask -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- Link. For every choice of the flags the notion asks exactly the admissibility, the
strictness, the simplicity of graph claspers that tree claspers and the moves of links use. -/
theorem isOfKind_iff_imp (a s p : Bool) (G : GraphClasper o γ) :
    G.IsOfKind a s p ↔ (a → G.IsAdmissible) ∧ (s → G.IsStrict) ∧ (p → G.IsSimple) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun ha => h1 (Or.inl ha), fun hs => ⟨h1 (Or.inr hs), h2 hs⟩, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun h => h.elim h1 fun hs => (h2 hs).1, fun hs => (h2 hs).2, h3⟩

/-- Link. With one flag set the notion is the admissibility, the strictness, the simplicity of
graph claspers. -/
theorem isOfKind_iff (G : GraphClasper o γ) :
    (G.IsOfKind true false false ↔ G.IsAdmissible) ∧
      (G.IsOfKind false true false ↔ G.IsStrict) ∧ (G.IsOfKind false false true ↔ G.IsSimple) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [isOfKind_iff_imp] <;> simp

/-- Property. With no flag set nothing is asked: every graph clasper is a graph clasper. -/
theorem isOfKind_false_false_false (G : GraphClasper o γ) : G.IsOfKind false false false :=
  (isOfKind_iff_imp _ _ _ G).2
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- Property. The flags are independent: a graph clasper has several of the properties exactly
when it has each of them. -/
theorem isOfKind_iff_and (a s p : Bool) (G : GraphClasper o γ) :
    G.IsOfKind a s p ↔
      G.IsOfKind a false false ∧ G.IsOfKind false s false ∧ G.IsOfKind false false p := by
  simp only [isOfKind_iff_imp]
  simp

/-- Property (admissible, spelled out). A graph clasper is admissible exactly when the
component of each of its points, in its surface, contains a disk-leaf. -/
theorem isOfKind_admissible_iff (G : GraphClasper o γ) :
    G.IsOfKind true false false ↔
      ∀ x ∈ G.carrier, ∃ d, G.diskLeaf d ⊆ connectedComponentIn G.carrier x :=
  (isOfKind_iff G).1

/-- Property (strict, spelled out). A graph clasper is strict exactly when it is admissible and
has no leaves: all its one-ended constituents are disk-leaves. -/
theorem isOfKind_strict_iff (G : GraphClasper o γ) :
    G.IsOfKind false true false ↔ G.IsOfKind true false false ∧ G.numLeaves = 0 := by
  rw [(isOfKind_iff G).2.1, (isOfKind_iff G).1]
  exact Iff.rfl

/-- Property (simple, spelled out). A graph clasper for `γ` is simple exactly when each of its
disk-leaves has exactly one point in common with `γ`. -/
theorem isOfKind_simple_iff (G : GraphClasper o γ) :
    G.IsOfKind false false true ↔ ∀ d, (G.diskLeaf d ∩ γ).ncard = 1 := by
  rw [(isOfKind_iff G).2.2]
  exact ⟨fun h d => Set.ncard_eq_one.2 (h d), fun h d => Set.ncard_eq_one.1 (h d)⟩

/-- Property. A strict graph clasper is admissible. -/
theorem isOfKind_admissible_of_strict {G : GraphClasper o γ} (h : G.IsOfKind false true false) :
    G.IsOfKind true false false :=
  ((isOfKind_strict_iff G).1 h).1

/-- Link (simple disk-leaves). A graph clasper is simple exactly when every one of its
disk-leaves is a simple disk-leaf of the clasper without boxes that it is. -/
theorem isOfKind_simple_iff_isSimpleDiskLeaf (G : GraphClasper o γ) :
    G.IsOfKind false false true ↔ ∀ d, G.toBoxedClasper.IsSimpleDiskLeaf d :=
  (isOfKind_iff G).2.2

/-- Link (graph schemes). A family of graph claspers is a graph scheme with given properties
exactly when its members are pairwise disjoint, and each of them is connected and is a graph
clasper with these properties. -/
theorem isGraphScheme_iff_isOfKind {l : ℕ} (strict admissible simple : Bool)
    (S : Fin l → GraphClasper o γ) :
    IsGraphScheme strict admissible simple S ↔
      Pairwise (fun i j => Disjoint (S i).carrier (S j).carrier) ∧
        ∀ i, IsConnected (S i).carrier ∧ (S i).IsOfKind admissible strict simple := by
  simp only [isOfKind_iff_imp]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i => ⟨(h2 i).1, (h2 i).2.2.1, (h2 i).2.1, (h2 i).2.2.2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i => ⟨(h2 i).1, (h2 i).2.2.1, (h2 i).2.1, (h2 i).2.2.2⟩⟩

/-- Property. An admissible graph clasper with at least one edge has a disk-leaf; so a graph
clasper made of leaves, nodes and edges alone is not admissible. -/
theorem numDiskLeaves_pos_of_isOfKind {G : GraphClasper o γ} (h : G.IsOfKind true false false)
    (hG : 0 < G.numEdges) : 0 < G.numDiskLeaves :=
  GraphClasper.IsAdmissible.numDiskLeaves_pos ((isOfKind_iff G).1.1 h) hG

/-- Property. A strict tree clasper with `n` nodes, in a Hausdorff manifold, has `n + 2`
disk-leaves and `2 n + 1` edges. -/
theorem counts_of_isTree_of_isOfKind [T2Space M] {G : GraphClasper o γ} (hT : G.IsTree)
    (h : G.IsOfKind false true false) :
    G.numDiskLeaves = G.numNodes + 2 ∧ G.numEdges = 2 * G.numNodes + 1 :=
  GraphClasper.IsTree.counts_of_isStrict hT ((isOfKind_iff G).2.1.1 h)

/-- Non-example. For the empty link no graph clasper with a disk-leaf is simple: a disk-leaf
that the link does not cross is not simple. -/
theorem not_isOfKind_simple_of_link_empty (G : GraphClasper o (∅ : Set M))
    (h : 0 < G.numDiskLeaves) : ¬ G.IsOfKind false false true := fun hs =>
  GraphClasper.not_isSimple_of_link_empty G h ((isOfKind_iff G).2.2.1 hs)

/-- Example (degenerate). The graph clasper without constituents has all three properties. -/
theorem isOfKind_emptyClasper :
    (GraphClasper.emptyClasper o γ).IsOfKind true true true :=
  (isOfKind_iff_imp _ _ _ _).2 ⟨fun _ => GraphClasper.isStrict_emptyClasper.1,
    fun _ => GraphClasper.isStrict_emptyClasper, fun _ d => d.elim0⟩

end General

/-! ### Examples -/

/-- Example. The standard edge between two disk-leaves, each crossed once by one of two lines,
is an admissible, strict and simple graph clasper for the two lines. -/
theorem isOfKind_stdTree : stdTree.IsOfKind true true true :=
  (isOfKind_iff_imp _ _ _ _).2
    ⟨fun _ => isStrict_stdTree.1, fun _ => isStrict_stdTree, fun _ => isSimple_stdTree⟩

/-- Example, in the setting of the source. In the 3-sphere, the clasper with one edge for the link
of two loops, one loop through each of its two disk-leaves, is an admissible, strict and simple
graph clasper. -/
theorem isOfKind_sphereEdge : sphereEdge.IsOfKind true true true :=
  (isOfKind_iff_imp _ _ _ _).2
    ⟨fun _ => sphereEdge_spec.2.1.1, fun _ => sphereEdge_spec.2.1, fun _ => sphereEdge_spec.2.2.1⟩

/-- Example and non-example. The edge from a disk-leaf, crossed once by a line, to an annular
leaf is admissible and simple; it is not strict, because it has a leaf. -/
theorem isOfKind_mixedTree :
    mixedTree.IsOfKind true false true ∧ ¬ mixedTree.IsOfKind false true false :=
  ⟨(isOfKind_iff_imp _ _ _ _).2 ⟨fun _ => isAdmissible_mixedTree, fun h => absurd h (by decide),
      fun _ => isSimple_mixedTree⟩,
    fun h => not_isStrict_mixedTree ((isOfKind_iff _).2.1.1 h)⟩

/-- Example and non-example. An edge from a leaf to a disk-leaf is admissible and not strict,
for every set in standard position to it. -/
theorem isOfKind_leafEdge (γ : Set (ℝ × ℂ)) (hl : ∀ p ∈ leafDomain, p ∉ γ)
    (hd : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ ↔ p.2 ∈ F) :
    (leafEdge γ hl hd).IsOfKind true false false ∧ ¬ (leafEdge γ hl hd).IsOfKind false true false :=
  ⟨(isOfKind_iff _).1.2 isAdmissible_leafEdge,
    fun h => absurd ((isOfKind_iff _).2.1.1 h).2 (by show (1 : ℕ) ≠ 0; decide)⟩

/-- Example and non-example. The edge between two disk-leaves, as a clasper for the empty link,
is admissible and strict; it is not simple, the link crossing neither disk-leaf. -/
theorem isOfKind_freeEdgeTree :
    freeEdgeTree.IsOfKind true true false ∧ ¬ freeEdgeTree.IsOfKind false false true :=
  ⟨(isOfKind_iff_imp _ _ _ _).2 ⟨fun _ => isStrict_freeEdgeTree.1, fun _ => isStrict_freeEdgeTree,
      fun h => absurd h (by decide)⟩,
    not_isOfKind_simple_of_link_empty freeEdgeTree (by show 0 < 2; norm_num)⟩

/-- Example and non-example. The edge between two disk-leaves is a strict graph clasper for
three lines, two of which cross the first disk-leaf and one the second; it is not simple. -/
theorem isOfKind_edgeTree_pairedLines :
    (edgeTree pairedLines exChart_mem_pairedLines).IsOfKind true true false ∧
      ¬ (edgeTree pairedLines exChart_mem_pairedLines).IsOfKind false false true := by
  refine ⟨(isOfKind_iff_imp _ _ _ _).2 ⟨fun _ => (isStrict_edgeTree _ _).1,
    fun _ => isStrict_edgeTree _ _, fun h => absurd h (by decide)⟩, fun h => ?_⟩
  obtain ⟨x, hx⟩ := h.2.2 rfl (0 : Fin 2)
  have h1 := mem_diskLeaf_zero_inter_pairedLines.1
  have h2 := mem_diskLeaf_zero_inter_pairedLines.2
  rw [hx] at h1 h2
  have h3 : ((0 : ℝ), (0 : ℂ)) = (0, 1 / 4) := (Set.mem_singleton_iff.1 h1).trans
    (Set.mem_singleton_iff.1 h2).symm
  have h4 : (0 : ℂ) = 1 / 4 := congrArg Prod.snd h3
  norm_num at h4

/-- Example and non-example. The Y-clasper with three annular leaves has no disk-leaf: it is
simple, no condition being asked, and it is not admissible, hence not strict. -/
theorem isOfKind_flatY (γ : Set (ℝ × ℂ))
    (hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, slotRot k (stdFlip false p) ∉ γ)
    (hn : ∀ p ∈ nodeDomain, p ∉ γ) :
    (flatY γ hl hn).IsOfKind false false true ∧ ¬ (flatY γ hl hn).IsOfKind true false false ∧
      ¬ (flatY γ hl hn).IsOfKind false true false :=
  ⟨(isOfKind_iff _).2.2.2 fun d => d.elim0,
    fun h => not_isAdmissible_flatY ((isOfKind_iff _).1.1 h),
    fun h => not_isStrict_flatY ((isOfKind_iff _).2.1.1 h)⟩

/-- Example. The hexagonal ring, six nodes in a cycle each carrying a disk-leaf, is an
admissible and strict graph clasper which is not a tree clasper. -/
theorem isOfKind_hexRing : hexRing.IsOfKind true true false ∧ ¬ hexRing.IsTree :=
  ⟨(isOfKind_iff_imp _ _ _ _).2 ⟨fun _ => isStrict_hexRing.1, fun _ => isStrict_hexRing,
    fun h => absurd h (by decide)⟩, not_isTree_hexRing⟩

end Clasper.GraphKindSanity
