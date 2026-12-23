/-
Lollipop trees: without its loops the graph is a tree, and the trunk parts it.
-/
import Canon.Lemmas.Checks.Proofs.BandedGraphBetti
import Canon.WRT.LollipopTree
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The tree of a lollipop tree

A lollipop tree of genus `g` has first Betti number `g` and exactly `g` loops.  So the other edges
form a tree, and a trunk is an edge of it without which it falls into two trees, one with the
vertices of all loops and one with all univalent vertices.  Conversely, when a disc with `g` holes
retracts onto a graph with univalent and trivalent vertices, these properties make the graph a
lollipop tree.

## Main results

* `Checks.BandedGraph.isTreeOffLoops`: the edges that are no loops form a tree;
* `Checks.BandedGraph.isTrunk_iff`: trunks part the tree;
* `Checks.BandedGraph.isLollipopTree_iff`: lollipop trees by these properties.
-/

noncomputable section

open Set Function

namespace Checks.BandedGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- The two ends of an edge. -/
def endPair (G : Skein.StripGraph F nV nE) (e : Fin nE) : Sym2 (Fin nV) :=
  s(G.ends e false, G.ends e true)

/-- The simple graph of the edges that are not listed in `loop`.  Edges with equal ends leave no
trace in it. -/
def loopComplement (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE) :
    SimpleGraph (Fin nV) :=
  SimpleGraph.fromEdgeSet (endPair G '' (range loop)ᶜ)

/-- The edges that are not listed in `loop` form a tree: their graph is a tree, no two of them have
the same ends, and each of them has two different ends. -/
structure IsTreeOffLoops (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE) : Prop where
  /-- The simple graph of these edges is a tree. -/
  isTree : (loopComplement G loop).IsTree
  /-- No two of these edges have the same ends. -/
  injOn : InjOn (endPair G) (range loop)ᶜ
  /-- None of these edges is a loop. -/
  ends_ne : ∀ e ∉ range loop, G.ends e false ≠ G.ends e true

/-- An edge that is no loop joins its ends. -/
theorem adj_ends (he : ∀ e, G.ends e false = G.ends e true ↔ e ∈ range loop) {e : Fin nE}
    (h : e ∉ range loop) : (loopComplement G loop).Adj (G.ends e false) (G.ends e true) :=
  (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, h, rfl⟩, fun h' => h ((he e).1 h')⟩

/-- **The complement of the loops is a tree.** -/
theorem isTreeOffLoops (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hG : Topology.IsDeformationRetract G.support) (hl : Injective loop)
    (he : ∀ e, G.ends e false = G.ends e true ↔ e ∈ range loop) : IsTreeOffLoops G loop := by
  classical
  have hcard := card_edges_add_one hF hG
  have hnE : g ≤ nE := by simpa using Fintype.card_le_of_injective _ hl
  have hv : Nonempty (Fin nV) := ⟨⟨0, by omega⟩⟩
  have hconn : (loopComplement G loop).Connected := by
    refine (SimpleGraph.connected_iff _).2 ⟨fun v w => ?_, hv⟩
    refine (forall_iff_of_edges hF hG (p := (loopComplement G loop).Reachable v) (fun e => ?_)
      v w).1 (SimpleGraph.Reachable.refl v)
    by_cases h : e ∈ range loop
    · rw [(he e).2 h]
    · exact ⟨fun h' => h'.trans (adj_ends he h).reachable,
        fun h' => h'.trans (adj_ends he h).symm.reachable⟩
  have hedge : ∀ e : ((range loop)ᶜ : Set (Fin nE)),
      endPair G e ∈ (loopComplement G loop).edgeSet := fun e => adj_ends he e.2
  let f : ((range loop)ᶜ : Set (Fin nE)) → (loopComplement G loop).edgeSet :=
    fun e => ⟨endPair G e, hedge e⟩
  have hf : Surjective f := by
    rintro ⟨x, hx⟩
    rw [loopComplement, SimpleGraph.edgeSet_fromEdgeSet] at hx
    obtain ⟨⟨e, h, rfl⟩, -⟩ := hx
    exact ⟨⟨e, h⟩, rfl⟩
  have h1 : Nat.card ((range loop)ᶜ : Set (Fin nE)) + 1 = Nat.card (Fin nV) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fin, ← Set.toFinset_card, Set.toFinset_range,
      Finset.card_image_of_injective _ hl, Finset.card_univ, Fintype.card_fin]
    omega
  have h2 := hconn.card_vert_le_card_edgeSet_add_one
  have h3 := Nat.card_le_card_of_surjective f hf
  have h4 : Nat.card ((range loop)ᶜ : Set (Fin nE)) = Nat.card (loopComplement G loop).edgeSet := by
    omega
  refine ⟨SimpleGraph.isTree_iff_connected_and_card.2 ⟨hconn, by omega⟩, fun e h e' h' hee => ?_,
    fun e h h' => h ((he e).1 h')⟩
  have hb : Bijective f := (Nat.bijective_iff_surjective_and_card f).2 ⟨hf, h4⟩
  exact congrArg Subtype.val (@hb.1 ⟨e, h⟩ ⟨e', h'⟩ (Subtype.ext hee))

/-- The tree without the interior of the edge `e`. -/
abbrev without (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE) (e : Fin nE) :
    SimpleGraph (Fin nV) :=
  (loopComplement G loop).deleteEdges {endPair G e}

/-- The edge `e` of the tree **parts the loops from the points**: without its interior one of the
two trees left, that of one end of `e`, meets all loops, and the other, that of the other end,
has all univalent vertices. -/
def IsTrunkEdge (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE) (e : Fin nE) : Prop :=
  e ∉ range loop ∧ ∃ b, (∀ i, (without G loop e).Reachable (G.ends e b) (G.ends (loop i) false)) ∧
    ∀ v, (G.halfEdges v).card = 1 → (without G loop e).Reachable (G.ends e !b) v

/-- Without an edge of the tree every vertex is joined to one of its ends. -/
theorem exists_reachable_end (hT : IsTreeOffLoops G loop) (e : Fin nE) (v : Fin nV) :
    ∃ b, (without G loop e).Reachable (G.ends e b) v := by
  have h := (SimpleGraph.reachable_iff_reflTransGen _ _).1
    (hT.1.connected.preconnected (G.ends e false) v)
  induction h with
  | refl => exact ⟨false, .refl _⟩
  | @tail w w' _ hw ih =>
    by_cases hs : s(w, w') = endPair G e
    · rcases Sym2.eq_iff.1 hs with ⟨-, h2⟩ | ⟨-, h2⟩
      exacts [⟨true, h2 ▸ .refl _⟩, ⟨false, h2 ▸ .refl _⟩]
    · obtain ⟨b, hb⟩ := ih
      exact ⟨b, hb.trans (SimpleGraph.deleteEdges_adj.2 ⟨hw, hs⟩).reachable⟩

/-- **The trunk.**  A trunk is an edge of the tree that parts it into a tree with the vertices of
the loops and one with the univalent vertices. -/
theorem isTrunk_iff (he : ∀ e, G.ends e false = G.ends e true ↔ e ∈ range loop)
    (hT : IsTreeOffLoops G loop) (e : Fin nE) :
    WRT.IsTrunk G loop e ↔ IsTrunkEdge G loop e := by
  constructor
  · rintro ⟨U, hU, hl, hu⟩
    have hpres : ∀ v w, (without G loop e).Reachable v w → (v ∈ U ↔ w ∈ U) := fun v w h => by
      replace h := (SimpleGraph.reachable_iff_reflTransGen _ _).1 h
      induction h with
      | refl => rfl
      | @tail w w' _ hw ih =>
        obtain ⟨⟨⟨e', h', hee⟩, -⟩, hne⟩ := SimpleGraph.deleteEdges_adj.1 hw
        have := (hU e').2 fun h => hne (h ▸ hee.symm)
        rcases Sym2.eq_iff.1 hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [ih.trans this, ih.trans this.symm]
    have hone : ∃ b, G.ends e b ∈ U ∧ G.ends e (!b) ∉ U := by
      have h : ¬ (G.ends e false ∈ U ↔ G.ends e true ∈ U) := fun h => (hU e).1 h rfl
      by_cases h0 : G.ends e false ∈ U
      · exact ⟨false, h0, fun h1 => h (iff_of_true h0 h1)⟩
      · exact ⟨true, by_contra fun h1 => h (iff_of_false h0 h1), h0⟩
    obtain ⟨b, hb, hb'⟩ := hone
    refine ⟨fun h => (hU e).1 (by rw [(he e).2 h]) rfl, b, fun i => ?_, fun v hv => ?_⟩
    · obtain ⟨b', h⟩ := exists_reachable_end hT e (G.ends (loop i) false)
      rcases Bool.eq_or_eq_not b' b with rfl | rfl
      · exact h
      · exact absurd ((hpres _ _ h).2 (hl i)) hb'
    · obtain ⟨b', h⟩ := exists_reachable_end hT e v
      rcases Bool.eq_or_eq_not b' b with rfl | rfl
      · exact absurd ((hpres _ _ h).1 hb) (hu v hv)
      · exact h
  · rintro ⟨h, b, h1, h2⟩
    have hbridge : ¬ (without G loop e).Reachable (G.ends e b) (G.ends e !b) := by
      have := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.1.isAcyclic (adj_ends he h)
      cases b
      · exact this
      · exact fun h' => this h'.symm
    refine ⟨{v | (without G loop e).Reachable (G.ends e b) v}, fun e' => ⟨?_, fun hne => ?_⟩, h1,
      fun v hv hv' => hbridge (SimpleGraph.Reachable.trans hv' (h2 v hv).symm)⟩
    · rintro hiff rfl
      cases b
      · exact hbridge (hiff.1 (.refl _))
      · exact hbridge (hiff.2 (.refl _))
    · by_cases h' : e' ∈ range loop
      · rw [(he e').2 h']
      · have hadj : (without G loop e).Adj (G.ends e' false) (G.ends e' true) :=
          SimpleGraph.deleteEdges_adj.2 ⟨adj_ends he h', fun hs => hne (hT.2 h' h hs)⟩
        exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩

/-- The half-edges are twice as many as the edges. -/
theorem sum_card_halfEdges (G : Skein.StripGraph F nV nE) :
    ∑ v, (G.halfEdges v).card = 2 * nE := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun h : Fin nE × Bool => G.ends h.1 h.2)
    (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _
  refine h.symm.trans ?_
  simp [Fintype.card_prod, mul_comm]

/-- **Lollipop trees by their trees.**  Let an open disc with `g` holes retract by deformation onto
a banded graph.  It is a lollipop tree when its vertices are univalent and trivalent, it has
exactly the `g` loops given, the other edges form a tree, and if there are univalent vertices, an
edge of this tree parts it into a tree that meets all loops and one with all univalent vertices.
A single loop with its one vertex counts as a lollipop tree as well. -/
theorem isLollipopTree_iff (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hG : Topology.IsDeformationRetract G.support) :
    WRT.IsLollipopTree G loop ↔
      ((g = 1 ∧ nV = 1 ∧ nE = 1) ∨ ∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1) ∧
      Injective loop ∧ {e | G.ends e false = G.ends e true} = range loop ∧
      IsTreeOffLoops G loop ∧
      ((∃ v, (G.halfEdges v).card = 1) → ∃ e, IsTrunkEdge G loop e) := by
  constructor
  · rintro ⟨-, -, hl, he, hval, ht⟩
    have hT := isTreeOffLoops hF hG hl he
    refine ⟨hval.imp id And.right, hl, Set.ext he, hT, fun hv => ?_⟩
    obtain ⟨e, h⟩ := ht hv
    exact ⟨e, (isTrunk_iff he hT e).1 h⟩
  · rintro ⟨hval, hl, he, hT, ht⟩
    replace he : ∀ e, G.ends e false = G.ends e true ↔ e ∈ range loop := Set.ext_iff.1 he
    refine ⟨hF, hG, hl, he, hval.imp id fun h => ⟨?_, h⟩, fun hv => ?_⟩
    · by_contra! hn
      have h3 : ∀ v, (G.halfEdges v).card = 3 := fun v => (h v).resolve_right (hn.2 v)
      have h1 := sum_card_halfEdges G
      have h2 := card_edges_add_one hF hG
      have := hT.1.connected.nonempty
      have hnV : 0 < nV := by simpa using Fintype.card_pos (α := Fin nV)
      simp [h3] at h1
      omega
    · obtain ⟨e, h⟩ := ht hv
      exact ⟨e, (isTrunk_iff he hT e).2 h⟩

end Checks.BandedGraph

end
