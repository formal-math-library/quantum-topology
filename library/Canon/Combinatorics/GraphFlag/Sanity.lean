import Canon.Combinatorics.GraphFlag
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Data.Set.Card

/-!
# Tests for the flags of a graph

A flag is a vertex with an edge ending at it.  The tests check the parts of a flag, count the
flags on one edge (two for an edge with distinct ends, one for a loop), identify the flags at a
vertex with Mathlib's incidence set, and compute the set of flags for graphs without edges, for
the graphs with two vertices joined by a set of edges (the theta graph has six flags), for
bouquets of loops (the figure eight has two) and for simple graphs.
-/

namespace Graph.FlagSanity

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β} {e : β} {x y z : α}

/-- A flag consists of a vertex of the graph and an edge of the graph. -/
theorem fst_mem_vertexSet_and_snd_mem_edgeSet {p : α × β} (h : p ∈ G.flagSet) :
    p.1 ∈ V(G) ∧ p.2 ∈ E(G) :=
  ⟨Inc.vertex_mem h, Inc.edge_mem h⟩

/-- The flags on an edge from `x` to `y` are the two pairs `(x, e)` and `(y, e)`. -/
theorem setOf_flag_snd_eq (h : G.IsLink e x y) :
    {p | p ∈ G.flagSet ∧ p.2 = e} = {(x, e), (y, e)} := by
  ext ⟨v, e'⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hv, rfl⟩
    rcases Inc.eq_or_eq_of_isLink hv h with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨y, h⟩, rfl⟩
    · exact ⟨⟨x, h.symm⟩, rfl⟩

/-- A vertex that is not an end of an edge forms no flag with it. -/
theorem notMem_flagSet_of_isLink (h : G.IsLink e x y) (hx : z ≠ x) (hy : z ≠ y) :
    (z, e) ∉ G.flagSet := fun hz =>
  (Inc.eq_or_eq_of_isLink hz h).elim hx hy

/-- An edge with two distinct ends has exactly two flags. -/
theorem ncard_setOf_flag_snd_eq (h : G.IsLink e x y) (hxy : x ≠ y) :
    {p | p ∈ G.flagSet ∧ p.2 = e}.ncard = 2 := by
  rw [setOf_flag_snd_eq h, Set.ncard_pair fun hp => hxy (congrArg Prod.fst hp)]

/-- A loop has exactly one flag, as a flag is a pair of a vertex and an edge. -/
theorem setOf_flag_snd_eq_of_isLoopAt (h : G.IsLoopAt e x) :
    {p | p ∈ G.flagSet ∧ p.2 = e} = {(x, e)} := by
  rw [setOf_flag_snd_eq h, Set.pair_eq_singleton]

/-- The edges of the flags at a vertex form Mathlib's incidence set of the vertex. -/
theorem setOf_mk_mem_flagSet (v : α) : {e | (v, e) ∈ G.flagSet} = G.incidenceSet v :=
  rfl

/-- A graph without edges has no flag. -/
theorem flagSet_noEdge (V : Set α) : (Graph.noEdge V β).flagSet = ∅ := by
  ext p
  simp [flagSet, Inc]

/-- In the graph with two vertices `u`, `v` joined by the edges of `F`, the flags are all the
pairs of one of `u`, `v` with an edge of `F`. -/
theorem flagSet_banana (u v : α) (F : Set β) : (banana u v F).flagSet = {u, v} ×ˢ F := by
  ext ⟨w, f⟩
  simp [flagSet, and_comm]

/-- The theta graph, two vertices joined by three edges, has six flags. -/
theorem ncard_flagSet_theta :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))).flagSet.ncard = 6 := by
  rw [flagSet_banana, Set.ncard_prod, Set.ncard_pair (by decide), Set.ncard_univ, Nat.card_fin]

/-- The figure eight, one vertex with two loops, has two flags. -/
theorem ncard_flagSet_figureEight :
    (bouquet (0 : Fin 1) (Set.univ : Set (Fin 2))).flagSet.ncard = 2 := by
  rw [flagSet_banana, Set.pair_eq_singleton, Set.ncard_prod, Set.ncard_singleton, Set.ncard_univ,
    Nat.card_fin]

/-- In a simple graph the flags are the pairs of an edge and one of its two ends. -/
theorem mk_mem_flagSet_ofSimpleGraph (H : SimpleGraph α) (v : α) (f : Sym2 α) :
    (v, f) ∈ (ofSimpleGraph H).flagSet ↔ f ∈ H.edgeSet ∧ v ∈ f := by
  simp only [flagSet, Set.mem_ofPred_eq, Inc, ofSimpleGraph_isLink]
  constructor
  · rintro ⟨w, rfl, hw⟩
    exact ⟨hw, Sym2.mem_mk_left v w⟩
  · rintro ⟨hf, hv⟩
    exact ⟨Sym2.Mem.other hv, (Sym2.other_spec hv).symm, hf⟩

end Graph.FlagSanity
