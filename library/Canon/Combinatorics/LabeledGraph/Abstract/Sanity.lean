import Canon.Combinatorics.LabeledGraph.Abstract
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Sign.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.RepresentationTheory.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for labeled graphs

General facts: the head of the reversed direction is the tail; as many edge directions end at a
vertex as start there; a finite graph has an even number of edge directions; every edge has two
elements and every edge direction lies on exactly one edge; a map of edge directions that
commutes with the changes of direction takes edges to edges and, if it commutes with the tail
maps, heads to heads; the two directions of an edge carry labels exchanged by the label
involution; an external vertex is the tail of exactly one edge direction and the head of exactly
one, so that an isolated vertex, a vertex with a loop and a vertex of valency two or more are
not external. Labeled graphs exist exactly over involutions of the labels.

The external vertices are a choice of external vertices in the sense of `ExternalVertexChoice`,
and every such choice is the set of external vertices of a labeled graph.

Examples, all built from a list of edges by `ofEdges`: the empty graph; isolated vertices, none
of which can be external; a directed edge as a partially directed graph; an edge labeled by a
one-dimensional representation of a group, whose opposite direction carries the dual
representation; three graphs with two labels fixed by the involution, with one, two and three
vertices; the star with `n` external leaves and its infinite analogue.
-/

namespace AbstractLabeledGraph.Sanity

open ExternalVertexChoice (valency)

universe u v

variable {Λ : Type u} {ν : Λ → Λ}

/-! ### General facts -/

/-- The head of the reversed direction is the tail. -/
theorem head_rev (Γ : AbstractLabeledGraph.{u, v} Λ ν) (e : Γ.E) :
    Γ.head (Γ.rev e) = Γ.tail e :=
  congrArg Γ.tail (Γ.rev_involutive e)

/-- Reversal exchanges the edge directions starting at a vertex with those ending there, so as
many end at a vertex as start there. -/
theorem encard_head_eq (Γ : AbstractLabeledGraph.{u, v} Λ ν) (v : Γ.V) :
    {e | Γ.head e = v}.encard = valency Γ.tail v := by
  have h : {e | Γ.head e = v} = Γ.rev '' {e | Γ.tail e = v} := by
    ext e
    constructor
    · intro he
      exact ⟨Γ.rev e, he, Γ.rev_involutive e⟩
    · rintro ⟨e', he', rfl⟩
      exact (head_rev Γ e').trans he'
  rw [h, Γ.rev_involutive.injective.encard_image, valency]

/-- A graph with finitely many edge directions has an even number of them: they come in pairs of
opposite directions. -/
theorem even_natCard_E (Γ : AbstractLabeledGraph.{u, v} Λ ν) [Finite Γ.E] :
    Even (Nat.card Γ.E) := by
  have := Fintype.ofFinite Γ.E
  rw [Nat.card_eq_fintype_card]
  have h : ∑ _e : Γ.E, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun e _ => Γ.rev e) (fun _ _ => by decide) (fun e _ _ => Γ.rev_ne e)
      (fun e _ => Finset.mem_univ _) (fun e _ => Γ.rev_involutive e)
  rw [Finset.sum_const, Finset.card_univ, nsmul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-- No labeled graph has exactly three edge directions. -/
theorem natCard_E_ne_three (Γ : AbstractLabeledGraph.{u, v} Λ ν) : Nat.card Γ.E ≠ 3 := fun h => by
  have : Finite Γ.E := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  have h2 := even_natCard_E Γ
  rw [h] at h2
  exact absurd h2 (by decide)

/-- Every edge has exactly two elements. -/
theorem encard_eq_two_of_mem_edgeSet (Γ : AbstractLabeledGraph.{u, v} Λ ν) {s : Set Γ.E}
    (hs : s ∈ Γ.edgeSet) : s.encard = 2 := by
  obtain ⟨e, rfl⟩ := hs
  exact Set.encard_pair (Γ.rev_ne e).symm

/-- Every edge direction lies on exactly one edge. -/
theorem existsUnique_mem_edgeSet (Γ : AbstractLabeledGraph.{u, v} Λ ν) (e : Γ.E) :
    ∃! s, s ∈ Γ.edgeSet ∧ e ∈ s := by
  refine ⟨{e, Γ.rev e}, ⟨⟨e, rfl⟩, Set.mem_insert _ _⟩, ?_⟩
  rintro _ ⟨⟨e', rfl⟩, he⟩
  rcases he with rfl | he
  · rfl
  · rw [Set.mem_singleton_iff] at he
    subst he
    rw [Γ.rev_involutive e', Set.pair_comm]

/-- A map of edge directions that commutes with the changes of direction takes edges to edges. -/
theorem image_mem_edgeSet (Γ₁ Γ₂ : AbstractLabeledGraph.{u, v} Λ ν) (g : Γ₁.E → Γ₂.E)
    (hg : ∀ e, g (Γ₁.rev e) = Γ₂.rev (g e)) {s : Set Γ₁.E} (hs : s ∈ Γ₁.edgeSet) :
    g '' s ∈ Γ₂.edgeSet := by
  obtain ⟨e, rfl⟩ := hs
  exact ⟨g e, by rw [Set.image_pair, hg]⟩

/-- A map `f` of vertices and a map `g` of edge directions that commute with the tail maps and
with the changes of direction commute with the head maps. -/
theorem head_map (Γ₁ Γ₂ : AbstractLabeledGraph.{u, v} Λ ν) (f : Γ₁.V → Γ₂.V) (g : Γ₁.E → Γ₂.E)
    (hf : ∀ e, Γ₂.tail (g e) = f (Γ₁.tail e)) (hg : ∀ e, g (Γ₁.rev e) = Γ₂.rev (g e))
    (e : Γ₁.E) : Γ₂.head (g e) = f (Γ₁.head e) := by
  rw [head, ← hg, hf, head]

/-- The labels of a graph are exchanged by an involution: there is no labeled graph over a map of
the labels that is not one. -/
theorem nonempty_iff_involutive :
    Nonempty (AbstractLabeledGraph.{u, v} Λ ν) ↔ Function.Involutive ν :=
  ⟨fun ⟨Γ⟩ => Γ.involutive, fun h =>
    ⟨⟨PEmpty, PEmpty, PEmpty.elim, PEmpty.elim, fun e => e.elim, fun e => e.elim, PEmpty.elim, h,
      fun e => e.elim, ∅, fun _ hv => hv.elim⟩⟩⟩

/-- There is no labeled graph whose labels are natural numbers exchanged by the successor. -/
theorem isEmpty_nat_succ : IsEmpty (AbstractLabeledGraph.{0, v} ℕ Nat.succ) :=
  ⟨fun Γ => absurd (Γ.involutive 0) (by decide)⟩

/-- In a partially directed graph, where the labels are signs exchanged by negation, an edge
direction labelled `1` has its reverse labelled `-1`: the edge is directed. -/
theorem label_rev_eq_neg_one (Γ : AbstractLabeledGraph.{0, v} SignType Neg.neg) (e : Γ.E)
    (he : Γ.label e = 1) : Γ.label (Γ.rev e) = -1 := by
  rw [Γ.label_rev, he]

/-- In a partially directed graph, an edge direction is labelled `0` exactly when its reverse is:
the edge is undirected. -/
theorem label_rev_eq_zero_iff (Γ : AbstractLabeledGraph.{0, v} SignType Neg.neg) (e : Γ.E) :
    Γ.label (Γ.rev e) = 0 ↔ Γ.label e = 0 := by
  rw [Γ.label_rev]
  cases Γ.label e <;> decide

/-- At most one edge direction starts at an external vertex. -/
theorem eq_of_tail_eq_of_mem_ext (Γ : AbstractLabeledGraph.{u, v} Λ ν) {w : Γ.V}
    (hw : w ∈ Γ.ext) {e e' : Γ.E} (he : Γ.tail e = w) (he' : Γ.tail e' = w) : e = e' :=
  Set.encard_le_one_iff.1 (Γ.valency_eq_one w hw).le e e' he he'

/-- An external vertex is the tail of exactly one edge direction. -/
theorem existsUnique_tail_eq (Γ : AbstractLabeledGraph.{u, v} Λ ν) {w : Γ.V} (hw : w ∈ Γ.ext) :
    ∃! e, Γ.tail e = w := by
  obtain ⟨e, he⟩ := Set.encard_eq_one.1 (Γ.valency_eq_one w hw)
  have he' : Γ.tail e = w := (Set.ext_iff.1 he e).2 rfl
  exact ⟨e, he', fun e' h => eq_of_tail_eq_of_mem_ext Γ hw h he'⟩

/-- An external vertex is the head of exactly one edge direction, the reverse of the one that
starts there. -/
theorem existsUnique_head_eq (Γ : AbstractLabeledGraph.{u, v} Λ ν) {w : Γ.V} (hw : w ∈ Γ.ext) :
    ∃! e', Γ.head e' = w := by
  obtain ⟨e, he, -⟩ := existsUnique_tail_eq Γ hw
  refine ⟨Γ.rev e, (head_rev Γ e).trans he, fun e' he' => ?_⟩
  rw [← eq_of_tail_eq_of_mem_ext Γ hw he' he, Γ.rev_involutive e']

/-- An isolated vertex is not external. -/
theorem notMem_ext_of_forall_tail_ne (Γ : AbstractLabeledGraph.{u, v} Λ ν) {w : Γ.V}
    (hw : ∀ e, Γ.tail e ≠ w) : w ∉ Γ.ext := fun h =>
  (existsUnique_tail_eq Γ h).elim fun e he _ => hw e he

/-- A graph without edge directions has no external vertex. -/
theorem ext_eq_empty_of_isEmpty (Γ : AbstractLabeledGraph.{u, v} Λ ν) [IsEmpty Γ.E] :
    Γ.ext = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ => notMem_ext_of_forall_tail_ne Γ fun e => isEmptyElim e

/-- A vertex of valency at least two is not external. -/
theorem notMem_ext_of_one_lt_valency (Γ : AbstractLabeledGraph.{u, v} Λ ν) {w : Γ.V}
    (hw : 1 < valency Γ.tail w) : w ∉ Γ.ext := fun h =>
  absurd (Γ.valency_eq_one w h).le (not_le.2 hw)

/-- A vertex with a loop is not external: both directions of the loop start there. -/
theorem notMem_ext_of_head_eq_tail (Γ : AbstractLabeledGraph.{u, v} Λ ν) (e : Γ.E)
    (he : Γ.head e = Γ.tail e) : Γ.tail e ∉ Γ.ext := fun h =>
  Γ.rev_ne e (eq_of_tail_eq_of_mem_ext Γ h he rfl)

/-- The edge direction that starts at an external vertex ends at another vertex, and that vertex
is the only neighbour of the external one. -/
theorem head_ne_of_tail_mem_ext (Γ : AbstractLabeledGraph.{u, v} Λ ν) (e : Γ.E)
    (he : Γ.tail e ∈ Γ.ext) : Γ.head e ≠ Γ.tail e := fun h =>
  notMem_ext_of_head_eq_tail Γ e h he

/-! ### External vertices as a choice of vertices of valency one -/

/-- The external vertices of a labeled graph, as a choice of external vertices in the sense of
`ExternalVertexChoice`. -/
def externalChoice (Γ : AbstractLabeledGraph.{u, v} Λ ν) : ExternalVertexChoice Γ.tail where
  ext := Γ.ext
  valency_eq_one := Γ.valency_eq_one

/-- The vertices that are not external are the internal vertices of this choice. -/
theorem internal_externalChoice (Γ : AbstractLabeledGraph.{u, v} Λ ν) :
    (externalChoice Γ).internal = Γ.extᶜ :=
  rfl

/-- The labeled graph with the vertices, edge directions and labels of `Γ` whose external
vertices are those of a choice `c` of external vertices. -/
def withExt (Γ : AbstractLabeledGraph.{u, v} Λ ν) (c : ExternalVertexChoice Γ.tail) :
    AbstractLabeledGraph.{u, v} Λ ν :=
  { Γ with ext := c.ext, valency_eq_one := c.valency_eq_one }

/-- Conversely every choice of external vertices is the set of external vertices of a labeled
graph, and is given back by it. -/
theorem externalChoice_withExt (Γ : AbstractLabeledGraph.{u, v} Λ ν)
    (c : ExternalVertexChoice Γ.tail) : externalChoice (withExt Γ c) = c :=
  rfl

/-- Designating no external vertex is always possible: the graph with the same vertices, edge
directions and labels and no external vertex. -/
theorem ext_withExt_empty (Γ : AbstractLabeledGraph.{u, v} Λ ν) :
    (withExt Γ ⟨∅, fun _ h => h.elim⟩).ext = ∅ :=
  rfl

/-! ### Graphs given by their edges -/

/-- The tail map of a graph given by its edges: the edge `i` has the direction `(i, false)`,
starting at `src i`, and the direction `(i, true)`, starting at `tgt i`. -/
def endTail {V ι : Type v} (src tgt : ι → V) (e : ι × Bool) : V :=
  bif e.2 then tgt e.1 else src e.1

/-- The labeled graph given by its edges: the edge `i` joins `src i` to `tgt i`, its direction
`(i, false)` from `src i` to `tgt i` has the label `l i`, the opposite direction `(i, true)` has
the label `ν (l i)`, and the vertices of `S`, each of valency one, are external. -/
def ofEdges (hν : Function.Involutive ν) {V ι : Type v} (src tgt : ι → V) (l : ι → Λ) (S : Set V)
    (hS : ∀ v ∈ S, valency (endTail src tgt) v = 1) : AbstractLabeledGraph.{u, v} Λ ν where
  V := V
  E := ι × Bool
  tail := endTail src tgt
  rev e := (e.1, !e.2)
  rev_involutive e := by simp
  rev_ne e h := by simpa using congrArg Prod.snd h
  label e := bif e.2 then ν (l e.1) else l e.1
  involutive := hν
  label_rev e := by
    obtain ⟨i, b⟩ := e
    cases b
    · rfl
    · exact (hν (l i)).symm
  ext := S
  valency_eq_one := hS

/-- The head of the direction `(i, false)` of the edge `i` is `tgt i`, and its tail is `src i`. -/
theorem head_ofEdges (hν : Function.Involutive ν) {V ι : Type v} (src tgt : ι → V) (l : ι → Λ)
    (S : Set V) (hS : ∀ v ∈ S, valency (endTail src tgt) v = 1) (i : ι) :
    (ofEdges hν src tgt l S hS).head (i, false) = tgt i ∧
      (ofEdges hν src tgt l S hS).tail (i, false) = src i :=
  ⟨rfl, rfl⟩

/-- The edges of the graph given by its edges are the pairs of directions of the given edges. -/
theorem edgeSet_ofEdges (hν : Function.Involutive ν) {V ι : Type v} (src tgt : ι → V) (l : ι → Λ)
    (S : Set V) (hS : ∀ v ∈ S, valency (endTail src tgt) v = 1) :
    (ofEdges hν src tgt l S hS).edgeSet = Set.range fun i => {(i, false), (i, true)} := by
  ext s
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    refine ⟨i, ?_⟩
    cases b
    · rfl
    · exact Set.pair_comm _ _
  · rintro ⟨i, rfl⟩
    exact ⟨(i, false), rfl⟩

/-- The valency at a vertex of a graph with finitely many edge directions, from the cardinality
of a finite set. -/
theorem valency_eq_of_card {V E : Type*} [Fintype E] [DecidableEq V] (tail : E → V) (v : V) {n : ℕ}
    (h : (Finset.univ.filter fun e => tail e = v).card = n) : valency tail v = n := by
  rw [valency, ← h, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext e
  simp

/-! ### The empty graph -/

/-- The empty graph: no vertices and no edge directions. -/
def empty (hν : Function.Involutive ν) : AbstractLabeledGraph.{u, v} Λ ν :=
  ofEdges hν (V := PEmpty) (ι := PEmpty) PEmpty.elim PEmpty.elim PEmpty.elim ∅ fun _ h => h.elim

/-- The empty graph has no vertices, no edge directions and no edges. -/
theorem edgeSet_empty (hν : Function.Involutive ν) :
    IsEmpty (empty.{u, v} hν).V ∧ IsEmpty (empty.{u, v} hν).E ∧ (empty.{u, v} hν).edgeSet = ∅ :=
  ⟨inferInstanceAs (IsEmpty PEmpty), inferInstanceAs (IsEmpty (PEmpty × Bool)),
    (edgeSet_ofEdges _ _ _ _ _ _).trans
      (Set.range_eq_empty_iff.2 (inferInstanceAs (IsEmpty PEmpty)))⟩

/-! ### Isolated vertices -/

/-- The graph without edges on the vertex set `ι`: a family of isolated vertices, none of them
external. -/
def points (hν : Function.Involutive ν) (ι : Type v) : AbstractLabeledGraph.{u, v} Λ ν :=
  ofEdges hν (V := ι) (ι := PEmpty) PEmpty.elim PEmpty.elim PEmpty.elim ∅ fun _ h => h.elim

/-- Every vertex of `points` is isolated: it has valency zero, and the graph has no edge. -/
theorem valency_points (hν : Function.Involutive ν) (ι : Type v) :
    (∀ w, valency (points.{u, v} (ν := ν) hν ι).tail w = 0) ∧
      (points.{u, v} (ν := ν) hν ι).edgeSet = ∅ :=
  ⟨fun _ => Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem fun e _ => e.1.elim),
    (edgeSet_ofEdges _ _ _ _ _ _).trans
      (Set.range_eq_empty_iff.2 (inferInstanceAs (IsEmpty PEmpty)))⟩

/-- An isolated external vertex is not admitted: in no labeled graph is an external vertex the
tail of no edge direction. -/
theorem not_exists_mem_ext_forall_tail_ne :
    ¬ ∃ (Γ : AbstractLabeledGraph.{u, v} Λ ν) (w : Γ.V), w ∈ Γ.ext ∧ ∀ e, Γ.tail e ≠ w :=
  fun ⟨Γ, _, hw, hne⟩ => notMem_ext_of_forall_tail_ne Γ hne hw

/-! ### A partially directed graph -/

/-- A single directed edge from the vertex `false` to the vertex `true`, as a partially directed
graph: the labels are the signs, exchanged by negation, and the direction of the edge is the one
labelled `1`. Both vertices are external. -/
def arrow : AbstractLabeledGraph.{0, 0} SignType Neg.neg :=
  ofEdges neg_involutive (V := Bool) (ι := Unit) (fun _ => false) (fun _ => true) (fun _ => 1)
    Set.univ fun v _ => valency_eq_of_card _ v (n := 1) (by revert v; decide)

/-- The direction labelled `1` of `arrow` runs from `false` to `true`, and the opposite direction
is labelled `-1`. -/
theorem head_arrow :
    arrow.tail ((), false) = false ∧ arrow.head ((), false) = true ∧
      arrow.label ((), false) = 1 ∧ arrow.label ((), true) = -1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The graph `arrow` has one edge. -/
theorem edgeSet_arrow : arrow.edgeSet = {{((), false), ((), true)}} :=
  (edgeSet_ofEdges _ _ _ _ _ _).trans Set.range_unique

/-- Both vertices of `arrow` are external, and each has valency one. -/
theorem ext_arrow : arrow.ext = Set.univ ∧ ∀ w, valency arrow.tail w = 1 :=
  ⟨rfl, fun (w : Bool) => valency_eq_of_card (endTail (fun _ : Unit => false) fun _ => true) w
    (n := 1) (by revert w; decide)⟩

/-! ### Graphs with two labels fixed by the label involution -/

/-- One vertex with two loops, both carrying the first of two labels. -/
def bouquet : AbstractLabeledGraph.{0, 0} (Fin 2) id :=
  ofEdges (fun _ => rfl) (V := Unit) (ι := Fin 2) (fun _ => ()) (fun _ => ()) (fun _ => 0) ∅
    fun _ h => h.elim

/-- The graph `bouquet` has one vertex, of valency `4`: a loop counts twice. -/
theorem valency_bouquet : Nat.card bouquet.V = 1 ∧ valency bouquet.tail () = 4 :=
  ⟨Nat.card_unique (α := Unit),
    valency_eq_of_card (endTail (fun _ : Fin 2 => ()) fun _ => ()) () (n := 4) (by decide)⟩

/-- Two vertices joined by three edges, two carrying the first label and one the second. -/
def theta : AbstractLabeledGraph.{0, 0} (Fin 2) id :=
  ofEdges (fun _ => rfl) (V := Bool) (ι := Fin 3) (fun _ => false) (fun _ => true) ![0, 0, 1] ∅
    fun _ h => h.elim

/-- The graph `theta` has two vertices, each of valency `3`, and none is external. -/
theorem valency_theta :
    Nat.card theta.V = 2 ∧ (∀ v, valency theta.tail v = 3) ∧ theta.ext = ∅ :=
  ⟨(Nat.card_eq_fintype_card (α := Bool)).trans Fintype.card_bool,
    fun (v : Bool) => valency_eq_of_card (endTail (fun _ : Fin 3 => false) fun _ => true) v
      (n := 3) (by revert v; decide), rfl⟩

/-- Three vertices on a circle, consecutive ones joined by two edges. -/
def doubledTriangle : AbstractLabeledGraph.{0, 0} (Fin 2) id :=
  ofEdges (fun _ => rfl) (V := Fin 3) (ι := Fin 3 × Fin 2) (fun i => i.1) (fun i => i.1 + 1)
    (fun _ => 0) ∅ fun _ h => h.elim

/-- The graph `doubledTriangle` has three vertices, each of valency `4`. -/
theorem valency_doubledTriangle :
    Nat.card doubledTriangle.V = 3 ∧ ∀ v, valency doubledTriangle.tail v = 4 :=
  ⟨(Nat.card_eq_fintype_card (α := Fin 3)).trans (Fintype.card_fin 3),
    fun (v : Fin 3) => valency_eq_of_card (endTail (fun i : Fin 3 × Fin 2 => i.1) fun i => i.1 + 1)
      v (n := 4) (by revert v; decide)⟩

/-- In a graph whose label involution is the identity, the two directions of an edge carry the
same label. -/
theorem label_rev_of_id (Γ : AbstractLabeledGraph.{u, v} Λ id) (e : Γ.E) :
    Γ.label (Γ.rev e) = Γ.label e :=
  Γ.label_rev e

/-! ### Unoriented graphs with external vertices -/

/-- The star with leaves indexed by `ι`: a centre `none` joined by one edge to each leaf `some i`.
There is a single label, so the graph is unoriented, and the leaves are external. -/
def star (ι : Type) : AbstractLabeledGraph.{0, 0} Unit id :=
  ofEdges (fun _ => rfl) (V := Option ι) (ι := ι) some (fun _ => none) (fun _ => ())
    (Set.range some) (by
      rintro _ ⟨i, rfl⟩
      refine Set.encard_eq_one.2 ⟨(i, false), Set.ext fun e => ?_⟩
      obtain ⟨j, b⟩ := e
      cases b
      · exact ⟨fun h => Prod.ext (Option.some.inj h) rfl, fun h => congrArg some (Prod.mk.inj h).1⟩
      · exact ⟨fun h => absurd h (Option.some_ne_none i).symm,
          fun h => absurd (Prod.mk.inj h).2 (by decide)⟩)

/-- The external vertices of the star are its leaves, numbered by `ι`, and the centre is its only
other vertex. -/
theorem ext_star (ι : Type) : (star ι).ext = Set.range some ∧ (star ι).extᶜ = {none} := by
  refine ⟨rfl, ?_⟩
  ext v
  cases v with
  | none => exact ⟨fun _ => rfl, fun _ h => h.elim fun _ hi => Option.some_ne_none _ hi⟩
  | some i => exact ⟨fun h => absurd ⟨i, rfl⟩ h, fun h => absurd h (Option.some_ne_none i)⟩

/-- The star with `n` leaves has `n` external vertices, numbered from `0` to `n - 1`. -/
theorem nonempty_equiv_ext_star (n : ℕ) : Nonempty (Fin n ≃ (star (Fin n)).ext) :=
  ⟨Equiv.ofInjective some (Option.some_injective _)⟩

/-- The valency of the centre of the star is the number of leaves. -/
theorem valency_star_none (ι : Type) : valency (star ι).tail none = ENat.card ι := by
  have h : {e : ι × Bool | endTail some (fun _ => none) e = none} =
      Set.range fun i => (i, true) := by
    ext ⟨j, b⟩
    cases b
    · exact ⟨fun h => absurd h (Option.some_ne_none j),
        fun ⟨_, h⟩ => absurd (Prod.mk.inj h).2 (by simp)⟩
    · exact ⟨fun _ => ⟨j, rfl⟩, fun _ => rfl⟩
  have hinj : Function.Injective fun i : ι => (i, true) := fun i j hij => (Prod.mk.inj hij).1
  show {e : ι × Bool | endTail some (fun _ => none) e = none}.encard = ENat.card ι
  rw [h, ← Set.image_univ, hinj.encard_image, Set.encard_univ]

/-- The centre of the star with three leaves has valency `3`. -/
theorem valency_star_three : valency (star (Fin 3)).tail none = 3 := by
  rw [valency_star_none, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rfl

/-- The centre of the star with at least two leaves is not external, and neither is the centre
of the star without leaves, which is an isolated vertex. -/
theorem none_notMem_ext_star (ι : Type) : none ∉ (star ι).ext := fun ⟨_, hi⟩ =>
  Option.some_ne_none _ hi

/-- The star with one leaf is an edge with one external end: its centre has valency one and is
not external, so the external vertices need not be all the vertices of valency one. -/
theorem valency_star_unit :
    valency (star Unit).tail none = 1 ∧ none ∉ (star Unit).ext := by
  refine ⟨?_, none_notMem_ext_star Unit⟩
  rw [valency_star_none, ENat.card_eq_coe_fintype_card, Fintype.card_unit]
  rfl

/-- The sets of vertices and of edge directions may be infinite: the centre of the star with
leaves indexed by the natural numbers has infinite valency. -/
theorem valency_star_nat : valency (star ℕ).tail none = ⊤ := by
  rw [valency_star_none, ENat.card_eq_top_of_infinite]

/-! ### Graphs labeled by representations -/

section Representations

variable {k G : Type} [Field k] [Group G]

/-- The one-dimensional representation of the group `G` with character `χ`: an element `g` acts
on the line `k` as the multiplication by `χ g`. -/
def lineRep (χ : G →* kˣ) : Representation k G k :=
  ((algebraMap k (Module.End k k)).toMonoidHom.comp (Units.coeHom k)).comp χ

/-- The dual of the representation with character `χ` is the representation with character
`χ⁻¹`: on a linear form of the line, `g` acts as the multiplication by `χ⁻¹ g`. -/
theorem dual_lineRep (χ : G →* kˣ) (g : G) (f : Module.Dual k k) :
    (lineRep χ).dual g f = ((χ⁻¹ g : kˣ) : k) • f := by
  refine LinearMap.ext fun x => ?_
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    LinearMap.smul_apply]
  show f (((χ g⁻¹ : kˣ) : k) • x) = ((χ⁻¹ g : kˣ) : k) • f x
  rw [map_smul, map_inv, MonoidHom.inv_apply]

/-- In a graph whose edge directions are labeled by the characters of a group, exchanged by the
inverse, the opposite direction of an edge is labeled by the dual representation: the dual of
the representation of the label of `e` is the representation of the label of `rev e`. -/
theorem dual_lineRep_label (Γ : AbstractLabeledGraph.{0, v} (G →* kˣ) Inv.inv) (e : Γ.E) (g : G)
    (f : Module.Dual k k) :
    (lineRep (Γ.label e)).dual g f = ((Γ.label (Γ.rev e) g : kˣ) : k) • f := by
  rw [Γ.label_rev, dual_lineRep]

/-- Passing to the inverse character, that is to the dual representation, is an involution. -/
theorem involutive_inv_character :
    Function.Involutive (Inv.inv : (G →* kˣ) → (G →* kˣ)) := fun χ =>
  inv_inv χ

/-- An edge from the vertex `false` to the vertex `true` whose direction is labeled by the
representation with character `χ`, and the opposite direction by its dual. -/
def repEdge (χ : G →* kˣ) : AbstractLabeledGraph.{0, 0} (G →* kˣ) Inv.inv :=
  ofEdges involutive_inv_character (V := Bool) (ι := Unit) (fun _ => false) (fun _ => true)
    (fun _ => χ) Set.univ fun v _ => valency_eq_of_card _ v (n := 1) (by revert v; decide)

/-- The two directions of `repEdge χ` carry the characters `χ` and `χ⁻¹`. -/
theorem label_repEdge (χ : G →* kˣ) :
    (repEdge χ).label ((), false) = χ ∧ (repEdge χ).label ((), true) = χ⁻¹ :=
  ⟨rfl, rfl⟩

end Representations

end AbstractLabeledGraph.Sanity
