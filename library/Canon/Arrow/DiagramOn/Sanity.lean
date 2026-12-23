import Canon.Arrow.DiagramOn
import Canon.Lemmas.WKnot.ArrowDiagram
import Mathlib.Tactic

/-!
# Tests for arrow diagrams on a skeleton

The skeleta of the tests are given by a list of oriented edges between numbered vertices and
a number of circles: the long line, two strands, a closed edge at a vertex, three edges
between two vertices, one circle. On these, arrow diagrams given by words are compared: the
direction of an arrow, the edge on which an end lies, the order of the ends along an edge and
the cyclic order along a circle are seen, the numbering of the arrows and the starting point
on a circle are not. The arrow diagrams on the long line are the arrow diagrams
`WKnot.ArrowDiagram`.
-/

namespace Arrow.Sanity

open Arrow

universe u v w

variable {V : Type u} [Quiver.{v} V] {C : Type w}

/-! ### The classes of numbered diagrams -/

/-- Two numbered diagrams give the same arrow diagram exactly when they differ by a
renumbering of the arrows and the starting points on the circles. -/
theorem mk_eq_mk_iff {n : ℕ} (D D' : Numbered V C n) :
    (DiagramOn.mk D : DiagramOn V C) = DiagramOn.mk D' ↔ D.Equivalent D' := by
  constructor
  · intro h
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj h).2)
  · intro h
    exact congrArg (Sigma.mk n) (Quotient.sound h)

/-- Every arrow diagram has a numbering of its arrows. -/
theorem exists_eq_mk (D : DiagramOn V C) : ∃ (n : ℕ) (N : Numbered V C n), D = DiagramOn.mk N := by
  obtain ⟨n, q⟩ := D
  induction q using Quotient.inductionOn with
  | _ N => exact ⟨n, N, rfl⟩

/-- The degree of the diagram of a diagram with `n` numbered arrows is `n`. -/
theorem degree_mk {n : ℕ} (D : Numbered V C n) : (DiagramOn.mk D : DiagramOn V C).degree = n :=
  rfl

/-- Diagrams with different numbers of arrows are different. -/
theorem mk_ne_mk_of_ne {n m : ℕ} (D : Numbered V C n) (D' : Numbered V C m) (h : n ≠ m) :
    (DiagramOn.mk D : DiagramOn V C) ≠ DiagramOn.mk D' :=
  fun e => h (congrArg DiagramOn.degree e)

/-- The number of arrow ends of a diagram on an edge or a circle of the skeleton. -/
def endCount (D : DiagramOn V C) (e : Quiver.Total V ⊕ C) : ℕ :=
  Quotient.liftOn D.2 (fun N => (N.1 e).length) (by
    rintro N N' ⟨σ, h1, h2⟩
    cases e with
    | inl e => simp [h1 e]
    | inr c =>
      obtain ⟨k, hk⟩ := h2 c
      simp [hk])

theorem endCount_mk {n : ℕ} (N : Numbered V C n) (e : Quiver.Total V ⊕ C) :
    endCount (DiagramOn.mk N) e = (N.1 e).length :=
  rfl

/-- Every arrow has two ends: on a finite skeleton the number of arrow ends of a diagram is
twice its degree. -/
theorem sum_endCount [Fintype (Quiver.Total V ⊕ C)] (D : DiagramOn V C) :
    ∑ e, endCount D e = 2 * D.degree := by
  classical
  obtain ⟨n, N, rfl⟩ := exists_eq_mk D
  simp only [endCount_mk, degree_mk]
  have hcard : ∀ e, (N.1 e).length = (N.1 e).toFinset.card := fun e =>
    (List.toFinset_card_of_nodup (N.2.1 e)).symm
  have hdisj : ∀ e ∈ (Finset.univ : Finset (Quiver.Total V ⊕ C)), ∀ e' ∈ Finset.univ, e ≠ e' →
      Disjoint (N.1 e).toFinset (N.1 e').toFinset := by
    intro e _ e' _ hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [List.mem_toFinset] at hx hx'
    exact hne ((N.2.2 x).unique hx hx')
  have hunion : Finset.univ.biUnion (fun e => (N.1 e).toFinset) =
      (Finset.univ : Finset (Fin n ⊕ Fin n)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset, iff_true]
    exact (N.2.2 x).exists
  simp_rw [hcard]
  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  ring

/-! ### Skeleta given by a list of edges and a number of circles -/

/-- The skeleton graph with the natural numbers as vertices and the oriented edges listed in
`es`: the edge number `i` runs from the vertex `es[i].1` to the vertex `es[i].2`. The
vertices that no edge meets play no role. The long line is `Graph [(0, 1)]`, two strands
are `Graph [(0, 1), (2, 3)]`. -/
def Graph (_es : List (ℕ × ℕ)) : Type :=
  ℕ

instance Graph.quiver (es : List (ℕ × ℕ)) : Quiver (Graph es) :=
  ⟨fun a b => {i : Fin es.length // es[i] = (a, b)}⟩

/-- The number of an edge of the graph. -/
def Graph.index {es : List (ℕ × ℕ)} (e : Quiver.Total (Graph es)) : Fin es.length :=
  e.hom.1

/-- The edge of the graph with a given number. -/
def Graph.edge (es : List (ℕ × ℕ)) (i : Fin es.length) : Quiver.Total (Graph es) :=
  ⟨(es[i]).1, (es[i]).2, ⟨i, rfl⟩⟩

theorem Graph.edge_index {es : List (ℕ × ℕ)} (e : Quiver.Total (Graph es)) :
    Graph.edge es (Graph.index e) = e := by
  obtain ⟨a, b, i, h⟩ := e
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  rfl

theorem Graph.index_edge (es : List (ℕ × ℕ)) (i : Fin es.length) :
    Graph.index (Graph.edge es i) = i :=
  rfl

/-- The edges of the graph and `c` circles, by their numbers. -/
def Graph.place (es : List (ℕ × ℕ)) (c : ℕ) :
    Quiver.Total (Graph es) ⊕ Fin c ≃ Fin es.length ⊕ Fin c :=
  Equiv.sumCongr ⟨Graph.index, Graph.edge es, Graph.edge_index, Graph.index_edge es⟩
    (Equiv.refl _)

instance Graph.fintypePlace (es : List (ℕ × ℕ)) (c : ℕ) :
    Fintype (Quiver.Total (Graph es) ⊕ Fin c) :=
  Fintype.ofEquiv _ (Graph.place es c).symm

/-- The words of arrow ends given by two lists of words: the word number `i` of `ws` along
the edge number `i` and the word number `j` of `cs` along the circle number `j`. -/
def wordsOf {n : ℕ} (ws cs : List (List (Fin n ⊕ Fin n))) (k c : ℕ) :
    Fin k ⊕ Fin c → List (Fin n ⊕ Fin n) :=
  Sum.elim (fun i => ws.getD i []) (fun j => cs.getD j [])

instance decidableIsEndWording {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (word : E → List (Fin n ⊕ Fin n)) : Decidable (IsEndWording word) :=
  haveI : ∀ (x : Fin n ⊕ Fin n) (l : List (Fin n ⊕ Fin n)), Decidable (x ∈ l) := fun x l =>
    @List.instDecidableMemOfLawfulBEq _ instBEqOfDecidableEq instLawfulBEq x l
  inferInstanceAs
    (Decidable ((∀ e, (word e).Nodup) ∧ ∀ x, ∃ e, x ∈ word e ∧ ∀ y, x ∈ word y → y = e))

theorem isEndWording_comp_equiv {E E' : Type*} {n : ℕ} (f : E ≃ E')
    {word : E' → List (Fin n ⊕ Fin n)} (h : IsEndWording word) :
    IsEndWording (fun e => word (f e)) := by
  refine ⟨fun e => h.1 (f e), fun x => ?_⟩
  obtain ⟨e, he, huniq⟩ := h.2 x
  refine ⟨f.symm e, by simpa using he, fun y hy => ?_⟩
  rw [← huniq (f y) hy, Equiv.symm_apply_apply]

/-- The diagram with `n` numbered arrows on the skeleton with the edges `es` and `c` circles
that has the words `ws` along the edges and the words `cs` along the circles. -/
def numbered (es : List (ℕ × ℕ)) (c n : ℕ) (ws cs : List (List (Fin n ⊕ Fin n)))
    (h : IsEndWording (wordsOf ws cs es.length c)) : Numbered (Graph es) (Fin c) n :=
  ⟨fun x => wordsOf ws cs es.length c (Graph.place es c x),
    isEndWording_comp_equiv (Graph.place es c) h⟩

/-- The arrow diagram with `n` arrows on the skeleton with the edges `es` and `c` circles
that has the words `ws` along the edges and the words `cs` along the circles. -/
def diagram (es : List (ℕ × ℕ)) (c n : ℕ) (ws cs : List (List (Fin n ⊕ Fin n)))
    (h : IsEndWording (wordsOf ws cs es.length c) := by decide) : DiagramOn (Graph es) (Fin c) :=
  DiagramOn.mk (numbered es c n ws cs h)

/-- Two arrow diagrams given by words are equal exactly when some renumbering of the arrows
carries the words along the edges of the first to those of the second, and the words along
the circles of the first to rotations of those of the second. -/
theorem diagram_eq_diagram_iff (es : List (ℕ × ℕ)) (c n : ℕ)
    (ws cs ws' cs' : List (List (Fin n ⊕ Fin n))) (h : IsEndWording (wordsOf ws cs es.length c))
    (h' : IsEndWording (wordsOf ws' cs' es.length c)) :
    diagram es c n ws cs h = diagram es c n ws' cs' h' ↔
      ∃ σ : Equiv.Perm (Fin n),
        (∀ i : Fin es.length, ws'.getD i [] = (ws.getD i []).map (Sum.map σ σ)) ∧
        ∀ j : Fin c, (cs.getD j []).map (Sum.map σ σ) ~r cs'.getD j [] := by
  unfold diagram
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨σ, h1, h2⟩
    refine ⟨σ, fun i => ?_, fun j => ?_⟩
    · exact h1 (Graph.edge es i)
    · obtain ⟨k, hk⟩ := h2 j
      exact ⟨k, hk.symm⟩
  · rintro ⟨σ, h1, h2⟩
    refine ⟨σ, fun e => ?_, fun j => ?_⟩
    · exact h1 (Graph.index e)
    · obtain ⟨k, hk⟩ := h2 j
      exact ⟨k, hk.symm⟩

/-- Arrow diagrams given by words with different numbers of arrows are different. -/
theorem diagram_ne_diagram_of_ne (es : List (ℕ × ℕ)) (c : ℕ) {n m : ℕ} (hnm : n ≠ m)
    (ws cs : List (List (Fin n ⊕ Fin n))) (ws' cs' : List (List (Fin m ⊕ Fin m)))
    (h : IsEndWording (wordsOf ws cs es.length c))
    (h' : IsEndWording (wordsOf ws' cs' es.length c)) :
    diagram es c n ws cs h ≠ diagram es c m ws' cs' h' :=
  mk_ne_mk_of_ne _ _ hnm

/-! ### The long line -/

/-- On the long line, the arrow that points forward and the arrow that points backward are
different diagrams. -/
theorem line_forward_ne_backward :
    diagram [(0, 1)] 0 1 [[Sum.inl 0, Sum.inr 0]] [] ≠
      diagram [(0, 1)] 0 1 [[Sum.inr 0, Sum.inl 0]] [] := by
  rw [Ne, diagram_eq_diagram_iff]
  decide

/-- The numbering of the arrows is not seen: two parallel arrows on the long line, numbered in
the two possible ways, are one diagram. -/
theorem line_renumber :
    diagram [(0, 1)] 0 2 [[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]] [] =
      diagram [(0, 1)] 0 2 [[Sum.inl 1, Sum.inl 0, Sum.inr 1, Sum.inr 0]] [] := by
  rw [diagram_eq_diagram_iff]
  decide

/-- The order of the ends along an edge is seen: on the long line two arrows whose heads
follow their tails in the same order differ from two arrows whose heads come in the opposite
order. -/
theorem line_order :
    diagram [(0, 1)] 0 2 [[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]] [] ≠
      diagram [(0, 1)] 0 2 [[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]] [] := by
  rw [Ne, diagram_eq_diagram_iff]
  decide

/-- The empty diagram and the diagram with one arrow on the long line are different. -/
theorem line_empty_ne_arrow :
    diagram [(0, 1)] 0 0 [[]] [] ≠ diagram [(0, 1)] 0 1 [[Sum.inl 0, Sum.inr 0]] [] :=
  diagram_ne_diagram_of_ne _ _ (by decide) _ _ _ _ _ _

/-- The degree is the number of arrows: `0` for the empty diagram and `2` for a diagram with
two arrows on the long line. -/
theorem line_degree :
    (diagram [(0, 1)] 0 0 [[]] []).degree = 0 ∧
      (diagram [(0, 1)] 0 2 [[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]] []).degree = 2 :=
  ⟨rfl, rfl⟩

/-- On the long line the number of arrow ends is twice the number of arrows: no arrow
diagram has an odd number of ends. -/
theorem line_endCount (D : DiagramOn (Graph [(0, 1)]) (Fin 0)) :
    endCount D (Sum.inl (Graph.edge [(0, 1)] 0)) = 2 * D.degree := by
  rw [← sum_endCount D, ← Equiv.sum_comp (Graph.place [(0, 1)] 0).symm]
  rfl

/-! ### The circle, and a closed edge at a vertex -/

/-- On a circle there is no starting point: the two words of one arrow give one diagram. -/
theorem circle_forward_eq_backward :
    diagram [] 1 1 [] [[Sum.inl 0, Sum.inr 0]] = diagram [] 1 1 [] [[Sum.inr 0, Sum.inl 0]] := by
  rw [diagram_eq_diagram_iff]
  decide

/-- A closed edge from a vertex to itself is not a circle: the vertex is fixed, and the arrow
that points forward differs from the arrow that points backward. -/
theorem loop_forward_ne_backward :
    diagram [(0, 0)] 0 1 [[Sum.inl 0, Sum.inr 0]] [] ≠
      diagram [(0, 0)] 0 1 [[Sum.inr 0, Sum.inl 0]] [] := by
  rw [Ne, diagram_eq_diagram_iff]
  decide

/-- Two arrows that cross on a circle: the four words that begin at the four ends give one
diagram, up to the numbering of the arrows. -/
theorem circle_crossing :
    diagram [] 1 2 [] [[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]] =
        diagram [] 1 2 [] [[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]] ∧
      diagram [] 1 2 [] [[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]] =
        diagram [] 1 2 [] [[Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]] := by
  rw [diagram_eq_diagram_iff, diagram_eq_diagram_iff]
  decide

/-- Two arrows on a circle that do not cross: both along the circle, both against it, and
one each are three different diagrams, and all differ from the two crossing arrows. The
direction of the circle is seen. -/
theorem circle_parallel :
    diagram [] 1 2 [] [[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]] ≠
        diagram [] 1 2 [] [[Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1]] ∧
      diagram [] 1 2 [] [[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]] ≠
        diagram [] 1 2 [] [[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]] ∧
      diagram [] 1 2 [] [[Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1]] ≠
        diagram [] 1 2 [] [[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]] ∧
      diagram [] 1 2 [] [[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]] ≠
        diagram [] 1 2 [] [[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]] := by
  simp only [Ne, diagram_eq_diagram_iff]
  decide

/-! ### Several edges -/

/-- The edges are labelled: on two strands, the arrow from the first strand to the second
differs from the arrow from the second to the first, and from an arrow on the first strand. -/
theorem strands_direction :
    diagram [(0, 1), (2, 3)] 0 1 [[Sum.inl 0], [Sum.inr 0]] [] ≠
        diagram [(0, 1), (2, 3)] 0 1 [[Sum.inr 0], [Sum.inl 0]] [] ∧
      diagram [(0, 1), (2, 3)] 0 1 [[Sum.inl 0], [Sum.inr 0]] [] ≠
        diagram [(0, 1), (2, 3)] 0 1 [[Sum.inl 0, Sum.inr 0], []] [] := by
  simp only [Ne, diagram_eq_diagram_iff]
  decide

/-- An arrow keeps its two ends together: two parallel arrows from the first strand to the
second differ from two such arrows that cross, although each strand carries the same ends up
to a numbering of its own. -/
theorem strands_parallel_ne_crossing :
    diagram [(0, 1), (2, 3)] 0 2 [[Sum.inl 0, Sum.inl 1], [Sum.inr 0, Sum.inr 1]] [] ≠
      diagram [(0, 1), (2, 3)] 0 2 [[Sum.inl 0, Sum.inl 1], [Sum.inr 1, Sum.inr 0]] [] := by
  rw [Ne, diagram_eq_diagram_iff]
  decide

/-- On two strands the number of arrow ends is twice the number of arrows. -/
theorem strands_endCount (D : DiagramOn (Graph [(0, 1), (2, 3)]) (Fin 0)) :
    endCount D (Sum.inl (Graph.edge [(0, 1), (2, 3)] 0)) +
      endCount D (Sum.inl (Graph.edge [(0, 1), (2, 3)] 1)) = 2 * D.degree := by
  rw [← sum_endCount D, ← Equiv.sum_comp (Graph.place [(0, 1), (2, 3)] 0).symm]
  rfl

/-- A skeleton with vertices: on three edges from one vertex to another, the arrow from the
first edge to the second differs from the arrow from the first edge to the third. -/
theorem theta_edges :
    diagram [(0, 1), (0, 1), (0, 1)] 0 1 [[Sum.inl 0], [Sum.inr 0], []] [] ≠
      diagram [(0, 1), (0, 1), (0, 1)] 0 1 [[Sum.inl 0], [], [Sum.inr 0]] [] := by
  rw [Ne, diagram_eq_diagram_iff]
  decide

/-- A strand and a circle: the arrow from the strand to the circle differs from the arrow
from the circle to the strand, and two arrows from the strand to the circle are one diagram
in whichever order their heads are written. -/
theorem strand_circle :
    diagram [(0, 1)] 1 1 [[Sum.inl 0]] [[Sum.inr 0]] ≠
        diagram [(0, 1)] 1 1 [[Sum.inr 0]] [[Sum.inl 0]] ∧
      diagram [(0, 1)] 1 2 [[Sum.inl 0, Sum.inl 1]] [[Sum.inr 0, Sum.inr 1]] =
        diagram [(0, 1)] 1 2 [[Sum.inl 0, Sum.inl 1]] [[Sum.inr 1, Sum.inr 0]] := by
  simp only [Ne, diagram_eq_diagram_iff]
  decide

/-! ### The long line: the arrow diagrams of `WKnot.ArrowDiagram` -/

/-- The long line has one edge and no circle. -/
theorem line_eq_edge (x : Quiver.Total (Graph [(0, 1)]) ⊕ Fin 0) :
    x = Sum.inl (Graph.edge [(0, 1)] 0) := by
  have h : ∀ p q : Fin [(0, 1)].length ⊕ Fin 0, p = q := by decide
  exact (Graph.place [(0, 1)] 0).injective (h _ _)

/-- The word of a diagram with numbered arrows on the long line. -/
def lineWord {n : ℕ} (N : Numbered (Graph [(0, 1)]) (Fin 0) n) : List (Fin n ⊕ Fin n) :=
  N.1 (Sum.inl (Graph.edge [(0, 1)] 0))

theorem mem_lineWord {n : ℕ} (N : Numbered (Graph [(0, 1)]) (Fin 0) n) (x : Fin n ⊕ Fin n) :
    x ∈ lineWord N := by
  obtain ⟨e, he, -⟩ := N.2.2 x
  rwa [line_eq_edge e] at he

theorem nodup_tails_lineWord {n : ℕ} (N : Numbered (Graph [(0, 1)]) (Fin 0) n) :
    (WKnot.tails (lineWord N)).Nodup := by
  refine List.Nodup.filterMap (fun a a' b hb hb' => ?_) (N.2.1 _)
  rw [Option.mem_def, Sum.getLeft?_eq_some_iff] at hb hb'
  rw [hb, hb']

theorem nodup_heads_lineWord {n : ℕ} (N : Numbered (Graph [(0, 1)]) (Fin 0) n) :
    (WKnot.heads (lineWord N)).Nodup := by
  refine List.Nodup.filterMap (fun a a' b hb hb' => ?_) (N.2.1 _)
  rw [Option.mem_def, Sum.getRight?_eq_some_iff] at hb hb'
  rw [hb, hb']

theorem valid_lineWord {n : ℕ} (N : Numbered (Graph [(0, 1)]) (Fin 0) n) :
    WKnot.Valid (lineWord N) :=
  ⟨nodup_tails_lineWord N,
    (List.perm_ext_iff_of_nodup (nodup_heads_lineWord N) (nodup_tails_lineWord N)).2 fun a => by
      simp [mem_lineWord]⟩

theorem length_tails_lineWord {n : ℕ} (N : Numbered (Graph [(0, 1)]) (Fin 0) n) :
    (WKnot.tails (lineWord N)).length = n := by
  rw [← List.toFinset_card_of_nodup (nodup_tails_lineWord N)]
  have h : (WKnot.tails (lineWord N)).toFinset = Finset.univ := by
    ext a
    simp [mem_lineWord]
  rw [h, Finset.card_univ, Fintype.card_fin]

/-- The arrow diagram on a long line, in the sense of `WKnot.ArrowDiagram`, that an arrow
diagram on the skeleton with one edge between two vertices gives: the word along the edge,
with the arrows numbered in the order of their tails. -/
def toLongLine (D : DiagramOn (Graph [(0, 1)]) (Fin 0)) : WKnot.ArrowDiagram :=
  Quotient.liftOn D.2 (fun N => WKnot.ArrowDiagram.ofWord (lineWord N)) (by
    rintro N N' ⟨σ, h1, -⟩
    rw [lineWord, lineWord, h1, WKnot.ArrowDiagram.ofWord_map σ _ σ.injective.injOn])

theorem toLongLine_mk {n : ℕ} (N : Numbered (Graph [(0, 1)]) (Fin 0) n) :
    toLongLine (DiagramOn.mk N) = WKnot.ArrowDiagram.ofWord (lineWord N) :=
  rfl

/-- The two notions of degree agree. -/
theorem degree_toLongLine (D : DiagramOn (Graph [(0, 1)]) (Fin 0)) :
    (toLongLine D).degree = D.degree := by
  obtain ⟨n, N, rfl⟩ := exists_eq_mk D
  rw [toLongLine_mk, WKnot.ArrowDiagram.degree_ofWord (valid_lineWord N), length_tails_lineWord,
    degree_mk]

/-- Two diagrams with numbered arrows on the long line whose words have the same renumbering
by the order of the tails differ by a renumbering of the arrows. -/
theorem equivalent_of_renumber_eq {n : ℕ} (N N' : Numbered (Graph [(0, 1)]) (Fin 0) n)
    (h : WKnot.renumber (lineWord N) = WKnot.renumber (lineWord N')) : N.Equivalent N' := by
  have ht := nodup_tails_lineWord N
  have ht' := nodup_tails_lineWord N'
  have hall : ∀ a : Fin n, a ∈ WKnot.tails (lineWord N) := fun a => by simp [mem_lineWord]
  have hall' : ∀ a : Fin n, a ∈ WKnot.tails (lineWord N') := fun a => by simp [mem_lineWord]
  have hlen : (WKnot.tails (lineWord N)).length = (WKnot.tails (lineWord N')).length := by
    rw [length_tails_lineWord, length_tails_lineWord]
  let σ : Equiv.Perm (Fin n) :=
    (ht.getEquivOfForallMemList _ hall).symm.trans
      ((finCongr hlen).trans (ht'.getEquivOfForallMemList _ hall'))
  have key : ∀ a : Fin n,
      (WKnot.tails (lineWord N')).idxOf (σ a) = (WKnot.tails (lineWord N)).idxOf a := by
    intro a
    change (WKnot.tails (lineWord N')).idxOf ((WKnot.tails (lineWord N')).get _) = _
    rw [List.get_eq_getElem, ht'.idxOf_getElem]
    rfl
  have hinj : Function.Injective
      (Sum.map (fun a : Fin n => (WKnot.tails (lineWord N')).idxOf a)
        (fun a : Fin n => (WKnot.tails (lineWord N')).idxOf a)) := by
    have hi : Function.Injective fun a : Fin n => (WKnot.tails (lineWord N')).idxOf a :=
      fun a b hab => (List.idxOf_inj (hall' a)).1 hab
    exact Sum.map_injective.2 ⟨hi, hi⟩
  have hmap : ((lineWord N).map (Sum.map σ σ)).map
      (Sum.map (fun a : Fin n => (WKnot.tails (lineWord N')).idxOf a)
        (fun a : Fin n => (WKnot.tails (lineWord N')).idxOf a)) =
      (lineWord N').map
        (Sum.map (fun a : Fin n => (WKnot.tails (lineWord N')).idxOf a)
          (fun a : Fin n => (WKnot.tails (lineWord N')).idxOf a)) := by
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left ?_) h
    rintro (a | a) - <;> simp [key]
  have hword : lineWord N' = (lineWord N).map (Sum.map σ σ) :=
    (List.map_injective_iff.2 hinj hmap).symm
  refine ⟨σ, fun e => ?_, fun c => c.elim0⟩
  have he : (Sum.inl e : Quiver.Total (Graph [(0, 1)]) ⊕ Fin 0) =
      Sum.inl (Graph.edge [(0, 1)] 0) := line_eq_edge _
  rw [he]
  exact hword

/-- Different arrow diagrams on the skeleton with one edge give different arrow diagrams on
the long line. -/
theorem toLongLine_injective : Function.Injective toLongLine := by
  intro D D' h
  have hdeg : D.degree = D'.degree := by rw [← degree_toLongLine, ← degree_toLongLine, h]
  obtain ⟨n, N, rfl⟩ := exists_eq_mk D
  obtain ⟨m, N', rfl⟩ := exists_eq_mk D'
  rw [degree_mk, degree_mk] at hdeg
  subst hdeg
  rw [mk_eq_mk_iff]
  apply equivalent_of_renumber_eq
  rw [toLongLine_mk, toLongLine_mk] at h
  rw [← WKnot.ArrowDiagram.word_ofWord (valid_lineWord N),
    ← WKnot.ArrowDiagram.word_ofWord (valid_lineWord N'), h]

/-- A letter over the natural numbers as a letter over `Fin n`, when its arrow is below
`n`. -/
def letterFin (n : ℕ) : ℕ ⊕ ℕ → Option (Fin n ⊕ Fin n)
  | Sum.inl a => if h : a < n then some (Sum.inl ⟨a, h⟩) else none
  | Sum.inr a => if h : a < n then some (Sum.inr ⟨a, h⟩) else none

/-- Every arrow diagram on the long line comes from an arrow diagram on the skeleton with
one edge. -/
theorem toLongLine_surjective : Function.Surjective toLongLine := by
  intro A
  have hperm := A.word_perm
  have hlt : ∀ x ∈ A.word,
      (letterFin A.degree x).map (Sum.map Fin.val Fin.val) = some x := by
    intro x hx
    have hx' := hperm.mem_iff.1 hx
    rcases x with a | a
    · have ha : a < A.degree := by simpa using hx'
      simp [letterFin, ha]
    · have ha : a < A.degree := by simpa using hx'
      simp [letterFin, ha]
  have hw : (A.word.filterMap (letterFin A.degree)).map (Sum.map Fin.val Fin.val) = A.word := by
    rw [List.map_filterMap, List.filterMap_congr hlt, List.filterMap_some]
  have hinj : Function.Injective
      (Sum.map (Fin.val : Fin A.degree → ℕ) (Fin.val : Fin A.degree → ℕ)) :=
    Sum.map_injective.2 ⟨Fin.val_injective, Fin.val_injective⟩
  have hnodup : (A.word.filterMap (letterFin A.degree)).Nodup :=
    List.Nodup.of_map _ (hw.symm ▸ A.valid_word.nodup)
  have hmem : ∀ x : Fin A.degree ⊕ Fin A.degree, x ∈ A.word.filterMap (letterFin A.degree) := by
    intro x
    have hx : Sum.map Fin.val Fin.val x ∈ A.word := by
      rw [hperm.mem_iff]
      cases x <;> simp
    rw [← hw, List.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    rwa [hinj hyx] at hy
  have hN : IsEndWording (fun _ : Quiver.Total (Graph [(0, 1)]) ⊕ Fin 0 =>
      A.word.filterMap (letterFin A.degree)) :=
    ⟨fun _ => hnodup, fun x => ⟨Sum.inl (Graph.edge [(0, 1)] 0), hmem x, fun y _ =>
      line_eq_edge y⟩⟩
  refine ⟨DiagramOn.mk ⟨_, hN⟩, ?_⟩
  change WKnot.ArrowDiagram.ofWord (A.word.filterMap (letterFin A.degree)) = A
  rw [← WKnot.ArrowDiagram.ofWord_map Fin.val _ Fin.val_injective.injOn, hw,
    WKnot.ArrowDiagram.ofWord_word]

/-- The arrow diagrams on the skeleton with one edge between two vertices are the arrow
diagrams on a long line of `WKnot.ArrowDiagram`. -/
theorem toLongLine_bijective : Function.Bijective toLongLine :=
  ⟨toLongLine_injective, toLongLine_surjective⟩

/-- The arrow that points forward on the long line is the diagram with the word "tail,
head", and the arrow that points backward is the diagram with the word "head, tail". -/
theorem toLongLine_arrow :
    (toLongLine (diagram [(0, 1)] 0 1 [[Sum.inl 0, Sum.inr 0]] [])).word =
        [Sum.inl 0, Sum.inr 0] ∧
      (toLongLine (diagram [(0, 1)] 0 1 [[Sum.inr 0, Sum.inl 0]] [])).word =
        [Sum.inr 0, Sum.inl 0] := by
  constructor <;> decide

/-- There are exactly two arrow diagrams with one arrow on the long line. -/
theorem line_degree_one (D : DiagramOn (Graph [(0, 1)]) (Fin 0)) (h : D.degree = 1) :
    D = diagram [(0, 1)] 0 1 [[Sum.inl 0, Sum.inr 0]] [] ∨
      D = diagram [(0, 1)] 0 1 [[Sum.inr 0, Sum.inl 0]] [] := by
  have h1 : (toLongLine D).degree = 1 := by rw [degree_toLongLine, h]
  rcases WKnot.ArrowDiagram.word_of_degree_eq_one h1 with hw | hw
  · left
    apply toLongLine_injective
    apply WKnot.ArrowDiagram.ext_word
    rw [hw, toLongLine_arrow.1]
  · right
    apply toLongLine_injective
    apply WKnot.ArrowDiagram.ext_word
    rw [hw, toLongLine_arrow.2]

/-- The only arrow diagram without arrows on the long line is the empty one. -/
theorem line_degree_zero (D : DiagramOn (Graph [(0, 1)]) (Fin 0)) (h : D.degree = 0) :
    D = diagram [(0, 1)] 0 0 [[]] [] := by
  have h0 : (toLongLine D).degree = 0 := by rw [degree_toLongLine, h]
  apply toLongLine_injective
  apply WKnot.ArrowDiagram.ext_word
  rw [WKnot.ArrowDiagram.word_eq_nil_of_degree_eq_zero h0]
  decide

end Arrow.Sanity
