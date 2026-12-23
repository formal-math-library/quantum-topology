import Canon.Arrow.DiagramOn
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum

/-!
# Arrow diagrams on skeleta given by lists

Skeleta given by a list of oriented edges between numbered vertices and a number of circles,
and the arrow diagrams on them given by lists of words, for explicit computations: two such
diagrams can be compared by a decision procedure.

## Main definitions

* `Arrow.Listed.Graph es`: the quiver with the edges listed in `es`.
* `Arrow.Listed.diagram es c n ws cs`: the arrow diagram with `n` arrows on the skeleton with
  the edges `es` and `c` circles that has the words `ws` along the edges and `cs` along the
  circles.
-/

namespace Arrow

universe u v w

variable {V : Type u} [Quiver.{v} V] {C : Type w}

namespace DiagramOn

/-- Two numbered diagrams give the same arrow diagram exactly when they differ by a
renumbering of the arrows and the starting points on the circles. -/
theorem mk_eq_mk_iff {n : ℕ} (D D' : Numbered V C n) :
    (mk D : DiagramOn V C) = mk D' ↔ D.Equivalent D' :=
  ⟨fun h => Quotient.exact (eq_of_heq (Sigma.mk.inj h).2),
    fun h => congrArg (Sigma.mk n) (Quotient.sound h)⟩

/-- Every arrow diagram has a numbering of its arrows. -/
theorem exists_eq_mk (D : DiagramOn V C) : ∃ (n : ℕ) (N : Numbered V C n), D = mk N := by
  obtain ⟨n, q⟩ := D
  induction q using Quotient.inductionOn with
  | _ N => exact ⟨n, N, rfl⟩

/-- The arrow diagram of a numbered diagram with `n` arrows has degree `n`. -/
@[simp]
theorem degree_mk {n : ℕ} (D : Numbered V C n) : (mk D : DiagramOn V C).degree = n :=
  rfl

end DiagramOn

namespace Listed

/-- The skeleton graph with the natural numbers as vertices and the oriented edges listed in
`es`: the edge number `i` runs from the vertex `es[i].1` to the vertex `es[i].2`. The long
line is `Graph [(0, 1)]`, and three strands are `Graph [(0, 1), (2, 3), (4, 5)]`. -/
def Graph (_es : List (ℕ × ℕ)) : Type :=
  ℕ

/-- The quiver structure of a listed graph: an arrow from `a` to `b` is an index `i` of the list
with `es[i] = (a, b)`. -/
instance Graph.quiver (es : List (ℕ × ℕ)) : Quiver (Graph es) :=
  ⟨fun a b => {i : Fin es.length // es[i] = (a, b)}⟩

/-- The number of an edge of the graph. -/
def Graph.index {es : List (ℕ × ℕ)} (e : Quiver.Total (Graph es)) : Fin es.length :=
  e.hom.1

/-- The edge of the graph with a given number. -/
def Graph.edge (es : List (ℕ × ℕ)) (i : Fin es.length) : Quiver.Total (Graph es) :=
  ⟨(es[i]).1, (es[i]).2, ⟨i, rfl⟩⟩

/-- The edge with the number of a given edge of a listed graph is that edge. -/
theorem Graph.edge_index {es : List (ℕ × ℕ)} (e : Quiver.Total (Graph es)) :
    Graph.edge es (Graph.index e) = e := by
  obtain ⟨a, b, i, h⟩ := e
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  rfl

/-- The number of the edge of a listed graph with the number `i` is `i`. -/
theorem Graph.index_edge (es : List (ℕ × ℕ)) (i : Fin es.length) :
    Graph.index (Graph.edge es i) = i :=
  rfl

/-- The edges of the graph and `c` circles, by their numbers. -/
def place (es : List (ℕ × ℕ)) (c : ℕ) :
    Quiver.Total (Graph es) ⊕ Fin c ≃ Fin es.length ⊕ Fin c :=
  Equiv.sumCongr ⟨Graph.index, Graph.edge es, Graph.edge_index, Graph.index_edge es⟩
    (Equiv.refl _)

/-- The edges of a listed graph together with `c` circles form a finite type. -/
instance fintypePlace (es : List (ℕ × ℕ)) (c : ℕ) :
    Fintype (Quiver.Total (Graph es) ⊕ Fin c) :=
  Fintype.ofEquiv _ (place es c).symm

/-- A property of the edges and circles of a listed skeleton holds for all of them when it
holds for those with the given numbers. -/
theorem forall_place {es : List (ℕ × ℕ)} {c : ℕ} {P : Quiver.Total (Graph es) ⊕ Fin c → Prop} :
    (∀ x, P x) ↔ ∀ y : Fin es.length ⊕ Fin c, P ((place es c).symm y) :=
  ⟨fun h y => h _, fun h x => by simpa using h (place es c x)⟩

/-- The words given by two lists of words: the word number `i` of `ws` along the edge number
`i` and the word number `j` of `cs` along the circle number `j`. -/
def wordsOf {L : Type*} (ws cs : List (List L)) (k c : ℕ) : Fin k ⊕ Fin c → List L :=
  Sum.elim (fun i => ws.getD i []) (fun j => cs.getD j [])

/-- The words `word e` in which every letter occurs once: no letter occurs twice in a word,
and every letter lies in exactly one word. -/
def IsWording {E L : Type*} (word : E → List L) : Prop :=
  (∀ e, (word e).Nodup) ∧ ∀ x, ∃! e, x ∈ word e

/-- For finite types of places and of letters with decidable equality, it can be decided whether a
family of words is a wording. -/
instance decidableIsWording {E L : Type*} [Fintype E] [DecidableEq E] [Fintype L]
    [DecidableEq L] (word : E → List L) : Decidable (IsWording word) :=
  haveI : ∀ (x : L) (l : List L), Decidable (x ∈ l) := fun x l =>
    @List.instDecidableMemOfLawfulBEq _ instBEqOfDecidableEq instLawfulBEq x l
  inferInstanceAs
    (Decidable ((∀ e, (word e).Nodup) ∧ ∀ x, ∃ e, x ∈ word e ∧ ∀ y, x ∈ word y → y = e))

/-- A wording stays a wording when its places are renamed along a bijection. -/
theorem IsWording.comp_equiv {E E' L : Type*} (f : E ≃ E') {word : E' → List L}
    (h : IsWording word) : IsWording fun e => word (f e) := by
  refine ⟨fun e => h.1 (f e), fun x => ?_⟩
  obtain ⟨e, he, huniq⟩ := h.2 x
  refine ⟨f.symm e, by simpa using he, fun y hy => ?_⟩
  rw [← huniq (f y) hy, Equiv.symm_apply_apply]

/-- The diagram with `n` numbered arrows on the skeleton with the edges `es` and `c` circles
that has the words `ws` along the edges and the words `cs` along the circles. -/
def numbered (es : List (ℕ × ℕ)) (c n : ℕ) (ws cs : List (List (Fin n ⊕ Fin n)))
    (h : IsWording (wordsOf ws cs es.length c)) : Numbered (Graph es) (Fin c) n :=
  ⟨fun x => wordsOf ws cs es.length c (place es c x), h.comp_equiv (place es c)⟩

/-- The arrow diagram with `n` arrows on the skeleton with the edges `es` and `c` circles
that has the words `ws` along the edges and the words `cs` along the circles, the letter
`Sum.inl a` being the tail and `Sum.inr a` the head of the arrow `a`. -/
def diagram (es : List (ℕ × ℕ)) (c n : ℕ) (ws cs : List (List (Fin n ⊕ Fin n)))
    (h : IsWording (wordsOf ws cs es.length c) := by decide) : DiagramOn (Graph es) (Fin c) :=
  DiagramOn.mk (numbered es c n ws cs h)

/-- A diagram with numbered arrows gives the arrow diagram with the words `ws` and `cs`
exactly when some renumbering of its arrows carries its words along the edges to `ws` and its
words along the circles to rotations of `cs`. -/
theorem mk_eq_diagram_iff (es : List (ℕ × ℕ)) (c n : ℕ) (N : Numbered (Graph es) (Fin c) n)
    (ws cs : List (List (Fin n ⊕ Fin n))) (h : IsWording (wordsOf ws cs es.length c)) :
    DiagramOn.mk N = diagram es c n ws cs h ↔
      ∃ σ : Equiv.Perm (Fin n),
        (∀ i : Fin es.length,
          ws.getD i [] = (N.1 (Sum.inl (Graph.edge es i))).map (Sum.map σ σ)) ∧
        ∀ j : Fin c, (N.1 (Sum.inr j)).map (Sum.map σ σ) ~r cs.getD j [] := by
  unfold diagram
  rw [DiagramOn.mk_eq_mk_iff]
  constructor
  · rintro ⟨σ, h1, h2⟩
    refine ⟨σ, fun i => h1 (Graph.edge es i), fun j => ?_⟩
    obtain ⟨k, hk⟩ := h2 j
    exact ⟨k, hk.symm⟩
  · rintro ⟨σ, h1, h2⟩
    refine ⟨σ, fun e => ?_, fun j => ?_⟩
    · have := h1 (Graph.index e)
      rwa [Graph.edge_index] at this
    · obtain ⟨k, hk⟩ := h2 j
      exact ⟨k, hk.symm⟩

/-- Two arrow diagrams given by words are equal exactly when some renumbering of the arrows
carries the words along the edges of the first to those of the second, and the words along
the circles of the first to rotations of those of the second. -/
theorem diagram_eq_diagram_iff (es : List (ℕ × ℕ)) (c n : ℕ)
    (ws cs ws' cs' : List (List (Fin n ⊕ Fin n))) (h : IsWording (wordsOf ws cs es.length c))
    (h' : IsWording (wordsOf ws' cs' es.length c)) :
    diagram es c n ws cs h = diagram es c n ws' cs' h' ↔
      ∃ σ : Equiv.Perm (Fin n),
        (∀ i : Fin es.length, ws'.getD i [] = (ws.getD i []).map (Sum.map σ σ)) ∧
        ∀ j : Fin c, (cs.getD j []).map (Sum.map σ σ) ~r cs'.getD j [] :=
  mk_eq_diagram_iff es c n _ ws' cs' h'

/-- Arrow diagrams given by words with different numbers of arrows are different. -/
theorem diagram_ne_diagram_of_ne (es : List (ℕ × ℕ)) (c : ℕ) {n m : ℕ} (hnm : n ≠ m)
    (ws cs : List (List (Fin n ⊕ Fin n))) (ws' cs' : List (List (Fin m ⊕ Fin m)))
    (h : IsWording (wordsOf ws cs es.length c))
    (h' : IsWording (wordsOf ws' cs' es.length c)) :
    diagram es c n ws cs h ≠ diagram es c m ws' cs' h' :=
  fun e => hnm (congrArg DiagramOn.degree e)

/-- Whether a diagram with numbered arrows gives a given diagram with listed words can be
decided. -/
instance decidableMkEqDiagram (es : List (ℕ × ℕ)) (c : ℕ) {n m : ℕ}
    (N : Numbered (Graph es) (Fin c) n) (ws cs : List (List (Fin m ⊕ Fin m)))
    (h : IsWording (wordsOf ws cs es.length c)) :
    Decidable (DiagramOn.mk N = diagram es c m ws cs h) :=
  if hnm : n = m then by
    subst hnm
    exact decidable_of_iff _ (mk_eq_diagram_iff es c n N ws cs h).symm
  else isFalse fun e => hnm (congrArg DiagramOn.degree e)

/-- Whether two diagrams with listed words are equal can be decided. -/
instance decidableDiagramEqDiagram (es : List (ℕ × ℕ)) (c : ℕ) {n m : ℕ}
    (ws cs : List (List (Fin n ⊕ Fin n))) (ws' cs' : List (List (Fin m ⊕ Fin m)))
    (h : IsWording (wordsOf ws cs es.length c)) (h' : IsWording (wordsOf ws' cs' es.length c)) :
    Decidable (diagram es c n ws cs h = diagram es c m ws' cs' h') :=
  decidableMkEqDiagram es c (numbered es c n ws cs h) ws' cs' h'

end Listed

end Arrow
