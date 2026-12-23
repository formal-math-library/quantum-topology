import Canon.Jacobi.TangleSpace
import Canon.Jacobi.Operations
import Canon.ChordDiagram.Circles
import Canon.Lemmas.ChordDiagram.Kirchhoff
import Canon.Lemmas.ChordDiagram.StandardCode

/-!
# Closed diagrams: chord diagrams and the primitive filtration

A chord diagram on the circle is a closed Jacobi diagram without trivalent vertices: its legs are
the end points of the chords, in their order on the circle, and its edges are the chords. This
gives the inclusion `Jacobi.ofChordDiagram` of the set of chord diagrams into the set of closed
diagrams.

The connected closed diagrams of degree `n` span the primitive space `P_n` of the space of closed
diagrams. It is filtered by the number of legs: `P_n^j` is spanned by the connected closed
diagrams of degree `n` with at most `j` legs.

## Main definitions

* `Jacobi.ofChordDiagram D`: the chord diagram `D` as a closed diagram.
* `Jacobi.primitiveFiltration k n j`: the subspace `P_n^j` of the space of closed diagrams.
-/

noncomputable section

namespace Jacobi

/-- The other place of the word `w` that carries the same letter as the place `i`: the first place
different from `i` with that letter, and `i` itself when there is none. -/
def chordPartner (w : List ℕ) (i : Fin w.length) : Fin w.length :=
  ((List.finRange w.length).find? fun j => decide (j ≠ i ∧ w.get j = w.get i)).getD i

theorem chordPartner_spec {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2) (i j : Fin w.length) :
    chordPartner w i = j ↔ j ≠ i ∧ w.get j = w.get i := by
  have hcard : (Finset.univ.filter fun j : Fin w.length => w.get j = w.get i).card = 2 :=
    (ChordDiagram.card_filter_getElem_eq_count w (w.get i)).trans (h _ (List.get_mem w i))
  have huniq : ∀ a b : Fin w.length, a ≠ i → b ≠ i → w.get a = w.get i → w.get b = w.get i →
      a = b := by
    intro a b ha hb ha' hb'
    by_contra hab
    have hsub : ({i, a, b} : Finset (Fin w.length)) ⊆
        Finset.univ.filter fun j : Fin w.length => w.get j = w.get i := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact ha'
      · exact hb'
    have h3 : ({i, a, b} : Finset (Fin w.length)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · rw [Finset.mem_singleton]; exact hab
      · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => ha h.symm, fun h => hb h.symm⟩
    have := Finset.card_le_card hsub
    omega
  have hex : ∃ a : Fin w.length, a ≠ i ∧ w.get a = w.get i := by
    by_contra hne
    have hsub : (Finset.univ.filter fun j : Fin w.length => w.get j = w.get i) ⊆ {i} := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_singleton]
      by_contra hxi
      exact hne ⟨x, hxi, hx.2⟩
    have := Finset.card_le_card hsub
    rw [hcard, Finset.card_singleton] at this
    omega
  obtain ⟨a, ha, ha'⟩ := hex
  unfold chordPartner
  rcases hf : (List.finRange w.length).find? fun j => decide (j ≠ i ∧ w.get j = w.get i) with
    _ | b
  · rw [List.find?_eq_none] at hf
    exact absurd (decide_eq_true ⟨ha, ha'⟩) (hf a (List.mem_finRange a))
  · have hb' := List.find?_some hf
    have hb : b ≠ i ∧ w.get b = w.get i := of_decide_eq_true hb'
    rw [Option.getD_some]
    constructor
    · rintro rfl
      exact hb
    · rintro ⟨hj, hj'⟩
      exact huniq b j hb.1 hj hb.2 hj'

theorem chordPartner_ne {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2) (i : Fin w.length) :
    chordPartner w i ≠ i :=
  ((chordPartner_spec h i _).mp rfl).1

theorem chordPartner_involutive {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2) :
    Function.Involutive (chordPartner w) := by
  intro i
  have h1 := (chordPartner_spec h i _).mp rfl
  exact (chordPartner_spec h _ i).mpr ⟨h1.1.symm, h1.2.symm⟩

/-- The pairing of the closed diagram of a word: each place is joined to the other place with the
same letter. There are no trivalent vertices. -/
def chordFun (w : List ℕ) : HalfEdge (Fin 0) (Fin w.length) → HalfEdge (Fin 0) (Fin w.length) :=
  Sum.map id (chordPartner w)

theorem chordFun_involutive {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2) :
    Function.Involutive (chordFun w) := by
  rintro (⟨v, _⟩ | i)
  · exact v.elim0
  · exact congrArg Sum.inr (chordPartner_involutive h i)

theorem chordFun_ne {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2)
    (x : HalfEdge (Fin 0) (Fin w.length)) : chordFun w x ≠ x := by
  rcases x with ⟨v, _⟩ | i
  · exact v.elim0
  · exact fun hx => chordPartner_ne h i (Sum.inr_injective hx)

/-- The closed diagram of a word in which every letter occurs twice (a Gauss code of a chord
diagram on one circle): no trivalent vertices, one leg for each place of the word, the legs listed
in the order of the word, and two legs joined by an edge when they carry the same letter. -/
def chordTangle (w : List ℕ) (h : ∀ a ∈ w, w.count a = 2) : TangleDiagram Unit where
  V := Fin 0
  L := Fin w.length
  graph :=
    { pair := (chordFun_involutive h).toPerm
      pair_pair := chordFun_involutive h
      pair_ne := chordFun_ne h }
  legs := fun _ => List.finRange w.length
  legs_nodup := fun _ => List.nodup_finRange w.length
  legs_disjoint := fun s t hst => absurd (Subsingleton.elim s t) hst
  legs_cover := fun l => ⟨(), List.mem_finRange l⟩
  linked_leg := fun v => v.elim0

/-- In a Gauss code on one circle every letter of the word occurs twice. -/
theorem count_eq_two_of_isCode {w : Fin 1 → List ℕ} (h : ChordDiagram.IsCode w) :
    ∀ a ∈ w 0, (w 0).count a = 2 := fun a ha => by
  have := h 0 a ha
  rwa [Fin.sum_univ_one] at this

/-- The least standard code of a chord diagram on one circle: the least word, in the lexicographic
order, among the standard Gauss codes of the diagram. The standard codes of a diagram are its
codes read from all starting points, the chords being named in the order in which they are first
met. -/
def leastCode (D : ChordDiagram.OnCircles 1) : List ℕ :=
  (D.1.image fun w => w 0).min' (D.val_nonempty.image fun w => w 0)

/-- The least standard code of a chord diagram is the word of one of its Gauss codes. -/
theorem exists_mk_leastCode (D : ChordDiagram.OnCircles 1) :
    ∃ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w),
      ChordDiagram.OnCircles.mk w h = D ∧ w 0 = leastCode D := by
  obtain ⟨w, hw, h0⟩ := Finset.mem_image.mp (Finset.min'_mem _ (D.val_nonempty.image fun w => w 0))
  obtain ⟨h, hD⟩ := ChordDiagram.OnCircles.exists_mk_of_mem hw
  exact ⟨w, h, hD, h0⟩

/-- In the least standard code of a chord diagram every letter occurs twice. -/
theorem count_eq_two_leastCode (D : ChordDiagram.OnCircles 1) :
    ∀ a ∈ leastCode D, (leastCode D).count a = 2 := by
  obtain ⟨w, h, -, h0⟩ := exists_mk_leastCode D
  exact h0 ▸ count_eq_two_of_isCode h

/-- The natural inclusion `λ` of the set of chord diagrams on one circle into the set of closed
diagrams: a chord diagram is sent to the closed diagram without trivalent vertices whose legs are
the end points of the chords, in their order along the circle, two legs being joined by an edge
when they are the two ends of a chord.

See more: cdm-vassiliev-book p.135
Convention: a closed diagram is presented with the circle cut at a point; here the cut is the one at which the Gauss code of the chord diagram, its chords named in the order met, is least. No choice is made; cutting elsewhere gives another presentation of the same closed diagram. -/
def ofChordDiagram (D : ChordDiagram.OnCircles 1) : TangleDiagram Unit :=
  chordTangle (leastCode D) (count_eq_two_leastCode D)

/-- The term `P_n^j` of the filtration of the primitive space of closed diagrams by the number of
legs: the submodule of the space of closed diagrams over `k` spanned by the classes of the closed
diagrams of degree `n` whose graph, without the Wilson loop, is connected and which have at most
`j` legs.

See more: cdm-vassiliev-book p.138
Convention: the span is formed in the whole space of closed diagrams and no coproduct is used: connected diagrams are primitive, so this is the subspace of the primitive space `P_n` that they generate; for `n = 0` it is zero, the empty diagram not being connected. -/
def primitiveFiltration (k : Type*) [CommRing k] (n j : ℕ) : Submodule k (ClosedSpace k) :=
  Submodule.span k {x | ∃ D : TangleDiagram Unit,
    D.graph.Connected ∧ D.degree = n ∧ D.numLegs () ≤ j ∧ x = TangleSpace.of k _ D}

end Jacobi
