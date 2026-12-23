/-
Tests and examples for horizontal chord diagrams and their deformations.
-/
import Canon.ChordDiagram.HorizontalChordDiagram
import Canon.Lemmas.ChordDiagram.HorizontalDeformation

/-!
# Tests for horizontal chord diagrams

Diagrams with chords on common and on disjoint strands, the deformations between them, the
invariants of equivalence, and the class in the algebra of horizontal chord diagrams.
-/

noncomputable section

open Set

namespace ChordDiagram.HorizontalChordDiagram.Sanity

variable {n : ℕ}

/-- Two chords without a common strand may lie at one height. -/
theorem isSeparated_disjoint_sameHeight :
    IsSeparated ![(Chord.mk 0 1 (by decide) : Chord 4), Chord.mk 2 3 (by decide)]
      ![1 / 2, 1 / 2] := by
  refine ⟨fun a => by fin_cases a <;> norm_num [mem_Ioo], fun a b hne hab => ?_⟩
  obtain ⟨i, hi, hi'⟩ := hab
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hne
    | (fin_cases i <;> simp [Chord.mk] at hi hi')

/-- Two chords with a common strand cannot lie at one height: two ends would coincide. -/
theorem not_isSeparated_meet_sameHeight :
    ¬IsSeparated ![(Chord.mk 0 1 (by decide) : Chord 3), Chord.mk 1 2 (by decide)]
      ![1 / 2, 1 / 2] :=
  fun h => h.2 0 1 (by decide) ⟨1, by simp [Chord.mk], by simp [Chord.mk]⟩ rfl

/-- Two parallel chords cannot lie at one height. -/
theorem not_isSeparated_parallel_sameHeight :
    ¬IsSeparated ![(Chord.mk 0 1 (by decide) : Chord 2), Chord.mk 1 0 (by decide)]
      ![1 / 2, 1 / 2] :=
  fun h => h.2 0 1 (by decide) ⟨1, by simp [Chord.mk], by simp [Chord.mk]⟩ rfl

/-- A chord does not end at a boundary point of the intervals. -/
theorem not_isSeparated_boundary :
    ¬IsSeparated ![(Chord.mk 0 1 (by decide) : Chord 2)] ![0] :=
  fun h => by simpa using (h.1 0).1

/-- The diagram on four strands with two chords at the height `1/2`. -/
def disjointExample : HorizontalChordDiagram 4 :=
  ⟨2, _, _, isSeparated_disjoint_sameHeight⟩

/-- The two levels of a diagram with disjoint chords can be chosen in either order. -/
theorem disjointExample_isEquivalent :
    disjointExample.IsEquivalent
        (ofWord [Chord.mk 0 1 (by decide), Chord.mk 2 3 (by decide)]) ∧
      disjointExample.IsEquivalent
        (ofWord [Chord.mk 2 3 (by decide), Chord.mk 0 1 (by decide)]) := by
  constructor
  · refine isEquivalent_iff.2 ⟨Equiv.refl _, fun a => by fin_cases a <;> rfl, ?_⟩
    rintro a b ⟨i, hi, hi'⟩
    fin_cases a <;> fin_cases b <;> first
      | exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      | (fin_cases i <;> simp [disjointExample, Chord.mk] at hi hi')
  · refine isEquivalent_iff.2 ⟨(Equiv.swap 0 1 : Equiv.Perm (Fin 2)), fun a => by fin_cases a <;> rfl, ?_⟩
    rintro a b ⟨i, hi, hi'⟩
    fin_cases a <;> fin_cases b <;> first
      | exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      | (fin_cases i <;> simp [disjointExample, Chord.mk] at hi hi')

/-- Chords without a common strand pass each other, also when their projections cross. -/
theorem isEquivalent_swap_disjoint :
    (ofWord [(Chord.mk 0 2 (by decide) : Chord 4), Chord.mk 1 3 (by decide)]).IsEquivalent
      (ofWord [Chord.mk 1 3 (by decide), Chord.mk 0 2 (by decide)]) := by
  refine isEquivalent_iff.2 ⟨(Equiv.swap 0 1 : Equiv.Perm (Fin 2)), fun a => by fin_cases a <;> rfl, ?_⟩
  rintro a b ⟨i, hi, hi'⟩
  fin_cases a <;> fin_cases b <;> first
    | exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    | (fin_cases i <;> simp [ofWord, Chord.mk] at hi hi')

/-- Chords with a common strand never pass each other. -/
theorem not_isEquivalent_swap_meet :
    ¬(ofWord [(Chord.mk 0 1 (by decide) : Chord 3), Chord.mk 1 2 (by decide)]).IsEquivalent
      (ofWord [Chord.mk 1 2 (by decide), Chord.mk 0 1 (by decide)]) := by
  intro h
  obtain ⟨e, hs, ho⟩ := isEquivalent_iff.1 h
  have hne : (Chord.mk 0 1 (by decide) : Chord 3) ≠ Chord.mk 1 2 (by decide) := by decide
  have e0 : e (0 : Fin 2) = (1 : Fin 2) := by
    have := hs (0 : Fin 2)
    revert this
    generalize e (0 : Fin 2) = x
    fin_cases x
    · exact fun h => absurd h hne.symm
    · exact fun _ => rfl
  have e1 : e (1 : Fin 2) = (0 : Fin 2) := by
    have h01 : e (1 : Fin 2) ≠ e (0 : Fin 2) := e.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
    revert h01
    rw [e0]
    generalize e (1 : Fin 2) = x
    fin_cases x
    · exact fun _ => rfl
    · exact fun h => absurd rfl h
  have := (ho (1 : Fin 2) (0 : Fin 2) ⟨1, by simp [ofWord, Chord.mk], by simp [ofWord, Chord.mk]⟩).1
    (height_ofWord_lt_iff.2 (by decide))
  rw [e0, e1, height_ofWord_lt_iff] at this
  exact absurd this (by decide)

/-- A deformation keeps the strands of a chord. -/
theorem not_isEquivalent_other_strands :
    ¬(ofWord [(Chord.mk 0 1 (by decide) : Chord 3)]).IsEquivalent
      (ofWord [Chord.mk 1 2 (by decide)]) := by
  rintro ⟨e, H, hs, -⟩
  have h := hs (0 : Fin 1)
  rw [Subsingleton.elim (α := Fin 1) (e (0 : Fin 1)) (0 : Fin 1)] at h
  simp [ofWord, Chord.mk] at h

/-- A single chord moves to every height of the box. -/
theorem isEquivalent_single (c : Chord n) {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    IsEquivalent ⟨1, fun _ => c, fun _ => x, fun _ => hx, fun a b h => absurd (Subsingleton.elim a b) h⟩
      ⟨1, fun _ => c, fun _ => y, fun _ => hy, fun a b h => absurd (Subsingleton.elim a b) h⟩ :=
  isEquivalent_iff.2 ⟨Equiv.refl _, fun _ => rfl, fun a b _ => by simp⟩

/-- In the diagram of a word the first chord is on the top level. -/
theorem ofWord_first_top :
    (ofWord [(Chord.mk 0 1 (by decide) : Chord 3), Chord.mk 1 2 (by decide)]).height (1 : Fin 2) <
      (ofWord [(Chord.mk 0 1 (by decide) : Chord 3), Chord.mk 1 2 (by decide)]).height
        (0 : Fin 2) :=
  height_ofWord_lt_iff.2 (by decide)

/-- Deformation is an equivalence relation. -/
theorem isEquivalent_equivalence : Equivalence (IsEquivalent (n := n)) :=
  equivalence_isEquivalent

/-- Equivalence remembers exactly the strands and the orders of the chords along each strand. -/
theorem isEquivalent_iff_order (D E : HorizontalChordDiagram n) :
    D.IsEquivalent E ↔ ∃ e : Fin D.numChords ≃ Fin E.numChords,
      (∀ a, E.strands (e a) = D.strands a) ∧ ∀ a b, (D.strands a).Meets (D.strands b) →
        (D.height a < D.height b ↔ E.height (e a) < E.height (e b)) :=
  isEquivalent_iff

/-- Every diagram is equivalent to the diagram of a word. -/
theorem exists_word (D : HorizontalChordDiagram n) : ∃ w, D.IsEquivalent (ofWord w) :=
  exists_isEquivalent_ofWord D

/-- Equivalent diagrams have the same number of chords. -/
theorem numChords_eq {D E : HorizontalChordDiagram n} (h : D.IsEquivalent E) :
    D.numChords = E.numChords := by
  obtain ⟨e, -⟩ := h
  simpa using Fintype.card_congr e

/-- Equivalent diagrams have the same chords, counted with multiplicity. -/
theorem card_strands_eq {D E : HorizontalChordDiagram n} (h : D.IsEquivalent E) (c : Chord n) :
    Fintype.card {a // D.strands a = c} = Fintype.card {a // E.strands a = c} := by
  obtain ⟨e, H, hs, -⟩ := h
  exact Fintype.card_congr (e.subtypeEquiv fun a => by rw [hs])

/-- Diagrams without chords form one class. -/
theorem isEquivalent_of_numChords_eq_zero {D E : HorizontalChordDiagram n}
    (hD : D.numChords = 0) (hE : E.numChords = 0) : D.IsEquivalent E :=
  isEquivalent_iff.2 ⟨(finCongr hD).trans (finCongr hE).symm,
    fun a => (Fin.cast hD a).elim0, fun a => (Fin.cast hD a).elim0⟩

/-- On at most one strand there are no chords. -/
theorem numChords_eq_zero (hn : n ≤ 1) (D : HorizontalChordDiagram n) : D.numChords = 0 := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  by_contra h
  obtain ⟨i, j, hij, -⟩ := Chord.exists_eq_mk (D.strands ⟨0, Nat.pos_of_ne_zero h⟩)
  exact hij (Subsingleton.elim i j)

/-- Equivalent words have one class in the algebra of horizontal chord diagrams. -/
theorem class_eq (k : Type*) [CommRing k] {w w' : List (Chord n)}
    (h : (ofWord w).IsEquivalent (ofWord w')) :
    HorizontalAlgebra.ofWord k w = HorizontalAlgebra.ofWord k w' :=
  ofWord_eq_of_isEquivalent k h

end ChordDiagram.HorizontalChordDiagram.Sanity

end
