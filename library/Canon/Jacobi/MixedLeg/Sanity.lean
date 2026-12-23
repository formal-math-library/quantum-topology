import Canon.Jacobi.MixedLeg
import Canon.Jacobi.MixedDiagram.Sanity

/-!
# Tests of `Jacobi.MixedDiagram.IsLeg`

* A vertex on the skeleton, on an interval or on a circle, is not a leg, and the ends that are
  not legs are exactly the vertices on the skeleton.
* Examples: the mixed strut has one leg, its labelled end; the mixed tripod has two legs; a
  chord on an interval or on a circle has none; in an open diagram with labelled legs every
  univalent vertex is a leg.
* A connected component that does not meet the skeleton has a leg.
* For a Jacobi diagram on the sites formed by the components and the labels, the legs are the
  vertices listed at the labels.
-/

namespace Jacobi

namespace MixedDiagram

variable {I C Y V L : Type*}

/-! ### Legs and vertices on the skeleton -/

/-- A vertex on an interval of the skeleton is not a leg. -/
theorem not_isLeg_of_mem_alongInterval (D : MixedDiagram I C Y V L) (i : I) (l : L)
    (h : l ∈ D.alongInterval i) : ¬ D.IsLeg l := fun ⟨y, hy⟩ =>
  place_ne_inr_of_mem_alongInterval D h y hy

/-- A vertex on a circle of the skeleton is not a leg. -/
theorem not_isLeg_of_mem_alongCircle (D : MixedDiagram I C Y V L) (c : C) (l : L)
    (h : l ∈ D.alongCircle c) : ¬ D.IsLeg l := fun ⟨y, hy⟩ =>
  place_ne_inr_of_mem_alongCircle D h y hy

/-- The ends that are not legs are exactly the vertices on the skeleton. -/
theorem not_isLeg_iff (D : MixedDiagram I C Y V L) (l : L) :
    ¬ D.IsLeg l ↔ (∃ i, l ∈ D.alongInterval i) ∨ ∃ c, l ∈ D.alongCircle c := by
  constructor
  · intro h
    rcases mem_along_or_label D l with hi | hc | hy
    · exact Or.inl hi
    · exact Or.inr hc
    · exact absurd hy h
  · rintro (⟨i, hi⟩ | ⟨c, hc⟩)
    · exact not_isLeg_of_mem_alongInterval D i l hi
    · exact not_isLeg_of_mem_alongCircle D c l hc

/-- An end is a leg exactly when it lies neither on an interval nor on a circle of the
skeleton. -/
theorem isLeg_iff_forall_not_mem (D : MixedDiagram I C Y V L) (l : L) :
    D.IsLeg l ↔ (∀ i, l ∉ D.alongInterval i) ∧ ∀ c, l ∉ D.alongCircle c := by
  rw [← not_exists, ← not_exists, ← not_or, ← not_isLeg_iff, not_not]

/-- Without labels a mixed diagram has no leg: it is a closed diagram. -/
theorem not_isLeg_of_isEmpty [IsEmpty Y] (D : MixedDiagram I C Y V L) (l : L) : ¬ D.IsLeg l :=
  fun ⟨y, _⟩ => isEmptyElim y

/-- On the empty skeleton every end of a mixed diagram is a leg. -/
theorem isLeg_of_isEmpty [IsEmpty I] [IsEmpty C] (D : MixedDiagram I C Y V L) (l : L) :
    D.IsLeg l :=
  (isLeg_iff_forall_not_mem D l).mpr ⟨fun i => isEmptyElim i, fun c => isEmptyElim c⟩

/-! ### Examples -/

/-- In the strut with one end on an interval and one labelled end, the labelled end is a leg
and the end on the interval is not. -/
theorem chord_isLeg : ¬ chord.IsLeg 0 ∧ chord.IsLeg 1 :=
  ⟨not_isLeg_of_mem_alongInterval chord () 0 (List.mem_singleton_self _), ⟨(), rfl⟩⟩

/-- The tripod with one foot on an interval and two labelled feet has two legs, the labelled
feet. -/
theorem tripod_isLeg_iff (l : Fin 3) : tripod.IsLeg l ↔ l ≠ 0 := by
  constructor
  · rintro h rfl
    exact not_isLeg_of_mem_alongInterval tripod () 0 (List.mem_singleton_self _) h
  · intro h
    refine ⟨(), ?_⟩
    fin_cases l
    · exact absurd rfl h
    · rfl
    · rfl

/-- A chord on an interval and a chord on a circle have no leg. -/
theorem not_isLeg_chords (l : Fin 2) : ¬ intervalChord.IsLeg l ∧ ¬ circleChord.IsLeg l :=
  ⟨not_isLeg_of_isEmpty intervalChord l, not_isLeg_of_isEmpty circleChord l⟩

/-- In an open diagram with labelled legs every univalent vertex is a leg. -/
theorem isLeg_ofLabels (Γ : OpenDiagram V L) (f : L → Y) (l : L) :
    (ofLabels (I := I) (C := C) Γ f).IsLeg l :=
  ⟨f l, rfl⟩

/-! ### Components off the skeleton -/

/-- A connected component of a mixed diagram that does not meet the skeleton has a leg: a
trivalent vertex that no chain of edges joins to a vertex on the skeleton is joined to a leg. -/
theorem exists_isLeg_linked (D : MixedDiagram I C Y V L) (v : V)
    (hi : ∀ i l, l ∈ D.alongInterval i → ¬ D.toDiagram.Linked (Sum.inl v) (Sum.inr l))
    (hc : ∀ c l, l ∈ D.alongCircle c → ¬ D.toDiagram.Linked (Sum.inl v) (Sum.inr l)) :
    ∃ l, D.IsLeg l ∧ D.toDiagram.Linked (Sum.inl v) (Sum.inr l) := by
  obtain ⟨l, hl, ⟨i, h⟩ | ⟨c, h⟩ | hy⟩ := exists_linked D v
  · exact absurd hl (hi i l h)
  · exact absurd hl (hc c l h)
  · exact ⟨l, hy, hl⟩

/-! ### Diagrams on the sites formed by the components and the labels -/

/-- For a Jacobi diagram on the sites formed by the components of the skeleton and the labels,
read as a mixed diagram, the legs are the vertices listed at the labels. -/
theorem isLeg_ofTangleDiagram_iff {I C Y : Type} (D : TangleDiagram ((I ⊕ C) ⊕ Y)) (l : D.L) :
    (ofTangleDiagram D).IsLeg l ↔ ∃ y, l ∈ D.legs (Sum.inr y) :=
  exists_congr fun y => ofTangleDiagram_place_eq_iff D l (Sum.inr y)

end MixedDiagram

end Jacobi
