import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.ChordDegree
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.StrandChord.Completed

/-!
# Tests for the map from chord diagrams to Jacobi diagrams

The legs on a component are the end points on it by increasing height, joined along the chords;
a series keeps its degrees; a chord diagram is not sent to zero, one chord between two components
is one edge between them, and on a circle the two diagrams with two chords that differ by a
rotation agree, while on intervals the lower of two chords comes first along their common
strand and the two orders differ; beside an interval a circle keeps only the cyclic order; a chord
from an interval to a circle keeps its coefficient; and the map is onto, as in every degree the
diagrams are combinations of chord diagrams with as many chords.
-/

noncomputable section

namespace FiniteTypeFoundations.ChordMapSanity

open StrandChord Jacobi FiniteTypeFoundations
open StrandChord.Diagram (chord)

variable (R : Type*) [CommRing R] {X : Type} [DecidableEq X] (closed : X → Bool)

/-- The class of one chord diagram is the class of its Jacobi diagram, in its degree only. -/
theorem apply_ofDiagram (D : StrandChord.Diagram X) (d : ℕ) :
    (completedChordsToJacobi R closed (CompletedChordAlgebra.ofDiagram R D)).1 d =
      if d = D.degree then TangleSpace.of R (skeletonKinds closed) (chordTangle D) else 0 := by
  rw [completedChordsToJacobi_apply, CompletedChordAlgebra.component_ofDiagram]
  split_ifs
  · rw [chordsToJacobi_of]
  · rw [map_zero]

/-- **The legs on a component are met by increasing height, one for each end point on it.** -/
theorem chordTangle_legs (D : StrandChord.Diagram X) (x : X) :
    (((chordTangle D).legs x).map Subtype.val).Pairwise (fun a b : X × ℕ => a.2 < b.2) ∧
      ∀ z, z ∈ ((chordTangle D).legs x).map Subtype.val ↔
        z ∈ Raw.points D.chords ∧ z.1 = x := by
  change ((sortByHeight (fun w : {w // w ∈ Raw.points D.chords} => w.1) x).map
      Subtype.val).Pairwise _ ∧ ∀ z, z ∈ (sortByHeight
        (fun w : {w // w ∈ Raw.points D.chords} => w.1) x).map Subtype.val ↔ _
  refine ⟨?_, fun z => ?_⟩
  · rw [List.pairwise_map]
    exact pairwise_sortByHeight (key := fun w : {w // w ∈ Raw.points D.chords} => w.1)
      Subtype.val_injective x
  · rw [List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, (mem_sortByHeight _).mp hw⟩
    · rintro ⟨hz, hx⟩
      exact ⟨⟨z, hz⟩, (mem_sortByHeight _).mpr hx, rfl⟩

/-- **An edge joins two legs exactly when a chord joins the end points.** -/
theorem chordTangle_pair (D : StrandChord.Diagram X) (z w : {z // z ∈ Raw.points D.chords}) :
    (chordTangle D).graph.pair (Sum.inr z) = Sum.inr w ↔ s(z.1, w.1) ∈ D.chords := by
  change Sum.inr (partner z) = Sum.inr w ↔ _
  rw [Sum.inr.injEq]
  exact ⟨fun h => h ▸ mk_partner_mem z, fun h => partner_eq D.isValid_chords h⟩

/-- **No chord diagram is sent to zero.** -/
theorem ofDiagram_ne_zero [Nontrivial R] (D : StrandChord.Diagram X) :
    completedChordsToJacobi R closed (CompletedChordAlgebra.ofDiagram R D) ≠ 0 := by
  intro h
  have h1 : (completedChordsToJacobi R closed (CompletedChordAlgebra.ofDiagram R D)).1 D.degree =
      0 := by rw [h]; rfl
  rw [apply_ofDiagram, if_pos rfl] at h1
  exact TangleSpace.of_ne_zero_of_card_eq_zero R _ _ (Fintype.card_fin 0) h1

/-- The unit is the diagram without chords, in degree `0`. -/
theorem apply_one (d : ℕ) :
    (completedChordsToJacobi R closed (1 : CompletedChordAlgebra R X)).1 d =
      if d = 0 then TangleSpace.of R (skeletonKinds closed) (chordTangle 1) else 0 := by
  rw [← CompletedChordAlgebra.ofDiagram_one, apply_ofDiagram, StrandChord.Diagram.degree_one]

/-- Two chords side by side on one strand. -/
def sideBySide : StrandChord.Diagram (Fin 1) where
  chords := {s((0, 0), (0, 1)), s((0, 2), (0, 3))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- Two nested chords on one strand. -/
def nested : StrandChord.Diagram (Fin 1) where
  chords := {s((0, 0), (0, 3)), s((0, 1), (0, 2))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- **A circle forgets where it was cut open**: on a circle two chords side by side are two
nested chords. -/
theorem sideBySide_eq_nested :
    completedChordsToJacobi R (fun _ : Fin 1 => true)
        (CompletedChordAlgebra.ofDiagram R sideBySide) =
      completedChordsToJacobi R (fun _ : Fin 1 => true)
        (CompletedChordAlgebra.ofDiagram R nested) := by
  refine Subtype.ext (funext fun d => ?_)
  rw [apply_ofDiagram, apply_ofDiagram, show nested.degree = sideBySide.degree from rfl]
  refine if_congr Iff.rfl (TangleSpace.of_iso ?_) rfl
  let fwd : {z // z ∈ Raw.points nested.chords} → {z // z ∈ Raw.points sideBySide.chords} :=
    fun z => ⟨(0, (z.1.2 + 1) % 4), by revert z; decide⟩
  let bwd : {z // z ∈ Raw.points sideBySide.chords} → {z // z ∈ Raw.points nested.chords} :=
    fun z => ⟨(0, (z.1.2 + 3) % 4), by revert z; decide⟩
  let e : {z // z ∈ Raw.points nested.chords} ≃ {z // z ∈ Raw.points sideBySide.chords} :=
    ⟨fwd, bwd, by decide, by decide⟩
  refine TangleDiagram.Iso.of_pair (D := chordTangle nested) (E := chordTangle sideBySide)
    (Equiv.refl (Fin 0)) e ?_ ?_
  · rintro (⟨v, _⟩ | z)
    · exact v.elim0
    · change Sum.inr (partner (e z)) = Sum.inr (e (partner z))
      congr 1
      refine partner_eq sideBySide.isValid_chords ?_
      have key : ∀ a b : {z // z ∈ Raw.points nested.chords},
          s(a.1, b.1) ∈ nested.chords → s((fwd a).1, (fwd b).1) ∈ sideBySide.chords := by decide
      exact key z (partner z) (mk_partner_mem z)
  · intro x
    obtain rfl : x = 0 := Subsingleton.elim x 0
    have h1 : sortByHeight (fun z : {z // z ∈ Raw.points nested.chords} => z.1) (0 : Fin 1) =
        [⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩] :=
      eq_of_increasing (pairwise_sortByHeight Subtype.val_injective _) (by decide)
        fun a => by rw [mem_sortByHeight]; revert a; decide
    have h2 : sortByHeight (fun z : {z // z ∈ Raw.points sideBySide.chords} => z.1) (0 : Fin 1) =
        [⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩] :=
      eq_of_increasing (pairwise_sortByHeight Subtype.val_injective _) (by decide)
        fun a => by rw [mem_sortByHeight]; revert a; decide
    change (sortByHeight (fun z : {z // z ∈ Raw.points sideBySide.chords} => z.1) (0 : Fin 1)) ~r
      (sortByHeight (fun z : {z // z ∈ Raw.points nested.chords} => z.1) (0 : Fin 1)).map e
    rw [h1, h2]
    exact ⟨1, rfl⟩

/-- Two chords on three strands, the chord between the first two below the one between the last
two. -/
def lowFirst : StrandChord.Diagram (Fin 3) where
  chords := {s((0, 0), (1, 0)), s((1, 1), (2, 0))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

open Jacobi.SmallDiagram (strandChord) in
/-- **A strand runs towards increasing height**: of two chords with a common strand the lower one
comes first along it, so on intervals the order is not lost
(`Jacobi.SmallDiagram.of_stack_chord01_chord12_ne`). -/
theorem apply_lowFirst :
    (completedChordsToJacobi R (fun _ : Fin 3 => false)
        (CompletedChordAlgebra.ofDiagram R lowFirst)).1 2 =
      TangleSpace.of R (skeletonKinds fun _ : Fin 3 => false)
        ((strandChord (0 : Fin 3) 1).stack (strandChord 1 2)) := by
  rw [apply_ofDiagram, if_pos (show 2 = lowFirst.degree from rfl)]
  let fwd : {z // z ∈ Raw.points lowFirst.chords} → Fin 2 ⊕ Fin 2 := fun z =>
    if z.1 = (0, 0) then Sum.inl 0 else if z.1 = (1, 0) then Sum.inl 1
      else if z.1 = (1, 1) then Sum.inr 0 else Sum.inr 1
  let bwd : Fin 2 ⊕ Fin 2 → {z // z ∈ Raw.points lowFirst.chords} := Sum.elim
    ![⟨(0, 0), by decide⟩, ⟨(1, 0), by decide⟩] ![⟨(1, 1), by decide⟩, ⟨(2, 0), by decide⟩]
  let e : {z // z ∈ Raw.points lowFirst.chords} ≃ Fin 2 ⊕ Fin 2 :=
    ⟨fwd, bwd, by decide, by decide⟩
  refine (TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := chordTangle lowFirst)
    (E := (strandChord (0 : Fin 3) 1).stack (strandChord 1 2))
    (Equiv.equivOfIsEmpty (Fin 0) (Empty ⊕ Empty)) e ?_ ?_)).symm
  · rintro (⟨v, _⟩ | z)
    · exact v.elim0
    · change _ = Sum.inr (e (partner z))
      have key : ∀ a : {z // z ∈ Raw.points lowFirst.chords},
          ∃ b, s(a.1, b.1) ∈ lowFirst.chords ∧
            ((strandChord (0 : Fin 3) 1).stack (strandChord 1 2)).graph.pair (Sum.inr (fwd a)) =
              Sum.inr (fwd b) := by
        intro a
        refine ⟨bwd (Sum.map (Equiv.swap 0 1) (Equiv.swap 0 1) (fwd a)), ?_, ?_⟩
        · revert a; decide
        · rw [show fwd (bwd _) = _ from e.apply_symm_apply _]
          rcases fwd a with l | l <;> fin_cases l <;> rfl
      obtain ⟨b, hb, he⟩ := key z
      rw [partner_eq lowFirst.isValid_chords hb]
      exact he
  · intro x
    refine SiteKind.SameLegs.of_eq _ ?_
    change _ = (sortByHeight (fun z : {z // z ∈ Raw.points lowFirst.chords} => z.1) x).map e
    have h : sortByHeight (fun z : {z // z ∈ Raw.points lowFirst.chords} => z.1) x =
        ![[⟨(0, 0), by decide⟩], [⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩],
          [⟨(2, 0), by decide⟩]] x :=
      eq_of_increasing (pairwise_sortByHeight Subtype.val_injective _)
        (by revert x; decide) fun a => by rw [mem_sortByHeight]; revert a x; decide
    rw [h]
    fin_cases x <;> rfl

/-- One chord between two strands. -/
def oneChord : StrandChord.Diagram (Fin 2) where
  chords := {s((0, 0), (1, 0))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

open Jacobi.SmallDiagram (strandChord) in
/-- **A chord between two intervals is the edge between them**, with coefficient `1`. -/
theorem apply_oneChord :
      (completedChordsToJacobi R (fun _ : Fin 2 => false)
          (CompletedChordAlgebra.ofDiagram R oneChord)).1 1 =
        TangleSpace.of R (skeletonKinds fun _ : Fin 2 => false) (strandChord (0 : Fin 2) 1) := by
  rw [apply_ofDiagram, if_pos (show 1 = oneChord.degree from rfl)]
  let fwd : {z // z ∈ Raw.points oneChord.chords} → Fin 2 := fun z => z.1.1
  let bwd : Fin 2 → {z // z ∈ Raw.points oneChord.chords} := fun i => ⟨(i, 0), by revert i; decide⟩
  let e : {z // z ∈ Raw.points oneChord.chords} ≃ Fin 2 := ⟨fwd, bwd, by decide, by decide⟩
  refine (TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := chordTangle oneChord)
    (E := strandChord (0 : Fin 2) 1) (Equiv.equivOfIsEmpty (Fin 0) Empty) e ?_ ?_)).symm
  · rintro (⟨v, _⟩ | z)
    · exact v.elim0
    · change _ = Sum.inr (e (partner z))
      have key : ∀ a : {z // z ∈ Raw.points oneChord.chords},
          ∃ b, s(a.1, b.1) ∈ oneChord.chords ∧
            (strandChord (0 : Fin 2) 1).graph.pair (Sum.inr (fwd a)) = Sum.inr (fwd b) := by
        intro a
        refine ⟨bwd (Equiv.swap 0 1 (fwd a)), ?_, ?_⟩
        · revert a; decide
        · change _ = Sum.inr (Equiv.swap (0 : Fin 2) 1 (fwd a))
          generalize fwd a = i
          fin_cases i <;> rfl
      obtain ⟨b, hb, he⟩ := key z
      rw [partner_eq oneChord.isValid_chords hb]
      exact he
  · intro x
    refine SiteKind.SameLegs.of_eq _ ?_
    change _ = (sortByHeight (fun z : {z // z ∈ Raw.points oneChord.chords} => z.1) x).map e
    have h : sortByHeight (fun z : {z // z ∈ Raw.points oneChord.chords} => z.1) x =
        ![[⟨(0, 0), by decide⟩], [⟨(1, 0), by decide⟩]] x :=
      eq_of_increasing (pairwise_sortByHeight Subtype.val_injective _)
        (by revert x; decide) fun a => by rw [mem_sortByHeight]; revert a x; decide
    rw [h]
    fin_cases x <;> rfl

/-- The same two chords in the other order of heights. -/
def highFirst : StrandChord.Diagram (Fin 3) where
  chords := {s((1, 0), (2, 0)), s((0, 0), (1, 1))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

open Jacobi.SmallDiagram (strandChord) in
/-- **On intervals the two orders of two chords with a common strand differ.** -/
theorem lowFirst_ne_highFirst :
    completedChordsToJacobi ℚ (fun _ : Fin 3 => false)
        (CompletedChordAlgebra.ofDiagram ℚ lowFirst) ≠
      completedChordsToJacobi ℚ (fun _ : Fin 3 => false)
        (CompletedChordAlgebra.ofDiagram ℚ highFirst) := by
  intro h
  have h1 := congrArg (fun y => y.1 2) h
  simp only [] at h1
  rw [apply_lowFirst, apply_ofDiagram, if_pos (show 2 = highFirst.degree from rfl)] at h1
  refine SmallDiagram.of_stack_chord01_chord12_ne ℚ (h1.trans ?_)
  let fwd : {z // z ∈ Raw.points highFirst.chords} → Fin 2 ⊕ Fin 2 := fun z =>
    if z.1 = (1, 0) then Sum.inl 0 else if z.1 = (2, 0) then Sum.inl 1
      else if z.1 = (0, 0) then Sum.inr 0 else Sum.inr 1
  let bwd : Fin 2 ⊕ Fin 2 → {z // z ∈ Raw.points highFirst.chords} := Sum.elim
    ![⟨(1, 0), by decide⟩, ⟨(2, 0), by decide⟩] ![⟨(0, 0), by decide⟩, ⟨(1, 1), by decide⟩]
  let e : {z // z ∈ Raw.points highFirst.chords} ≃ Fin 2 ⊕ Fin 2 :=
    ⟨fwd, bwd, by decide, by decide⟩
  refine (TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := chordTangle highFirst)
    (E := (strandChord (1 : Fin 3) 2).stack (strandChord 0 1))
    (Equiv.equivOfIsEmpty (Fin 0) (Empty ⊕ Empty)) e ?_ ?_)).symm
  · rintro (⟨v, _⟩ | z)
    · exact v.elim0
    · change _ = Sum.inr (e (partner z))
      have key : ∀ a : {z // z ∈ Raw.points highFirst.chords},
          ∃ b, s(a.1, b.1) ∈ highFirst.chords ∧
            ((strandChord (1 : Fin 3) 2).stack (strandChord 0 1)).graph.pair (Sum.inr (fwd a)) =
              Sum.inr (fwd b) := by
        intro a
        refine ⟨bwd (Sum.map (Equiv.swap 0 1) (Equiv.swap 0 1) (fwd a)), ?_, ?_⟩
        · revert a; decide
        · rw [show fwd (bwd _) = _ from e.apply_symm_apply _]
          rcases fwd a with l | l <;> fin_cases l <;> rfl
      obtain ⟨b, hb, he⟩ := key z
      rw [partner_eq highFirst.isValid_chords hb]
      exact he
  · intro x
    refine SiteKind.SameLegs.of_eq _ ?_
    change _ = (sortByHeight (fun z : {z // z ∈ Raw.points highFirst.chords} => z.1) x).map e
    have h : sortByHeight (fun z : {z // z ∈ Raw.points highFirst.chords} => z.1) x =
        ![[⟨(0, 0), by decide⟩], [⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩],
          [⟨(2, 0), by decide⟩]] x :=
      eq_of_increasing (pairwise_sortByHeight Subtype.val_injective _)
        (by revert x; decide) fun a => by rw [mem_sortByHeight]; revert a x; decide
    rw [h]
    fin_cases x <;> rfl

/-- Two chords between two strands, which do not cross. -/
def parallelChords : StrandChord.Diagram (Fin 2) where
  chords := {s((0, 0), (1, 0)), s((0, 1), (1, 1))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- Two chords between two strands, which cross. -/
def crossedChords : StrandChord.Diagram (Fin 2) where
  chords := {s((0, 0), (1, 1)), s((0, 1), (1, 0))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- **An interval and a circle**: two chords between them may cross or not, as only the ends on
the interval are ordered. -/
theorem parallelChords_eq_crossedChords :
    completedChordsToJacobi R ![false, true]
        (CompletedChordAlgebra.ofDiagram R parallelChords) =
      completedChordsToJacobi R ![false, true]
        (CompletedChordAlgebra.ofDiagram R crossedChords) := by
  refine Subtype.ext (funext fun d => ?_)
  rw [apply_ofDiagram, apply_ofDiagram,
    show crossedChords.degree = parallelChords.degree from rfl]
  refine if_congr Iff.rfl (TangleSpace.of_iso ?_) rfl
  let flip : ∀ z : Fin 2 × ℕ, Fin 2 × ℕ := fun z => if z.1 = 1 then (1, 1 - z.2) else z
  let fwd : {z // z ∈ Raw.points crossedChords.chords} →
      {z // z ∈ Raw.points parallelChords.chords} := fun z => ⟨flip z.1, by revert z; decide⟩
  let bwd : {z // z ∈ Raw.points parallelChords.chords} →
      {z // z ∈ Raw.points crossedChords.chords} := fun z => ⟨flip z.1, by revert z; decide⟩
  let e : {z // z ∈ Raw.points crossedChords.chords} ≃
      {z // z ∈ Raw.points parallelChords.chords} := ⟨fwd, bwd, by decide, by decide⟩
  refine TangleDiagram.Iso.of_pair (D := chordTangle crossedChords)
    (E := chordTangle parallelChords) (Equiv.refl (Fin 0)) e ?_ ?_
  · rintro (⟨v, _⟩ | z)
    · exact v.elim0
    · change Sum.inr (partner (e z)) = Sum.inr (e (partner z))
      congr 1
      refine partner_eq parallelChords.isValid_chords ?_
      have key : ∀ a b : {z // z ∈ Raw.points crossedChords.chords},
          s(a.1, b.1) ∈ crossedChords.chords →
            s((fwd a).1, (fwd b).1) ∈ parallelChords.chords := by decide
      exact key z (partner z) (mk_partner_mem z)
  · have h1 : ∀ x, sortByHeight (fun z : {z // z ∈ Raw.points crossedChords.chords} => z.1) x =
        ![[⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩],
          [⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩]] x := fun x =>
      eq_of_increasing (pairwise_sortByHeight Subtype.val_injective _)
        (by revert x; decide) fun a => by rw [mem_sortByHeight]; revert a x; decide
    have h2 : ∀ x, sortByHeight (fun z : {z // z ∈ Raw.points parallelChords.chords} => z.1) x =
        ![[⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩],
          [⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩]] x := fun x =>
      eq_of_increasing (pairwise_sortByHeight Subtype.val_injective _)
        (by revert x; decide) fun a => by rw [mem_sortByHeight]; revert a x; decide
    intro x
    fin_cases x
    · change sortByHeight (fun z : {z // z ∈ Raw.points parallelChords.chords} => z.1) (0 : Fin 2) =
        (sortByHeight (fun z : {z // z ∈ Raw.points crossedChords.chords} => z.1) (0 : Fin 2)).map e
      rw [h1, h2]
      rfl
    · change (sortByHeight (fun z : {z // z ∈ Raw.points parallelChords.chords} => z.1) (1 : Fin 2)) ~r
        (sortByHeight (fun z : {z // z ∈ Raw.points crossedChords.chords} => z.1) (1 : Fin 2)).map e
      rw [h1, h2]
      exact ⟨1, rfl⟩

/-- A diagram without trivalent vertices is the diagram of a chord diagram of the same degree. -/
theorem exists_iso_chordTangle (κ : X → SiteKind) (E : TangleDiagram X) (hE : IsEmpty E.V) :
    ∃ D : StrandChord.Diagram X, D.degree = E.degree ∧
      TangleSpace.of R κ (chordTangle D) = TangleSpace.of R κ E := by
  classical
  have hex : ∀ l : E.L, ∃ m : E.L, E.graph.pair (Sum.inr l) = Sum.inr m := by
    intro l
    rcases h : E.graph.pair (Sum.inr l) with ⟨v, _⟩ | m
    · exact isEmptyElim v
    · exact ⟨m, rfl⟩
  choose τ hτ using hex
  have hinv : Function.Involutive τ := by
    intro l
    have h := E.graph.pair_pair (Sum.inr l)
    rw [hτ, hτ] at h
    exact Sum.inr_injective h
  have hne : ∀ l, τ l ≠ l := by
    intro l h
    have h' := hτ l
    rw [h] at h'
    exact E.graph.pair_ne _ h'
  choose site hsite using E.legs_cover
  let key : E.L → X × ℕ := fun l => (site l, (E.legs (site l)).idxOf l)
  have hkey : Function.Injective key := by
    intro a b h
    have h1 : site a = site b := congrArg Prod.fst h
    have h2 : (E.legs (site a)).idxOf a = (E.legs (site b)).idxOf b := congrArg Prod.snd h
    rw [h1] at h2
    exact (List.idxOf_inj (h1 ▸ hsite a)).mp h2
  let T : Finset (Sym2 (X × ℕ)) := Finset.univ.image fun a => s(key a, key (τ a))
  have hT : Raw.IsValid T := by
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc
      rw [Sym2.mk_isDiag_iff]
      exact fun h => hne a (hkey h).symm
    · intro c hc c' hc' hcc'
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hc'
      rw [Finset.disjoint_left]
      intro z hz hz'
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz hz'
      apply hcc'
      rcases hz with rfl | rfl <;> rcases hz' with h | h <;> have := hkey h
      · rw [this]
      · rw [this, hinv, Sym2.eq_swap]
      · rw [← this, hinv, Sym2.eq_swap]
      · rw [hinv.injective this]
  have hiso := chordTangle_ofRaw_iso hinv hne hkey hT
    (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) (fun z hz => by
      obtain ⟨c, hc, hzc⟩ := Raw.mem_points.mp hz
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc
      rcases Sym2.mem_iff.mp hzc with rfl | rfl
      · exact ⟨a, rfl⟩
      · exact ⟨τ a, rfl⟩) κ
  have hE' : TangleDiagram.Iso κ E (placedTangle key τ hinv hne) := by
    refine TangleDiagram.Iso.of_pair (E := placedTangle key τ hinv hne)
      (Equiv.equivOfIsEmpty E.V (Fin 0)) (Equiv.refl E.L) ?_ ?_
    · rintro (⟨v, _⟩ | l)
      · exact isEmptyElim v
      · rw [hτ]
        rfl
    · intro x
      refine SiteKind.SameLegs.of_eq _ ?_
      change sortByHeight key x = (E.legs x).map id
      rw [List.map_id]
      have hx : ∀ a, a ∈ E.legs x → site a = x := fun a ha => by
        by_contra h
        exact E.legs_disjoint _ _ h (hsite a) ha
      refine eq_of_increasing (key := key) (pairwise_sortByHeight hkey x) ?_ ?_
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        show (E.legs (site (E.legs x)[i])).idxOf _ < (E.legs (site (E.legs x)[j])).idxOf _
        rw [hx _ (List.getElem_mem hi), hx _ (List.getElem_mem hj),
          (E.legs_nodup x).idxOf_getElem i hi, (E.legs_nodup x).idxOf_getElem j hj]
        exact hij
      · intro a
        rw [mem_sortByHeight]
        exact ⟨fun h => by rw [show x = site a from h.symm]; exact hsite a, hx a⟩
  have heq := (TangleSpace.of_iso (k := R) hiso).trans (TangleSpace.of_iso (k := R) hE')
  refine ⟨StrandChord.Diagram.ofRaw T, ?_, heq⟩
  obtain ⟨f, g, -, -⟩ := hiso
  obtain ⟨f', g', -, -⟩ := hE'
  rw [← degree_chordTangle]
  change (Fintype.card _ + Fintype.card _) / 2 = (Fintype.card _ + Fintype.card _) / 2
  rw [← Fintype.card_congr f, ← Fintype.card_congr g, ← Fintype.card_congr f',
    ← Fintype.card_congr g']

/-- **In each degree the diagrams are combinations of chord diagrams with as many chords**, so
every series of diagrams on the skeleton comes from one of chord diagrams. -/
theorem completedChordsToJacobi_surjective :
    Function.Surjective (completedChordsToJacobi R closed) := by
  intro y
  have key : ∀ d, ∀ v ∈ TangleSpace.degreePart R (skeletonKinds closed) d,
      ∃ a ∈ ChordAlgebra.degreePart R X d, chordsToJacobi R closed a = v := by
    intro d v hv
    suffices h : TangleSpace.degreePart R (skeletonKinds closed) d ≤
        (ChordAlgebra.degreePart R X d).map (chordsToJacobi R closed) by
      exact Submodule.mem_map.mp (h hv)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    refine Submodule.span_le.mpr ?_
      (TangleSpace.of_mem_span_isEmpty_degree (skeletonKinds_interval_or_circle closed) D)
    rintro _ ⟨E, hE, hdeg, rfl⟩
    obtain ⟨C, hC, he⟩ := exists_iso_chordTangle R (skeletonKinds closed) E hE
    exact ⟨ChordAlgebra.of R X C, Submodule.subset_span ⟨C, (hC.trans hdeg).trans hD, rfl⟩,
      (chordsToJacobi_of R closed C).trans he⟩
  choose a ha hav using fun d => key d (y.1 d) (y.2 d)
  refine ⟨⟨PowerSeries.mk a, fun d => by rw [PowerSeries.coeff_mk]; exact ha d⟩,
    Subtype.ext (funext fun d => ?_)⟩
  rw [completedChordsToJacobi_apply]
  refine Eq.trans ?_ (hav d)
  exact congrArg _ (PowerSeries.coeff_mk d a)

open Jacobi.SmallDiagram (strandChord) in
/-- **A chord from an interval to a circle is the edge between them**, with coefficient `1`. -/
theorem apply_oneChord_circle :
      (completedChordsToJacobi R ![false, true]
          (CompletedChordAlgebra.ofDiagram R oneChord)).1 1 =
        TangleSpace.of R (skeletonKinds ![false, true]) (strandChord (0 : Fin 2) 1) := by
  rw [apply_ofDiagram, if_pos (show 1 = oneChord.degree from rfl)]
  let fwd : {z // z ∈ Raw.points oneChord.chords} → Fin 2 := fun z => z.1.1
  let bwd : Fin 2 → {z // z ∈ Raw.points oneChord.chords} := fun i => ⟨(i, 0), by revert i; decide⟩
  let e : {z // z ∈ Raw.points oneChord.chords} ≃ Fin 2 := ⟨fwd, bwd, by decide, by decide⟩
  refine (TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := chordTangle oneChord)
    (E := strandChord (0 : Fin 2) 1) (Equiv.equivOfIsEmpty (Fin 0) Empty) e ?_ ?_)).symm
  · rintro (⟨v, _⟩ | z)
    · exact v.elim0
    · change _ = Sum.inr (e (partner z))
      have key : ∀ a : {z // z ∈ Raw.points oneChord.chords},
          ∃ b, s(a.1, b.1) ∈ oneChord.chords ∧
            (strandChord (0 : Fin 2) 1).graph.pair (Sum.inr (fwd a)) = Sum.inr (fwd b) := by
        intro a
        refine ⟨bwd (Equiv.swap 0 1 (fwd a)), ?_, ?_⟩
        · revert a; decide
        · change _ = Sum.inr (Equiv.swap (0 : Fin 2) 1 (fwd a))
          generalize fwd a = i
          fin_cases i <;> rfl
      obtain ⟨b, hb, he⟩ := key z
      rw [partner_eq oneChord.isValid_chords hb]
      exact he
  · intro x
    refine SiteKind.SameLegs.of_eq _ ?_
    change _ = (sortByHeight (fun z : {z // z ∈ Raw.points oneChord.chords} => z.1) x).map e
    have h : sortByHeight (fun z : {z // z ∈ Raw.points oneChord.chords} => z.1) x =
        ![[⟨(0, 0), by decide⟩], [⟨(1, 0), by decide⟩]] x :=
      eq_of_increasing (pairwise_sortByHeight Subtype.val_injective _)
        (by revert x; decide) fun a => by rw [mem_sortByHeight]; revert a x; decide
    rw [h]
    fin_cases x <;> rfl

end FiniteTypeFoundations.ChordMapSanity

end
