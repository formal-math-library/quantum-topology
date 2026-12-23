/-
Tests for second Reidemeister moves as steps of movies.
-/
import Canon.BarNatan.Movie.Sanity
import Canon.BarNatan.MovieCode
import Canon.ClarkMorrisonWalker.StepMap
import Canon.Export.LinkHom.SecondMove
import Canon.Lemmas.BarNatan.MovieDegree
import Canon.Lemmas.Export.LinkHom.ClosedStrands

/-!
# Tests for second Reidemeister moves

* Two circles are poked one under the other, whatever the directions of the two strands.
* A second move makes one positive and one negative crossing, and both diagrams draw one tangle.
* Pulling strands apart and renumbering are no second moves.
-/

namespace Export.SecondMoveSanity

open BarNatan CategoryTheory ClosedStrands
open BarNatan.MovieSanity (passages)
open BarNatan.OrientedTangleDiagram (bigon parallel)

/-- The pictures in the disk: two strands, which before the move do not meet.  After it the strand
from the end `0` passes over the one from the end `1` at both crossings, which have opposite
signs. -/
theorem pieces (a c : Bool) :
    passages (parallel a c).toTangleDiagram 0 = [] ∧
      passages (parallel a c).toTangleDiagram 1 = [] ∧
      passages (bigon a c).toTangleDiagram 0 = [(0, true), (1, true)] ∧
      passages (bigon a c).toTangleDiagram 1 = [(0, false), (1, false)] ∧
      (parallel a c).numPositive = 0 ∧ (parallel a c).numNegative = 0 ∧
      (bigon a c).numPositive = 1 ∧ (bigon a c).numNegative = 1 := by
  cases a <;> cases c <;> decide +kernel

set_option synthInstance.maxSize 1024 in
/-- All four choices of directions occur: two circles can be poked one under the other at strands
that run in any directions, and two crossings of opposite signs arise. -/
theorem exists_closedStrands (a c : Bool) :
    ∃ (X Y : OrientedTangleDiagram []) (σ : MovieStep X Y) (τ : MovieStep Y X),
      IsSecondMove σ τ ∧ madeBigon σ = some (a, c) ∧ X.numCrossings = 0 ∧ X.arcs.loops = 2 ∧
        Y.numPositive = 1 ∧ Y.numNegative = 1 := by
  obtain ⟨_, J, ν, hJ⟩ := exists_numbering (parallel a c)
  obtain ⟨_, J', ν', hJ'⟩ := exists_numbering (bigon a c)
  refine ⟨_, _, _, _, .poke a c (code a c) others J ν hJ J' ν' hJ', rfl, rfl, ?_, ?_, ?_⟩
  · show (code a c).toPlanarArcCode.toArcDiagram.loops +
      ∑ i, (withActive (parallel a c) others i).arcs.loops +
        Fintype.card ((code a c).SeamLoop (withActive (parallel a c) others)) = 2
    cases a <;> cases c <;> decide +kernel
  · rw [numPositive_composite_withActive]
    exact (pieces a c).2.2.2.2.2.2.1
  · rw [(code a c).numNegative_composite_withActive]
    exact (pieces a c).2.2.2.2.2.2.2

section

variable {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}

/-- A second move makes two crossings, one positive and one negative, and so keeps the writhe. -/
theorem numPositive_eq (H : IsSecondMove σ τ) :
    Y.numPositive = X.numPositive + 1 ∧ Y.numNegative = X.numNegative + 1 := by
  obtain ⟨a, c, D, T, J, ν, hJ, J', ν', hJ'⟩ := H
  obtain ⟨-, -, -, -, h₁, h₂, h₃, h₄⟩ := pieces a c
  rw [numPositive_composite_withActive, numPositive_composite_withActive,
    D.numNegative_composite_withActive, D.numNegative_composite_withActive, h₁, h₂, h₃, h₄]
  omega

/-- The two diagrams of a second move draw the same oriented tangle, and so have equally many closed
components. -/
theorem mk_eq_mk (H : IsSecondMove σ τ) : OrientedTangle.mk X = OrientedTangle.mk Y ∧
    X.toTangleDiagram.numClosed = Y.toTangleDiagram.numClosed := by
  have h : OrientedTangle.mk X = OrientedTangle.mk Y :=
    MovieSanity.mk_eq_of_movieStep σ (by cases H; rfl)
  exact ⟨h, congrArg OrientedTangle.numClosed h⟩

/-- The crossings of a diagram are counted disk by disk. -/
theorem sum_numCrossings {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    {L L' : OrientedTangleDiagram s₀} {n : ℕ} (h : L'.numCrossings = L.numCrossings + n)
    (T : ∀ j, OrientedTangleDiagram (ss j)) :
    ∑ i, (withActive L' T i).numCrossings = ∑ i, (withActive L T i).numCrossings + n := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  show L'.numCrossings + ∑ j, (T j).numCrossings = L.numCrossings + ∑ j, (T j).numCrossings + n
  omega

/-- The move makes two crossings, and both steps are Reidemeister moves. -/
theorem numCrossings_eq (H : IsSecondMove σ τ) : Y.numCrossings = X.numCrossings + 2 ∧
    σ.toKnot.kind = .reidemeister ∧ τ.toKnot.kind = .reidemeister := by
  obtain ⟨a, c, D, T, J, ν, hJ, J', ν', hJ'⟩ := H
  exact ⟨sum_numCrossings (L := parallel a c) (L' := bigon a c) rfl T, rfl, rfl⟩

/-- The direction is part of the notion: the steps cannot be exchanged. -/
theorem not_swapped (H : IsSecondMove σ τ) : ¬ IsSecondMove τ σ := fun H' => by
  have h₁ := (numCrossings_eq H).1
  have h₂ := (numCrossings_eq H').1
  omega

/-- A renumbering is no second move. -/
theorem not_relabel (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
    (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
    (hr : X.IsRelabelling Y e r π) (τ : MovieStep Y X) :
    ¬ IsSecondMove (.relabel e r π hr) τ := fun H => by
  have h := (numCrossings_eq H).1
  have h' := Fintype.card_congr e
  simp only [Fintype.card_fin] at h'
  omega

/-- The maps of the pulling apart are the homotopy inverses of those of the poke. -/
theorem isStepMap_back {R : Type} [CommRing R] {ω : Rˣ} (H : IsSecondMove σ τ)
    (ψ : ClarkMorrisonWalker.recordComplex R ω Y ⟶ ClarkMorrisonWalker.recordComplex R ω X) :
    ClarkMorrisonWalker.IsStepMap τ ψ ↔ (ω : R) ^ 2 = -1 ∧ ∃ e : HomotopyEquiv _ _,
      e.hom = ψ ∧ ClarkMorrisonWalker.IsStepMap σ e.inv := by
  cases H
  exact ⟨fun ⟨hω, e, he, hi⟩ => ⟨hω, e, he, hω, hi⟩, fun ⟨hω, e, he, _, hi⟩ => ⟨hω, e, he, hi⟩⟩

end

end Export.SecondMoveSanity
