/-
An instance of the configuration of the second Reidemeister move in the proof of Lee.
-/
import Canon.Khovanov.ReidemeisterII.Proofs
import Canon.Diagram.Witnesses.Moves
import Canon.Lemmas.Diagram.LoopsAmong

/-!
# An instance of Lee's configuration of the second Reidemeister move

`KhovanovB.homology_reidemeisterII` is stated for a second Reidemeister move in a special position
on the code of the diagram with the two new crossings: the crossings `b` and `a` of the move come
first, in this order, and the darts `a` and `b` are the ends of the two sides of the face with
two sides, `a` on the over strand.  This file shows that the diagram of the unknot with two
crossings, `Diagram.Example.twoCrossingUnknot`, is in this position, whichever direction is given
to the round circle that is left when the two crossings are removed, and applies the theorem to
it.

## Main definitions and results

* `KhovanovB.Example.smoothedTwoCrossingUnknotOriented`: the round circle left when the first
  crossing of `twoCrossingUnknot` is replaced by its 1-smoothing and the second one by its
  0-smoothing, with a direction.
* `KhovanovB.Example.isOrientedMove_smoothedTwoCrossingUnknot`: the second move from this circle
  to the diagram with two crossings, with directions.
* `KhovanovB.Example.exists_splitting_twoCrossingUnknot`: all the hypotheses of
  `KhovanovB.homology_reidemeisterII` hold for it; so the chains of the diagram with two crossings
  split into three subcomplexes, the last two acyclic, and its Khovanov homology is that of the
  round circle.
-/

namespace KhovanovB

namespace Example

open Diagram Diagram.Example

/-- The code left when the first crossing of `Diagram.Example.twoCrossingUnknot` is replaced by
its 1-smoothing and the second one by its 0-smoothing, with the direction `dir` on its component
without crossings. -/
def smoothedTwoCrossingUnknotOriented (dir : Bool) : Σ D : PD, D.Orientation :=
  ⟨(twoCrossingUnknot.resolve (0 : Fin 2) true).resolve (0 : Fin 1) false,
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => dir⟩⟩

/-- The code `smoothedTwoCrossingUnknotOriented` is a round circle: it has no crossing and one
component. -/
theorem smoothedTwoCrossingUnknotOriented_fst (dir : Bool) :
    (smoothedTwoCrossingUnknotOriented dir).1.numCrossings = 0 ∧
      (smoothedTwoCrossingUnknotOriented dir).1.loops = 1 :=
  ⟨rfl, rfl⟩

/-- The second move from the round circle to `twoCrossingUnknot`, with directions: the two
strands run in opposite directions along the two sides of the new face, and the new crossing that
the upper strand meets first is negative. -/
theorem isOrientedMove_smoothedTwoCrossingUnknot (dir : Bool) :
    PD.IsOrientedMove (.inr (.inl (false, false))) (smoothedTwoCrossingUnknotOriented dir)
      twoCrossingUnknotOriented := by
  revert dir
  decide

/-- Lee's configuration of the second move occurs: for `twoCrossingUnknot`, with `a` the dart `1`
of the second crossing and `b` the dart `0` of the first crossing, all the hypotheses of
`KhovanovB.homology_reidemeisterII` hold, for each direction of the round circle.  So the chains
of `twoCrossingUnknot` are the direct sum of three subcomplexes, of which the last two are
acyclic, and the Khovanov homology of `twoCrossingUnknot` is that of the round circle. -/
theorem exists_splitting_twoCrossingUnknot (R : Type) [CommRing R] (dir : Bool) :
    ∃ X : Fin 3 → Submodule R (EnhancedState twoCrossingUnknot → R),
      DirectSum.IsInternal X ∧
      (∀ k, X k ≤ (X k).comap (differential R twoCrossingUnknot)) ∧
      (∀ k, k ≠ 0 → ∀ i j : ℤ, ∀ x ∈ X k ⊓ bracketPiece R twoCrossingUnknot i j,
        differential R twoCrossingUnknot x = 0 →
        ∃ y ∈ X k ⊓ bracketPiece R twoCrossingUnknot (i - 1) j,
          differential R twoCrossingUnknot y = x) ∧
      ∀ i j : ℤ, Nonempty
        (homology R (smoothedTwoCrossingUnknotOriented dir).1
            (smoothedTwoCrossingUnknotOriented dir).2 i j ≃ₗ[R]
          homology R twoCrossingUnknotOriented.1 twoCrossingUnknotOriented.2 i j) := by
  obtain ⟨X₁, X₂, X₃, -, -, -, hX, hi, h₂, h₃, he⟩ :=
    homology_reidemeisterII_proved R twoCrossingUnknot
      (((1 : Fin 2), 1) : twoCrossingUnknot.Dart) (((0 : Fin 2), 0) : twoCrossingUnknot.Dart)
      (by decide) (by decide) (by decide) (by decide) rfl rfl (0 : Fin 1) rfl
      twoCrossingUnknotOriented.2 (smoothedTwoCrossingUnknotOriented dir).2
      (fun k => k.elim0) (false, false)
      (Or.inl ⟨isOrientedMove_smoothedTwoCrossingUnknot dir, PD.loopsAmong_of_loops_eq_zero rfl _⟩)
      _ rfl _ rfl _ rfl _ _ _ rfl rfl rfl
  refine ⟨![X₁, X₂, X₃], hi, fun k => (hX k).1, fun k hk => ?_, fun i j => ?_⟩
  · fin_cases k
    · exact absurd rfl hk
    · exact h₂
    · exact h₃
  · obtain ⟨e, -⟩ := he i j
    exact ⟨e⟩

end Example

end KhovanovB
