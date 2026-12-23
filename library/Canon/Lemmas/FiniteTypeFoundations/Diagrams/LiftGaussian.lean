import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PartialIntegral
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.LiftLinking

/-!
# The lift on intervals is as Gaussian as any lift

The struts of a lift along closed components are read on their chords, so if some lift of a series
whose coproduct is its square is Gaussian along them, then so is the lift on intervals, with the
same matrix.

## Main results

* `FiniteTypeFoundations.isGaussianAlong_canonicalLift_of_lift`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix StrandChord
open StrandChord.CompletedChordAlgebra (IsComulSquare)

variable {C S : Type} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

/-- **If some lift is Gaussian along `S`, so is the lift on intervals**, with the same matrix. -/
theorem isGaussianAlong_canonicalLift_of_lift {closed : C ⊕ S → Bool}
    {Y : CompletedChordAlgebra ℚ (C ⊕ S)} (hY : IsComulSquare ℚ Y)
    (h0 : (completedChordsToJacobi ℚ closed Y).1 0 = chordsToJacobi ℚ closed 1)
    {G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : C ⊕ S => SiteKind.asterisk))}
    (hG : IsSymmetrizedLift closed (completedChordsToJacobi ℚ closed Y) G) {L : Matrix S S ℚ}
    (hL : IsGaussianAlong L (ofOpenSeries (C ⊕ S) G)) :
    IsGaussianAlong L (ofOpenSeries (C ⊕ S) (canonicalLift Y)) := by
  let t := (completedChordsToJacobi ℚ closed Y).1 1
  let Λ : Matrix (C ⊕ S) (C ⊕ S) ℚ := Matrix.of fun a b =>
    (if a = b then 2 else 1) * TangleSpace.chordCount ℚ (skeletonKinds closed) a b t
  have hfeet : ∀ a b : C ⊕ S, TangleSpace.chordFeet a b = TangleSpace.chordFeet b a :=
    fun a b => funext fun z => Nat.add_comm _ _
  have hΛ : Λ.IsSymm := Matrix.IsSymm.ext fun a b => by
    simp only [Λ, Matrix.of_apply, TangleSpace.chordCount, hfeet a b, eq_comm (a := a)]
  have h := isGaussianAlong_canonicalLift_right hY hΛ closed fun a b => by
    simp only [Λ, Matrix.of_apply, t]
    split_ifs <;> ring
  convert h using 1
  ext a b
  have hcount := chordCount_eq_of_isGaussianAlong hG h0 hL a b
  simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Λ, t, hcount]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab]

end FiniteTypeFoundations

end
