/-
Categorified Jones–Wenzl projectors absorb braids.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.LetterMoves
import Canon.Lemmas.BarNatan.JonesWenzl.TwistSummands
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness

/-!
# Projectors absorb braids

Let `C` be a complex of tangles over a nonzero ring that is bounded above and contractible under
turnbacks, such as a categorified Jones–Wenzl projector.  A braid stacked on top of `C` or below it
gives a complex homotopy equivalent to `C`.  No shift is needed when the complex of a crossing of
either kind is normalised so that its vertical smoothing is unshifted in degree `0`.

* `Checks.ProjectorBraids.nonempty_homotopyEquiv_stack`: `C ⊗ β ≃ C` and `β ⊗ C ≃ C` for every word
  `β` in the crossings of both kinds.
-/

open CategoryTheory BarNatan

namespace Checks.ProjectorBraids

variable {R : Type} [CommRing R] [Nontrivial R] {n : ℕ}

/-- A crossing of either kind is absorbed on either side. -/
theorem mk_mul_signedLetter {C : BddTangleComplex R n}
    (hC : IsContractibleUnderTurnbacks (Or.inl rfl) C.1 C.2) (a : Fin (n - 1) × Bool) :
    StackClass.mk C * StackClass.mk (signedLetter R a) = StackClass.mk C ∧
      StackClass.mk (signedLetter R a) * StackClass.mk C = StackClass.mk C := by
  obtain ⟨i, o⟩ := a
  have h : StackClass.mk C * StackClass.mk (signedLetter R (i, true)) = StackClass.mk C ∧
      StackClass.mk (signedLetter R (i, true)) * StackClass.mk C = StackClass.mk C := by
    have hpos : ∀ p, 0 < p → Limits.IsZero ((crossingComplex R (n := n) i (by omega)).X p) :=
      fun p hp => HomologicalComplex.isZero_double_X _ _ p (by omega) (by omega)
    obtain ⟨⟨p, z⟩, hp, hs, hz, hy⟩ := exists_identity_crossingComplex R (n := n) i (by omega)
    obtain rfl : p = 0 := hp
    exact ⟨StackClass.mk_eq_mk.2 (nonempty_homotopyEquiv_stack_of_cup (Or.inl rfl) C.2
        hC.2 (boundedAbove_crossingComplex R i _) hpos
        ⟨z, hs, hz, fun y hne => (hy y hne).2⟩),
      StackClass.mk_eq_mk.2 (nonempty_homotopyEquiv_stack_of_cap (Or.inl rfl) C.2
        hC.1 (boundedAbove_crossingComplex R i _) hpos
        ⟨z, hs, hz, fun y hne => (hy y hne).2⟩)⟩
  have h₁ : StackClass.mk (signedLetter R (i, true)) * StackClass.mk (signedLetter R (i, false)) =
    1 := signedLetter_cancel i true
  have h₂ : StackClass.mk (signedLetter R (i, false)) * StackClass.mk (signedLetter R (i, true)) =
    1 := signedLetter_cancel i false
  cases o
  · constructor
    · conv_lhs => rw [← h.1, mul_assoc, h₁, mul_one]
    · conv_lhs => rw [← h.2, ← mul_assoc, h₂, one_mul]
  · exact h

/-- **Projectors absorb braids.**  A complex contractible under turnbacks is homotopy equivalent to
its stack with any word in the crossings of both kinds, on either side. -/
theorem nonempty_homotopyEquiv_stack {C : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ}
    {hb : boundedAbove C} (hC : IsContractibleUnderTurnbacks (Or.inl rfl) C hb)
    (w : List (Fin (n - 1) × Bool)) :
    Nonempty (HomotopyEquiv (stackComplex (Or.inl rfl) C (signedWord R w).1 hb
        (signedWord R w).2) C) ∧
      Nonempty (HomotopyEquiv (stackComplex (Or.inl rfl) (signedWord R w).1 C (signedWord R w).2
        hb) C) := by
  let X : BddTangleComplex R n := ⟨C, hb⟩
  have h : StackClass.mk X * StackClass.mk (signedWord R w) = StackClass.mk X ∧
      StackClass.mk (signedWord R w) * StackClass.mk X = StackClass.mk X := by
    induction w with
    | nil => exact ⟨mul_one _, one_mul _⟩
    | cons a w ih =>
      obtain ⟨h₁, h₂⟩ := mk_mul_signedLetter (C := X) hC a
      rw [signedWord, StackClass.mk_stack, ← mul_assoc, h₁, mul_assoc, ih.2, h₂]
      exact ⟨ih.1, rfl⟩
  exact ⟨StackClass.mk_eq_mk.1 h.1, StackClass.mk_eq_mk.1 h.2⟩

end Checks.ProjectorBraids
