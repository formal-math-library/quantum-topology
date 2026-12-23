/-
The arc system of a reduced cyclic word with a local system.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.Count
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Words

/-!
# The arc system of a word

The letters of a reduced cyclic word are crossings, each with an end in the square that it enters
and one in the square that it leaves.  The arc after a letter joins them; its lower end is the one
on the side with the smaller position.

## Main definitions

* `BorderedFloer.CurvePairing.wordSystem`: the arc system of a word.

## Main statements

* `BorderedFloer.CurvePairing.isDefined_wordSystem`: its type D structure is the one of the word.
-/

namespace BorderedFloer.CurvePairing

open CurveUniqueness CurveClassification

/-- The transpose of an invertible matrix. -/
def transposeUnit {n : ℕ} (A : GL (Fin n) (ZMod 2)) : GL (Fin n) (ZMod 2) where
  val := A.1.transpose
  inv := (A⁻¹).1.transpose
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

variable {k n : ℕ} (w : Fin (k + 1) → ZMod 4)

/-- The arc after the letter `i` goes from a lower side to a higher one in its direction. -/
def isRising (i : Fin (k + 1)) : Bool :=
  decide (inSide (w i) < outSide (w (i + 1)))

/-- The ends of the arcs as ends of letters: `true` is the end in the square that is entered. -/
def letterEnd : Fin (k + 1) × Bool ≃ Fin (k + 1) × Bool where
  toFun e := if e.2 = isRising w e.1 then (e.1 + 1, false) else (e.1, true)
  invFun z := if z.2 then (z.1, !isRising w z.1) else (z.1 - 1, isRising w (z.1 - 1))
  left_inv := by
    rintro ⟨p, x⟩
    by_cases h : x = isRising w p
    · simp [h]
    · simpa [h] using (Bool.eq_not_of_ne h).symm
  right_inv := by
    rintro ⟨i, b⟩
    cases b
    · simp
    · simp

/-- The side of an end of a letter. -/
def letterSide (z : Fin (k + 1) × Bool) : Fin 4 :=
  if z.2 then inSide (w z.1) else outSide (w z.1)

/-- The arc system of a reduced word with a local system. -/
abbrev wordSystem (hw : IsReducedWord w) (Φ : GL (Fin n) (ZMod 2)) : ArcSystem n where
  Pos := Fin (k + 1)
  Arc := Fin (k + 1)
  endpoint := letterEnd w
  endpoint_snd p x := by
    cases x <;> cases h : isRising w p <;> simp [letterEnd, h]
  side := letterSide w
  side_not i b := by
    cases b <;> simp only [letterSide, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true,
      if_false] <;> generalize w i = d <;> revert d <;> decide
  side_lt p := by
    have key : ∀ a b : ZMod 4, b ≠ a + 2 → inSide a ≠ outSide b := by decide
    by_cases h : inSide (w p) < outSide (w (p + 1))
    · simp [letterEnd, isRising, h, letterSide]
    · simpa [letterEnd, isRising, h, letterSide] using
        lt_of_le_of_ne (not_lt.1 h) (key _ _ (hw p)).symm
  link p := transposeUnit (if isRising w p then arcMatrix Φ p else (arcMatrix Φ p)⁻¹)

variable {w} (hw : IsReducedWord w) (Φ : GL (Fin n) (ZMod 2))

/-- The idempotent of a letter. -/
theorem idem_wordSystem (i : Fin (k + 1)) :
    (wordSystem w hw Φ).idem i = ((w i).val : ZMod 2) + 1 := by
  show sideIdem (outSide (w i)) = _
  generalize w i = d
  revert d
  decide

/-- The type D structure of a word is the one of its arc system. -/
theorem isDefined_wordSystem (N : TypeD (Fin (k + 1) × Fin n))
    (hidem : ∀ x, N.idem x = ((w x.1).val : ZMod 2) + 1) (hδ : N.δ = wordArrows w Φ) :
    (wordSystem w hw Φ).IsDefined N := by
  refine ⟨fun z => (hidem z).trans (idem_wordSystem hw Φ z.1).symm, fun z y s t => ?_⟩
  rw [hδ, coe_wordArrows hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : inSide (w i) < outSide (w (i + 1))
  · have h2 : ¬ (z.1 = i + 1 ∧ y.1 = i ∧ s = outSide (w (i + 1)) ∧ t = inSide (w i) ∧ s < t) := by
      rintro ⟨-, -, rfl, rfl, h'⟩
      exact h'.not_gt h
    rw [if_neg h2, add_zero]
    simp only [wordSystem, letterEnd, isRising, letterSide, h, decide_true, Equiv.coe_fn_mk,
      Bool.false_eq_true, if_false, if_true, transposeUnit, Matrix.transpose_apply]
    exact if_congr ⟨fun e => ⟨e.1, e.2.2.1, e.2.1, e.2.2.2.1⟩,
      fun e => ⟨e.1, e.2.2.1, e.2.1, e.2.2.2, by rw [e.2.1, e.2.2.2]; exact h⟩⟩ rfl rfl
  · have h1 : ¬ (z.1 = i ∧ y.1 = i + 1 ∧ s = inSide (w i) ∧ t = outSide (w (i + 1)) ∧ s < t) := by
      rintro ⟨-, -, rfl, rfl, h'⟩
      exact h h'
    have hlt : outSide (w (i + 1)) < inSide (w i) := by
      have key : ∀ a b : ZMod 4, b ≠ a + 2 → inSide a ≠ outSide b := by decide
      exact lt_of_le_of_ne (not_lt.1 h) (key _ _ (hw i)).symm
    rw [if_neg h1, zero_add]
    simp only [wordSystem, letterEnd, isRising, letterSide, h, decide_false, Equiv.coe_fn_mk,
      Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, transposeUnit,
      Matrix.transpose_apply]
    exact if_congr ⟨fun e => ⟨e.1, e.2.2.1, e.2.1, e.2.2.2.1⟩,
      fun e => ⟨e.1, e.2.2.1, e.2.1, e.2.2.2, by rw [e.2.1, e.2.2.2]; exact hlt⟩⟩ rfl rfl

/-- Forward along the word the arc leads to the next letter. -/
theorem across_wordSystem_true (i : Fin (k + 1)) :
    (wordSystem w hw Φ).across (i, true) = (i + 1, false) := by
  simp [ArcSystem.across, wordSystem, letterEnd]

/-- Backward along the word the arc leads to the previous letter. -/
theorem across_wordSystem_false (i : Fin (k + 1)) :
    (wordSystem w hw Φ).across (i, false) = (i - 1, true) := by
  simp [ArcSystem.across, wordSystem, letterEnd]

/-- The homology of the morphisms between the type D structures of two words. -/
theorem finrank_morphismHomology_words {k' n' : ℕ} {w' : Fin (k' + 1) → ZMod 4}
    (hw' : IsReducedWord w') (Φ' : GL (Fin n') (ZMod 2))
    (N : TypeD (Fin (k + 1) × Fin n)) (hidem : ∀ x, N.idem x = ((w x.1).val : ZMod 2) + 1)
    (hδ : N.δ = wordArrows w Φ)
    (N' : TypeD (Fin (k' + 1) × Fin n')) (hidem' : ∀ x, N'.idem x = ((w' x.1).val : ZMod 2) + 1)
    (hδ' : N'.δ = wordArrows w' Φ') :
    Module.finrank (ZMod 2) (homology (morphismDiff N N')) =
      (Nat.card ((wordSystem w hw Φ).CrossingPair (wordSystem w' hw' Φ')) +
          Nat.card ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).LinkedStart) *
          (n * n') +
        2 * ∑ᶠ c, Module.finrank (ZMod 2)
          (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).fixed c) :=
  ArcSystem.finrank_morphismHomology (B := wordSystem w hw Φ) (B' := wordSystem w' hw' Φ')
    (N := N) (N' := N') (isDefined_wordSystem hw Φ N hidem hδ)
    (isDefined_wordSystem hw' Φ' N' hidem' hδ')

end BorderedFloer.CurvePairing
