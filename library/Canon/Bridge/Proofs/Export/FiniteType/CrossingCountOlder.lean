import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Export.FiniteType.CrossingCount
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Linking

/-!
# Crossing counts in the two parts of the library

The count of the crossings of two colours of a braid is the count of the older part of the library.

## Main results

* `Export.crossingCount_groupEquiv`
-/

noncomputable section

namespace Export

open Braid

variable {n : ℕ} {κ : Type*}

/-- The sum of the signed weights of the crossings of a word is the weighted exponent sum. -/
theorem crossingLabelSum_eq_weightedExponent {φ : κ → κ → ℤ} (hφ : ∀ x y, φ x y = φ y x)
    (w : List (Fin (n - 1) × Bool)) (lab : Fin n → κ) :
    Canon.BraidWord.crossingLabelSum φ w lab = weightedExponent φ w lab := by
  induction w generalizing lab with
  | nil => rfl
  | cons a w ih =>
    have h : Canon.BraidWord.labelBelow a lab = lab ∘ BraidGroup.adjSwap n a.1 := rfl
    rw [Canon.BraidWord.crossingLabelSum, weightedExponent_cons, h, ih]
    congr 1
    simp only [Canon.BraidGroup.left, Canon.BraidGroup.right, smul_eq_mul]
    cases a.2
    · simp [hφ]
    · simp

/-- The crossing counts agree. -/
theorem crossingCount_groupEquiv (β : Braid.BraidGroup n) (f : Fin n → κ) (z : Sym2 κ) :
    Canon.BraidGroup.crossingCount (Bridge.Braid.groupEquiv n β) f z =
      Export.crossingCount β f z := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, (BraidGroup.mk_surjective n β).choose = a := ⟨_, rfl⟩
  have hw : BraidGroup.mk n (FreeGroup.mk (FreeGroup.toWord a)) = β := by
    rw [FreeGroup.mk_toWord, ← ha]; exact (BraidGroup.mk_surjective n β).choose_spec
  rw [Export.crossingCount, ha]
  conv_lhs => rw [← hw, groupEquiv_mk]
  rw [Canon.BraidGroup.crossingCount_ofWord,
    crossingLabelSum_eq_weightedExponent (Canon.BraidGroup.pairIndicator_comm z)]
  rfl

end Export
