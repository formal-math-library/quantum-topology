/-
The exponent sum of a braid word as a weighted exponent sum.
-/
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.LabelledExponent

/-!
# The weighted exponent sum for the weight one

## Main results

* `Braid.weightedExponent_one_eq_exponentSum`: for the weight `1` the weighted exponent sum of a
  word is the exponent sum of its braid.
-/

namespace Braid

variable {m : ℕ}

/-- The weighted exponent sum of a word for the weight `1` is its exponent sum. -/
theorem weightedExponent_one_eq_exponentSum {ι : Type*} (φ : ι → ι → ℤ) (hφ : ∀ x y, φ x y = 1)
    (w : List (Fin (m - 1) × Bool)) (lab : Fin m → ι) :
    weightedExponent φ w lab =
      Multiplicative.toAdd (BraidGroup.exponentSum m (BraidGroup.mk m (FreeGroup.mk w))) := by
  rw [BraidGroup.toAdd_exponentSum_mk]
  induction w generalizing lab with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨i, b⟩ := g
    cases b <;> simp [weightedExponent_cons, ih, hφ] <;> omega

end Braid
