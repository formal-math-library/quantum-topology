import Canon.Braid.Pure
import Canon.Lemmas.Braid.LabelledExponent

/-!
# Weighted exponent sums with a pure first factor

When the first of two words spells a pure braid it leaves every label in its place, so the
weighted exponent sum of the product is the sum of those of the factors.

## Main results

* `Export.weightedExponent_append_of_pure`: additivity.
-/

namespace Export

open Braid

variable {ι : Type*} {n : ℕ}

/-- The weighted exponent sum is additive when the first word spells a pure braid. -/
theorem weightedExponent_append_of_pure (φ : ι → ι → ℤ) {u v : List (Fin (n - 1) × Bool)}
    (hu : BraidGroup.mk n (FreeGroup.mk u) ∈ PureBraidGroup n) (lab : Fin n → ι) :
    weightedExponent φ (u ++ v) lab = weightedExponent φ u lab + weightedExponent φ v lab := by
  rw [weightedExponent_append, strandPerm_eq_toPerm_inv, inv_inv,
    show BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk u)) = 1 from hu]
  rfl

/-- A word for a product that begins with a pure braid has the sum of the two weighted exponent
sums. -/
theorem weightedExponent_eq_add_of_pure (φ : ι → ι → ℤ)
    {u v w : List (Fin (n - 1) × Bool)}
    (hu : BraidGroup.mk n (FreeGroup.mk u) ∈ PureBraidGroup n)
    (hw : BraidGroup.mk n (FreeGroup.mk w) =
      BraidGroup.mk n (FreeGroup.mk u) * BraidGroup.mk n (FreeGroup.mk v)) (lab : Fin n → ι) :
    weightedExponent φ w lab = weightedExponent φ u lab + weightedExponent φ v lab := by
  rw [← weightedExponent_append_of_pure φ hu, ← map_mul, FreeGroup.mul_mk] at *
  exact weightedExponent_congr φ hw lab

end Export
