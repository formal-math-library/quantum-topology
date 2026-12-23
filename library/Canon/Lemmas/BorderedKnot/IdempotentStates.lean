/-
The basic idempotents of the algebra of a slice.
-/
import Canon.BorderedKnot.SliceAlgebra

/-!
# Basic idempotents

The idempotent states of a slice have elements in its algebra.  These are orthogonal idempotents
with sum one.

## Main result

* `BorderedKnot.idem_orthogonal`
-/

namespace BorderedKnot

open SliceAlgebra

/-- **The elements of the idempotent states are orthogonal idempotents with sum one.** -/
theorem idem_orthogonal {m k : ℕ} {S : Finset ℕ} :
    (∀ x y : IdemState m k, basisElem (PureElement.idem x : PureElement m k S) *
        basisElem (PureElement.idem y) = if x = y then basisElem (PureElement.idem x) else 0) ∧
      ∑ x : IdemState m k, basisElem (PureElement.idem x : PureElement m k S) = 1 := by
  refine ⟨fun x y => ?_, rfl⟩
  rw [mul_def, mulHom_basisElem, mul_idem, show (PureElement.idem (S := S) x).right = x from rfl]
  by_cases h : x = y
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

end BorderedKnot
