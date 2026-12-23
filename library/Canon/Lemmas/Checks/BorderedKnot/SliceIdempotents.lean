/-
The idempotents of the algebra of a slice, for every number of points and of occupied intervals.
-/
import Canon.BorderedKnot.SliceAlgebra
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The idempotents of the algebra of a slice

The idempotents of the states of a slice are orthogonal, linearly independent and sum to one, and
a pure element is killed by all of them but the two at its ends.  So they span a ring which is a
product of copies of the field with two elements, one for each state.
-/

namespace Checks.SliceIdempotents

open BorderedKnot SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- The idempotent of `x` keeps the pure elements that start at `x` and kills the others. -/
theorem idempotent_mul_basisElem (x : IdemState m k) (p : PureElement m k S) :
    (idempotent x * basisElem p : SliceAlgebra m k S) = if x = p.left then basisElem p else 0 := by
  classical
  rw [idempotent, mul_def, mulHom_basisElem, idem_mul]
  split_ifs <;> rfl

/-- The idempotent of `y` keeps the pure elements that end at `y` and kills the others. -/
theorem basisElem_mul_idempotent (p : PureElement m k S) (y : IdemState m k) :
    (basisElem p * idempotent y : SliceAlgebra m k S) =
      if p.right = y then basisElem p else 0 := by
  classical
  rw [idempotent, mul_def, mulHom_basisElem, mul_idem]
  split_ifs <;> rfl

/-- The idempotent of a state is its own square, and the idempotents of two different states have
the product zero. -/
theorem idempotent_mul_idempotent (x y : IdemState m k) :
    (idempotent x * idempotent y : SliceAlgebra m k S) = if x = y then idempotent x else 0 :=
  basisElem_mul_idempotent (PureElement.idem x) y

/-- The unit is the sum of the idempotents of all states. -/
theorem sum_idempotent : ∑ x : IdemState m k, (idempotent x : SliceAlgebra m k S) = 1 :=
  rfl

/-- The idempotents of the states are linearly independent. -/
theorem linearIndependent_idempotent :
    LinearIndependent SliceField fun x : IdemState m k => (idempotent x : SliceAlgebra m k S) :=
  (Finsupp.linearIndependent_single_one SliceField (PureElement m k S)).comp PureElement.idem
    fun _ _ h => congrArg PureElement.left h

end Checks.SliceIdempotents
