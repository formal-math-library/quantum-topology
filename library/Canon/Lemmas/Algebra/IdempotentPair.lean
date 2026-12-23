/-
Two idempotents of a ring and the element that compares them.
-/
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# The comparison element of two idempotents

For two idempotents `p` and `q` of a ring, the element `a = p q + (1 - p) (1 - q)` satisfies
`a q = p a`.  It is `1` for `p = q`; when it is invertible, its inverse carries `p` to `q`, in the
sense that `q a⁻¹ = a⁻¹ p`.  For two projections of a vector space that are close to each
other, this gives the isomorphism between their images which is used to trivialise the canonical
bundle of a Grassmannian near a plane.
-/

namespace IsIdempotentElem

variable {R : Type*} [Ring R] {p q : R}

/-- The comparison element of an idempotent with itself is `1`. -/
theorem mul_self_add_one_sub_mul_self (hp : IsIdempotentElem p) :
    p * p + (1 - p) * (1 - p) = 1 := by
  rw [hp.eq, hp.one_sub.eq, add_sub_cancel]

/-- The comparison element `a` of `p` and an idempotent `q` satisfies `a q = p q`. -/
theorem comparison_mul (hq : IsIdempotentElem q) :
    (p * q + (1 - p) * (1 - q)) * q = p * q := by
  have h : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.eq, sub_self]
  rw [add_mul, mul_assoc, hq.eq, mul_assoc, h, mul_zero, add_zero]

/-- The comparison element `a` of an idempotent `p` and `q` satisfies `p a = p q`. -/
theorem mul_comparison (hp : IsIdempotentElem p) :
    p * (p * q + (1 - p) * (1 - q)) = p * q := by
  have h : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp.eq, sub_self]
  rw [mul_add, ← mul_assoc, hp.eq, ← mul_assoc, h, zero_mul, add_zero]

/-- When the comparison element `a` of two idempotents `p` and `q` is invertible, its inverse
carries `p` to `q`: `q a⁻¹ = a⁻¹ p`. -/
theorem mul_inverse_comparison (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (h : IsUnit (p * q + (1 - p) * (1 - q))) :
    q * Ring.inverse (p * q + (1 - p) * (1 - q)) =
      Ring.inverse (p * q + (1 - p) * (1 - q)) * p := by
  have h1 := hq.comparison_mul (p := p)
  have h2 := hp.mul_comparison (q := q)
  generalize p * q + (1 - p) * (1 - q) = a at h h1 h2
  calc q * Ring.inverse a = Ring.inverse a * (a * q) * Ring.inverse a := by
        rw [← mul_assoc (Ring.inverse a), Ring.inverse_mul_cancel a h, one_mul]
    _ = Ring.inverse a * p * (a * Ring.inverse a) := by
        rw [h1, ← h2]
        simp only [mul_assoc]
    _ = Ring.inverse a * p := by rw [Ring.mul_inverse_cancel a h, mul_one]

end IsIdempotentElem
