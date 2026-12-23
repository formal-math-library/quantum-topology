import Canon.Algebra.Ring.Elementary.Domain
import Mathlib.Algebra.Ring.Prod

namespace RingDomainWideningZeroDivisor

/-- The declaration at the instance: in the commutative semiring `ℕ × ℕ`, the element `(1, 0)`
is a zero divisor, since it is non-zero and `(1, 0) * (0, 1) = (0, 0)` with `(0, 1)` non-zero. -/
theorem isZeroDivisor_one_zero_nat_prod : IsZeroDivisor ((1, 0) : ℕ × ℕ) :=
  ⟨by decide, (0, 1), by decide, by decide⟩

/-- The source's assumption fails at the instance: in `ℕ × ℕ` the element `(1, 0)` has no
additive inverse, so `ℕ × ℕ`, with its own addition, is not a ring. -/
theorem not_exists_add_eq_zero_one_zero_nat_prod :
    ¬ ∃ x : ℕ × ℕ, (1, 0) + x = 0 := by
  rintro ⟨x, hx⟩
  have h := congrArg Prod.fst hx
  simp only [Prod.fst_add, Prod.fst_zero] at h
  omega

/-- The same failure, said of structures: no commutative ring structure on `ℕ × ℕ` has the
componentwise commutative semiring as its underlying semiring; the additive inverse of `(1, 0)`
that such a ring would carry cannot exist. -/
theorem not_exists_commRing_nat_prod :
    ¬ ∃ inst : CommRing (ℕ × ℕ), inst.toCommSemiring = Prod.instCommSemiring := by
  rintro ⟨inst, hinst⟩
  let n : ℕ × ℕ := inst.toNeg.neg (1, 0)
  have h1 := congrArg (fun S : CommSemiring (ℕ × ℕ) => S.toAdd.add (1, 0) n) hinst
  have h0 := congrArg (fun S : CommSemiring (ℕ × ℕ) => S.toZero.zero) hinst
  have h2 : inst.toCommSemiring.toAdd.add (1, 0) n = inst.toCommSemiring.toZero.zero :=
    @add_neg_cancel _ inst.toAddGroup (1, 0)
  exact not_exists_add_eq_zero_one_zero_nat_prod ⟨n, h1.symm.trans (h2.trans h0)⟩

/-- The printed case back: in the commutative ring `ℤ × ℤ` the element `(1, 0)` is a zero
divisor in the source's sense, with the same partner `(0, 1)`. -/
theorem isZeroDivisor_one_zero_int_prod : IsZeroDivisor ((1, 0) : ℤ × ℤ) :=
  ⟨by decide, (0, 1), by decide, by decide⟩

end RingDomainWideningZeroDivisor
