/-
The roots of the twentieth cyclotomic polynomial in characteristic five.
-/
import Canon.Lemmas.WRT.TracePresentation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# The twentieth cyclotomic polynomial in characteristic five

In characteristic `5` the twentieth cyclotomic polynomial is `(X ^ 2 + 1) ^ 4`.

## Main statements

* `ComplementaryLemmas.LinkTrace.isRoot_cyclotomic`: a square root of `-1` is a root.
-/

open Polynomial

namespace ComplementaryLemmas.LinkTrace

/-- In characteristic `5` a square root of `-1` is a root of the twentieth cyclotomic polynomial. -/
theorem isRoot_cyclotomic {F : Type*} [CommRing F] [CharP F 5] {A : Fˣ} (hA : A ^ 2 = -1) :
    (cyclotomic (4 * 5) F).IsRoot (A : F) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h : (cyclotomic (2 ^ (1 + 1)) F).IsRoot (A : F) :=
    (WRT.isRoot_cyclotomic_two_pow_succ_iff 1 _).2
      (eq_neg_iff_add_eq_zero.1 (by simpa using congrArg Units.val hA))
  rw [cyclotomic_mul_prime_eq_pow_of_not_dvd F (by norm_num), IsRoot.def, eval_pow]
  exact (congrArg (· ^ (5 - 1)) h).trans (zero_pow (by norm_num))

end ComplementaryLemmas.LinkTrace
