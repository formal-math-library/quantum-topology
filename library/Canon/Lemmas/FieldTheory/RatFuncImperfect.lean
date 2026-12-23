/-
The field of rational functions over a prime field is not perfect.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# An imperfect field

* `RatFunc.not_perfectField_zmod`: for a prime `p`, the field of rational functions in one
  variable over the field with `p` elements is not perfect, because the variable is not a
  `p`-th power: the degree of a `p`-th power is divisible by `p`.
-/

namespace RatFunc

/-- The degree of a power of a nonzero rational function. -/
theorem intDegree_pow_of_ne_zero {K : Type*} [Field K] {f : RatFunc K} (hf : f ≠ 0) (n : ℕ) :
    (f ^ n).intDegree = n * f.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hf) hf, ih]
    push_cast
    ring

/-- For a prime `p`, the field of rational functions in one variable over the field with `p`
elements is not perfect: the variable is not a `p`-th power. -/
theorem not_perfectField_zmod (p : ℕ) [Fact p.Prime] : ¬ PerfectField (RatFunc (ZMod p)) := by
  intro h
  have hp : PerfectRing (RatFunc (ZMod p)) p := inferInstance
  obtain ⟨f, hf⟩ := (PerfectRing.bijective_frobenius (R := RatFunc (ZMod p)) (p := p)).2 RatFunc.X
  have hf' : f ^ p = RatFunc.X := hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [zero_pow (Fact.out : p.Prime).ne_zero] at hf'
    exact RatFunc.X_ne_zero hf'.symm
  have h1 := congrArg RatFunc.intDegree hf'
  rw [intDegree_pow_of_ne_zero hf0, RatFunc.intDegree_X] at h1
  have h2 : (p : ℤ) ∣ 1 := ⟨f.intDegree, h1.symm⟩
  have h3 : p ∣ 1 := by exact_mod_cast h2
  exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h3)

end RatFunc
