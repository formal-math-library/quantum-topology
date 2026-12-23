import Canon.RingTheory.ClusterAlgebra.ExchangePattern
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Group.WithOne.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The polynomials of the rank two periodicity of finite type

For a pair of entries `p` and `-q` with `p * q` equal to `1`, `2` or `3` the exchange relations of
the coefficients along the long side of the polygon are governed by finitely many polynomials
`G n` in the two coefficients `a` and `b`, with `G n * G (n + 2) = m n + G (n + 1) ^ e n` for
monomials `m n`, where `e n` is `q` for even and `p` for odd `n`. They end at the polynomials
`1 + a * (1 + b) ^ q` and `1 + b` of the short side. They are written down here in an arbitrary
commutative semiring. A semifield of coefficients with a zero adjoined is such a semiring.

## Main declarations

* `Cluster.RankTwo.exists_table`: the polynomials.
* `Cluster.RankTwo.semiringWithZero`: a semifield of coefficients with a zero adjoined.
-/

namespace Cluster

namespace RankTwo

/-- The exponent at the step `n`: `q` for even and `p` for odd `n`. -/
def stepExp (p q : ℕ) (n : ℕ) : ℕ :=
  if Even n then q else p

/-- The exponents have period two. -/
@[simp]
theorem stepExp_add_two (p q n : ℕ) : stepExp p q (n + 2) = stepExp p q n := by
  simp [stepExp, Nat.even_add]

/-- The number of steps of the long side. -/
def stepCount (p q : ℕ) : ℕ :=
  if p * q = 1 then 3 else if p * q = 2 then 4 else 6

/-- The table of polynomials `G` and monomials `m` at two elements `a` and `b`. -/
structure Table {K : Type*} [CommSemiring K] (a b : K) (p q : ℕ) (G m : ℕ → K) : Prop where
  /-- The first polynomial is one. -/
  zero : G 0 = 1
  /-- The second polynomial is one. -/
  one : G 1 = 1
  /-- The first monomial. -/
  mono_zero : m 0 = a
  /-- The second monomial. -/
  mono_one : m 1 = a ^ p * b
  /-- The exchange relations. -/
  exchange : ∀ n < stepCount p q, G (n + 2) * G n = m n + G (n + 1) ^ stepExp p q n
  /-- The recursion of the monomials. -/
  mono : ∀ n, n + 2 < stepCount p q → m (n + 2) * m n = m (n + 1) ^ stepExp p q n
  /-- The last polynomial but one. -/
  last_fst : G (stepCount p q) = 1 + a * (1 + b) ^ q
  /-- The last polynomial. -/
  last_snd : G (stepCount p q + 1) = 1 + b

/-- The table exists for the five pairs of finite type. -/
theorem exists_table {K : Type*} [CommSemiring K] (a b : K) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p * q ≤ 3) : ∃ G m : ℕ → K, Table a b p q G m := by
  have hp3 : p ≤ 3 := le_trans (Nat.le_mul_of_pos_right p hq) hpq
  have hq3 : q ≤ 3 := le_trans (Nat.le_mul_of_pos_left q hp) hpq
  let L : List K → ℕ → K := fun l n => l.getD n 1
  rcases (by interval_cases p <;> interval_cases q <;> omega :
      (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨L [1, 1, 1 + a, 1 + a * (1 + b), 1 + b], L [a, a * b, b], ?_⟩
    refine ⟨rfl, rfl, ?_, ?_, fun n hn => ?_, fun n hn => ?_, ?_, ?_⟩
    case' refine_4 => replace hn := Nat.lt_sub_of_add_lt hn
    all_goals norm_num [stepCount, stepExp, L] at *
    all_goals (try subst hn)
    all_goals (try interval_cases n) <;> norm_num [Nat.even_iff] <;> ring
  · refine ⟨L [1, 1, 1 + a, 1 + a + a * b, 1 + a * (1 + b) ^ 2, 1 + b],
      L [a, a * b, a * b ^ 2, b], ?_⟩
    refine ⟨rfl, rfl, ?_, ?_, fun n hn => ?_, fun n hn => ?_, ?_, ?_⟩
    case' refine_4 => replace hn := Nat.lt_sub_of_add_lt hn
    all_goals norm_num [stepCount, stepExp, L] at *
    all_goals (try interval_cases n) <;> norm_num [Nat.even_iff] <;> ring
  · refine ⟨L [1, 1, 1 + a, (1 + a) ^ 2 + a ^ 2 * b, 1 + a * (1 + b), 1 + b],
      L [a, a ^ 2 * b, a * b, b], ?_⟩
    refine ⟨rfl, rfl, ?_, ?_, fun n hn => ?_, fun n hn => ?_, ?_, ?_⟩
    case' refine_4 => replace hn := Nat.lt_sub_of_add_lt hn
    all_goals norm_num [stepCount, stepExp, L] at *
    all_goals (try interval_cases n) <;> norm_num [Nat.even_iff] <;> ring
  · refine ⟨L [1, 1, 1 + a, 1 + a + a * b,
        (1 + a) ^ 2 + 3 * (1 + a) * a * b + 3 * a ^ 2 * b ^ 2 + a ^ 2 * b ^ 3,
        1 + a + 2 * a * b + a * b ^ 2, 1 + a * (1 + b) ^ 3, 1 + b],
      L [a, a * b, a ^ 2 * b ^ 3, a * b ^ 2, a * b ^ 3, b], ?_⟩
    refine ⟨rfl, rfl, ?_, ?_, fun n hn => ?_, fun n hn => ?_, ?_, ?_⟩
    case' refine_4 => replace hn := Nat.lt_sub_of_add_lt hn
    all_goals norm_num [stepCount, stepExp, L] at *
    all_goals (try interval_cases n) <;> norm_num [Nat.even_iff] <;> ring
  · refine ⟨L [1, 1, 1 + a, (1 + a) ^ 3 + a ^ 3 * b, (1 + a) ^ 2 + a ^ 2 * b,
        1 + 3 * a + 3 * a ^ 2 * (1 + b) + a ^ 3 * (1 + b) ^ 2, 1 + a * (1 + b), 1 + b],
      L [a, a ^ 3 * b, a ^ 2 * b, a ^ 3 * b ^ 2, a * b, b], ?_⟩
    refine ⟨rfl, rfl, ?_, ?_, fun n hn => ?_, fun n hn => ?_, ?_, ?_⟩
    case' refine_4 => replace hn := Nat.lt_sub_of_add_lt hn
    all_goals norm_num [stepCount, stepExp, L] at *
    all_goals (try interval_cases n) <;> norm_num [Nat.even_iff] <;> ring

/-- A semifield of coefficients with a zero adjoined is a commutative semiring. -/
@[reducible]
def semiringWithZero (P : Type*) [ClusterAlgebra.CoefficientSemifield P] :
    CommSemiring (WithZero P) where
  __ := (inferInstance : CommMonoidWithZero (WithZero P))
  add := (· + ·)
  add_assoc := add_assoc
  zero := 0
  zero_add := zero_add
  add_zero := add_zero
  add_comm x y := by
    cases x <;> cases y <;> simp [← WithZero.coe_add, add_comm]
  nsmul := nsmulRec
  left_distrib x y z := by
    cases x with
    | zero => simp
    | coe x =>
      cases y with
      | zero => simp
      | coe y =>
        cases z with
        | zero => simp
        | coe z =>
          simp only [← WithZero.coe_add, ← WithZero.coe_mul, WithZero.coe_inj]
          rw [mul_comm x, ClusterAlgebra.CoefficientSemifield.add_mul, mul_comm y, mul_comm z]
  right_distrib x y z := by
    cases x with
    | zero => simp
    | coe x =>
      cases y with
      | zero => simp
      | coe y =>
        cases z with
        | zero => simp
        | coe z =>
          simp only [← WithZero.coe_add, ← WithZero.coe_mul, WithZero.coe_inj]
          rw [ClusterAlgebra.CoefficientSemifield.add_mul]

end RankTwo

end Cluster
