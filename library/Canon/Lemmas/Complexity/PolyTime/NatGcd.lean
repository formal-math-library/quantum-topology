import Canon.Lemmas.Complexity.PolyTime.NatDiv

/-!
# The greatest common divisor in polynomial time

The greatest common divisor of two natural numbers in binary is computed in polynomial time
(`Complexity.PolyTime`) by Euclid's algorithm: a pair `(a, b)` with `b ≠ 0` is replaced by
`(b, a % b)` (`Complexity.gcdStep`) until the second number is zero. After the first step the
second number is at most the first, and from then on every step halves the product of the two
at least, so that twice the number of binary digits of `b` and two more steps are enough.

## Main results

* `Complexity.gcdStep_iterate`: the steps of Euclid's algorithm end at the greatest common
  divisor.
* `Complexity.polyTime_natGcd`, `Complexity.PolyTime.natGcd`: the greatest common divisor is
  computed in polynomial time.
-/

namespace Complexity

open PCode

variable {α : Type} [PCode α]

/-- One step of Euclid's algorithm: a pair `(a, b)` with `b ≠ 0` becomes `(b, a % b)`, and a
pair `(a, 0)` stays as it is. -/
def gcdStep (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.2 = 0 then s else (s.2, s.1 % s.2)

/-- Once the second number is at most the first and their product is below `2 ^ k`, Euclid's
algorithm ends after at most `k + 1` steps, at the greatest common divisor. -/
theorem gcdStep_iterate_of_le (k : ℕ) : ∀ a b : ℕ, b ≤ a → a * b < 2 ^ k →
    gcdStep^[k + 1] (a, b) = (a.gcd b, 0) := by
  induction k with
  | zero =>
    intro a b _ hab
    have hb : b = 0 := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · exact hb
      · have := Nat.mul_pos (lt_of_lt_of_le hb ‹b ≤ a›) hb
        omega
    subst hb
    rw [Function.iterate_one, Nat.gcd_zero_right]
    rfl
  | succ k ih =>
    intro a b hba hab
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [Nat.gcd_zero_right]
      exact Function.iterate_fixed rfl _
    · have hstep : gcdStep (a, b) = (b, a % b) := if_neg hb.ne'
      have hr : a % b < b := Nat.mod_lt a hb
      have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
      have hq : 1 ≤ a / b := (Nat.one_le_div_iff hb).2 hba
      have h2 : 2 * (a % b) < a := by
        have := Nat.mul_le_mul_left b hq
        omega
      have hprod : b * (a % b) < 2 ^ k := by
        have h₁ : 2 * (b * (a % b)) < a * b := by
          calc 2 * (b * (a % b)) = (2 * (a % b)) * b := by ring
            _ < a * b := Nat.mul_lt_mul_of_pos_right h2 hb
        rw [pow_succ] at hab
        omega
      rw [Function.iterate_succ_apply, hstep, ih b (a % b) hr.le hprod, Nat.gcd_comm a b,
        Nat.gcd_rec b a, Nat.gcd_comm]

/-- **Euclid's algorithm.** After twice the number of binary digits of `b` and two more steps,
the pair `(a, b)` has become the pair of the greatest common divisor and zero. -/
theorem gcdStep_iterate (a b : ℕ) : gcdStep^[2 * b.size + 2] (a, b) = (a.gcd b, 0) := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    rw [Nat.gcd_zero_right]
    exact Function.iterate_fixed rfl _
  · have hstep : gcdStep (a, b) = (b, a % b) := if_neg hb.ne'
    have hr : a % b < b := Nat.mod_lt a hb
    have hlt : b < 2 ^ b.size := Nat.lt_size_self b
    have hprod : b * (a % b) < 2 ^ (2 * b.size) := by
      rw [two_mul, pow_add]
      exact (Nat.mul_lt_mul_of_pos_left hr hb).trans (Nat.mul_lt_mul'' hlt hlt)
    rw [Function.iterate_succ_apply, hstep, gcdStep_iterate_of_le _ b (a % b) hr.le hprod,
      Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]

/-- A step of Euclid's algorithm does not make the pair larger. -/
theorem size_gcdStep_le (s : ℕ × ℕ) : size (gcdStep s) ≤ size s := by
  unfold gcdStep
  split_ifs with h
  · exact le_rfl
  · have := Nat.size_le_size (Nat.mod_le s.1 s.2)
    rw [size_prod, size_prod, size_nat, size_nat, size_nat]
    change s.2.size + (s.1 % s.2).size ≤ s.1.size + s.2.size
    omega

/-- The greatest common divisor of two natural numbers is computed in polynomial time. -/
theorem polyTime_natGcd : PolyTime fun p : ℕ × ℕ => p.1.gcd p.2 := by
  have hstep : PolyTime fun p : (ℕ × ℕ) × (ℕ × ℕ) => gcdStep p.2 := by
    unfold gcdStep
    fun_prop
  have hn : PolyTime fun p : ℕ × ℕ => List.replicate (2 * p.2.size + 2) () := by
    have h : PolyTime fun p : ℕ × ℕ =>
        List.replicate p.2.size () ++ (List.replicate p.2.size () ++ [(), ()]) := by
      fun_prop
    refine h.congr fun p => ?_
    rw [show [(), ()] = List.replicate 2 () from rfl, List.replicate_append_replicate,
      List.replicate_append_replicate]
    congr 1
    ring
  have hiter := PolyTime.iterate (f := fun (_ : ℕ × ℕ) s => gcdStep s) (init := fun p => p)
    (n := fun p => 2 * p.2.size + 2) hstep polyTime_id hn Polynomial.X fun c i _ => by
      rw [Polynomial.eval_X]
      clear * -
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact (size_gcdStep_le _).trans ih
  exact hiter.fst.congr fun p => by rw [gcdStep_iterate]

/-- The greatest common divisor of two natural numbers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.natGcd {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a).gcd (g a) :=
  polyTime_natGcd.comp (hf.prodMk hg)

end Complexity
