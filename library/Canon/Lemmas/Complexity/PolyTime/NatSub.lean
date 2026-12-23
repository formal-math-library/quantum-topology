import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.Complexity.PolyTime.Nat

/-!
# Subtraction and powers of natural numbers in polynomial time

The truncated difference of two natural numbers is computed in polynomial time
(`Complexity.polyTime_natSub`), by the digit loop of `Complexity.digitRound` with the borrow as
its bit of state, and so is the power of a natural number whose exponent is given in unary
(`Complexity.PolyTime.natPow`), by repeated multiplication.
-/

namespace Complexity

open PCode TM2

variable {α : Type} [PCode α]

section Sub

/-- The borrow of three binary digits: whether the digit `y` and the borrow `c` together exceed
the digit `x`. -/
def borrowBit (x y c : Bool) : Bool :=
  (!x && y) || (!x && c) || (y && c)

/-- A round of the loop with the borrow of three digits as its bit and their sum modulo two as
the digit written keeps the integer that the state stands for: the digits written, followed by
the difference of the two numbers still to be read, less the borrow. -/
theorem digitRound_borrowBit (s : (List Bool × List Bool) × Bool × List Bool) :
    (bitsVal (digitRound borrowBit (fun x y c => x ^^ (y ^^ c)) s).2.2.reverse : ℤ) +
        2 ^ (digitRound borrowBit (fun x y c => x ^^ (y ^^ c)) s).2.2.length *
          ((bitsVal (digitRound borrowBit (fun x y c => x ^^ (y ^^ c)) s).1.1 : ℤ) -
            bitsVal (digitRound borrowBit (fun x y c => x ^^ (y ^^ c)) s).1.2 -
            (digitRound borrowBit (fun x y c => x ^^ (y ^^ c)) s).2.1.toNat) =
      (bitsVal s.2.2.reverse : ℤ) +
        2 ^ s.2.2.length * ((bitsVal s.1.1 : ℤ) - bitsVal s.1.2 - s.2.1.toNat) := by
  obtain ⟨⟨u, v⟩, c, acc⟩ := s
  simp only [digitRound]
  rw [bitsVal_eq_head_add_tail u, bitsVal_eq_head_add_tail v, List.reverse_cons,
    bitsVal_append_singleton, List.length_reverse, List.length_cons, pow_succ]
  generalize u.head?.getD false = x
  generalize v.head?.getD false = y
  cases x <;> cases y <;> cases c <;> simp [borrowBit] <;> ring

/-- The difference of two numbers, the second at most the first, from the digit loop on their
digits. -/
theorem bitsVal_digitLoop_borrowBit (p : List Bool × List Bool)
    (hp : bitsVal p.2 ≤ bitsVal p.1) :
    bitsVal (digitLoop borrowBit (fun x y c => x ^^ (y ^^ c)) false p).2.reverse =
      bitsVal p.1 - bitsVal p.2 := by
  have h := iterate_eq_of_invariant (digitRound borrowBit fun x y c => x ^^ (y ^^ c))
    (fun s => (bitsVal s.2.2.reverse : ℤ) +
      2 ^ s.2.2.length * ((bitsVal s.1.1 : ℤ) - bitsVal s.1.2 - s.2.1.toNat))
    digitRound_borrowBit (p.1.length + p.2.length) (p, false, [])
  have h₁ := digitRound_iterate_length_fst borrowBit (fun x y c => x ^^ (y ^^ c)) false p
  simp only [h₁] at h
  have hlt := bitsVal_lt (digitLoop borrowBit (fun x y c => x ^^ (y ^^ c)) false p).2.reverse
  rw [List.length_reverse] at hlt
  change (bitsVal (digitLoop borrowBit (fun x y c => x ^^ (y ^^ c)) false p).2.reverse : ℤ) +
      2 ^ (digitLoop borrowBit (fun x y c => x ^^ (y ^^ c)) false p).2.length *
        ((bitsVal [] : ℤ) - bitsVal [] -
          (digitLoop borrowBit (fun x y c => x ^^ (y ^^ c)) false p).1.toNat) = _ at h
  simp only [bitsVal, List.reverse_nil, List.length_nil, pow_zero, Bool.toNat_false,
    Nat.cast_zero, sub_zero, zero_add, one_mul, zero_sub] at h
  have hlt' : (bitsVal (digitLoop borrowBit (fun x y c => x ^^ (y ^^ c)) false p).2.reverse : ℤ) <
      2 ^ (digitLoop borrowBit (fun x y c => x ^^ (y ^^ c)) false p).2.length := by
    exact_mod_cast hlt
  have hp' : (bitsVal p.2 : ℤ) ≤ bitsVal p.1 := by exact_mod_cast hp
  cases hb : (digitLoop borrowBit (fun x y c => x ^^ (y ^^ c)) false p).1 with
  | false =>
    rw [hb] at h
    simp only [Bool.toNat_false, Nat.cast_zero, neg_zero, mul_zero, add_zero] at h
    omega
  | true =>
    rw [hb] at h
    simp only [Bool.toNat_true, Nat.cast_one, mul_neg, mul_one] at h
    omega

/-- The truncated difference of two natural numbers is computed in polynomial time. -/
theorem polyTime_natSub : PolyTime fun p : ℕ × ℕ => p.1 - p.2 := by
  have h₁ : PolyTime fun p : ℕ × ℕ => (Nat.bits p.1, Nat.bits p.2) := by fun_prop
  have h₂ := (polyTime_digitLoop borrowBit (fun x y c => x ^^ (y ^^ c)) false).comp h₁
  have h₃ := polyTime_bitsVal_reverse.comp (PolyTime.snd h₂)
  have h₄ : PolyTime fun p : ℕ × ℕ => decide (p.2 ≤ p.1) := by fun_prop
  refine (PolyTime.bif h₄ h₃ (polyTime_const 0)).congr fun p => ?_
  by_cases h : p.2 ≤ p.1
  · have h' : bitsVal (Nat.bits p.2) ≤ bitsVal (Nat.bits p.1) := by
      rwa [bitsVal_bits, bitsVal_bits]
    simp only [decide_eq_true h, cond_true]
    rw [bitsVal_digitLoop_borrowBit _ h', bitsVal_bits, bitsVal_bits]
  · simp only [decide_eq_false h, cond_false]
    omega

/-- The truncated difference of two natural numbers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.natSub {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a - g a :=
  polyTime_natSub.comp (hf.prodMk hg)

end Sub

section Pow

/-- The size of a product of natural numbers is at most the sum of their sizes. -/
theorem size_mul_le (a b : ℕ) : size (a * b) ≤ size a + size b := by
  rw [size_nat, size_nat, size_nat, Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

/-- The power of a natural number computed in polynomial time, the exponent being computed in
unary in polynomial time. -/
theorem PolyTime.natPow {f : α → ℕ} {n : α → ℕ} (hf : PolyTime f)
    (hn : PolyTime fun a => List.replicate (n a) ()) : PolyTime fun a => f a ^ n a := by
  obtain ⟨q, hq⟩ := hf.size_le
  have hl : PolyTime fun a => List.replicate (n a) (f a) := PolyTime.replicate hn hf
  have h := PolyTime.foldl_of_size_le_add (f := fun (_ : α) (b x : ℕ) => b * x)
    (init := fun _ => 1) (l := fun a => List.replicate (n a) (f a)) (by fun_prop)
    (polyTime_const 1) hl q fun c b x hx => by
      rw [List.eq_of_mem_replicate hx]
      exact (size_mul_le b (f c)).trans (Nat.add_le_add_left (hq c) _)
  refine h.congr fun a => ?_
  rw [← List.prod_eq_foldl, List.prod_replicate]

end Pow

end Complexity
