import Canon.Lemmas.Complexity.PolyTime.NatSub

/-!
# Division of natural numbers in polynomial time

The quotient and the remainder of two natural numbers in binary are computed in polynomial time
(`Complexity.PolyTime`) by long division: the digits of the dividend are brought down one at a
time from the high end, and the divisor is taken off the remainder whenever it fits
(`Complexity.divStep`).

## Main results

* `Complexity.foldl_divStep_bits`: long division along the digits of `a` gives `a / b` and
  `a % b`.
* `Complexity.polyTime_natDiv`, `Complexity.PolyTime.natDiv`: the quotient.
* `Complexity.PolyTime.natMod`: the remainder.
-/

namespace Complexity

open PCode

variable {α : Type} [PCode α]

/-- One step of long division by `b` in binary: the pair of the quotient and the remainder so
far takes in the next digit `d` of the dividend, counted from the high end. -/
def divStep (b : ℕ) (s : ℕ × ℕ) (d : Bool) : ℕ × ℕ :=
  if b ≤ 2 * s.2 + d.toNat then (2 * s.1 + 1, 2 * s.2 + d.toNat - b)
  else (2 * s.1, 2 * s.2 + d.toNat)

/-- One step of long division takes the quotient and the remainder of `a` to those of
`2 * a + d`. -/
theorem divStep_div_mod {b : ℕ} (hb : 0 < b) (a : ℕ) (d : Bool) :
    divStep b (a / b, a % b) d = ((2 * a + d.toNat) / b, (2 * a + d.toNat) % b) := by
  have hd : d.toNat ≤ 1 := Bool.toNat_le d
  have hr : a % b < b := Nat.mod_lt a hb
  have ha : 2 * a + d.toNat = b * (2 * (a / b)) + (2 * (a % b) + d.toNat) := by
    have := Nat.div_add_mod a b
    calc 2 * a + d.toNat = 2 * (b * (a / b) + a % b) + d.toNat := by rw [this]
      _ = _ := by ring
  unfold divStep
  by_cases h : b ≤ 2 * (a % b) + d.toNat
  · rw [if_pos h]
    have ha' : 2 * a + d.toNat = b * (2 * (a / b) + 1) + (2 * (a % b) + d.toNat - b) := by
      rw [ha, mul_add, mul_one, add_assoc, Nat.add_sub_cancel' h]
    have hlt : 2 * (a % b) + d.toNat - b < b := by omega
    refine Prod.ext ?_ ?_
    · change 2 * (a / b) + 1 = _
      rw [ha', Nat.mul_add_div hb, Nat.div_eq_of_lt hlt, add_zero]
    · change 2 * (a % b) + d.toNat - b = _
      rw [ha', Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · rw [if_neg h]
    have hlt : 2 * (a % b) + d.toNat < b := not_le.1 h
    refine Prod.ext ?_ ?_
    · change 2 * (a / b) = _
      rw [ha, Nat.mul_add_div hb, Nat.div_eq_of_lt hlt, add_zero]
    · change 2 * (a % b) + d.toNat = _
      rw [ha, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Long division along a list of digits, high digit first, from the quotient and the remainder
of `a`: the quotient and the remainder of the number whose digits are those of `a` followed by
the list. -/
theorem foldl_divStep {b : ℕ} (hb : 0 < b) (l : List Bool) (a : ℕ) :
    l.foldl (divStep b) (a / b, a % b) =
      (l.foldl (fun x d => 2 * x + d.toNat) a / b, l.foldl (fun x d => 2 * x + d.toNat) a % b) := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => rw [List.foldl_cons, divStep_div_mod hb, ih, List.foldl_cons]

/-- Reading the binary digits of a number from the high end gives the number back. -/
theorem foldl_bits_reverse (a : ℕ) :
    (Nat.bits a).reverse.foldl (fun x d => 2 * x + d.toNat) 0 = a := by
  induction a using Nat.binaryRec' with
  | zero => rfl
  | bit d n h ih =>
    rw [Nat.bits_append_bit n d h, List.reverse_cons, List.foldl_append, ih]
    cases d <;> simp [Nat.bit_val]

/-- Long division along the binary digits of `a`, high digit first, gives the quotient and the
remainder of `a` by a positive number `b`. -/
theorem foldl_divStep_bits {b : ℕ} (hb : 0 < b) (a : ℕ) :
    (Nat.bits a).reverse.foldl (divStep b) (0, 0) = (a / b, a % b) := by
  have h := foldl_divStep hb (Nat.bits a).reverse 0
  rw [Nat.zero_div, Nat.zero_mod, foldl_bits_reverse] at h
  exact h

/-- One step of long division adds at most two to the size of the state. -/
theorem size_divStep_le (b : ℕ) (s : ℕ × ℕ) (d : Bool) :
    size (divStep b s d) ≤ size s + 2 := by
  have hd : d.toNat ≤ 1 := Bool.toNat_le d
  have key : ∀ x y : ℕ, y ≤ 2 * x + 1 → size y ≤ size x + 1 := by
    intro x y hy
    rw [size_nat, size_nat, Nat.size_le, pow_succ]
    have := Nat.lt_size_self x
    omega
  rw [size_prod, size_prod]
  unfold divStep
  split_ifs with h
  · have h₁ := key s.1 (2 * s.1 + 1) le_rfl
    have h₂ := key s.2 (2 * s.2 + d.toNat - b) (by omega)
    change size (2 * s.1 + 1) + size (2 * s.2 + d.toNat - b) ≤ _
    omega
  · have h₁ := key s.1 (2 * s.1) (by omega)
    have h₂ := key s.2 (2 * s.2 + d.toNat) (by omega)
    change size (2 * s.1) + size (2 * s.2 + d.toNat) ≤ _
    omega

/-- One step of long division is computed in polynomial time. -/
theorem polyTime_divStep :
    PolyTime fun p : (ℕ × ℕ) × (ℕ × ℕ) × Bool => divStep p.1.2 p.2.1 p.2.2 := by
  have hd : PolyTime fun d : Bool => d.toNat := PolyTime.of_bool _
  have hd' : PolyTime fun p : (ℕ × ℕ) × (ℕ × ℕ) × Bool => p.2.2.toNat :=
    hd.comp (by fun_prop)
  have hr : PolyTime fun p : (ℕ × ℕ) × (ℕ × ℕ) × Bool => 2 * p.2.1.2 + p.2.2.toNat := by
    fun_prop
  unfold divStep
  fun_prop

/-- Long division along the binary digits of the dividend is computed in polynomial time, as a
function of the dividend and the divisor. -/
theorem polyTime_foldl_divStep :
    PolyTime fun p : ℕ × ℕ => (Nat.bits p.1).reverse.foldl (divStep p.2) (0, 0) := by
  have hl : PolyTime fun p : ℕ × ℕ => (Nat.bits p.1).reverse := by fun_prop
  exact PolyTime.foldl_of_size_le_add (f := fun (p : ℕ × ℕ) s d => divStep p.2 s d)
    (init := fun _ => (0, 0)) (l := fun p : ℕ × ℕ => (Nat.bits p.1).reverse) polyTime_divStep
    (polyTime_const _) hl (Polynomial.C 2) fun c s d _ => by
      rw [Polynomial.eval_C]
      exact size_divStep_le c.2 s d

/-- The quotient of two natural numbers is computed in polynomial time. -/
theorem polyTime_natDiv : PolyTime fun p : ℕ × ℕ => p.1 / p.2 := by
  have h : PolyTime fun p : ℕ × ℕ =>
      if p.2 = 0 then 0 else ((Nat.bits p.1).reverse.foldl (divStep p.2) (0, 0)).1 := by
    have := polyTime_foldl_divStep
    fun_prop
  refine h.congr fun p => ?_
  by_cases hp : p.2 = 0
  · rw [if_pos hp, hp, Nat.div_zero]
  · rw [if_neg hp, foldl_divStep_bits (Nat.pos_of_ne_zero hp)]

/-- The quotient of two natural numbers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.natDiv {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a / g a :=
  polyTime_natDiv.comp (hf.prodMk hg)

/-- The remainder of two natural numbers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.natMod {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a % g a := by
  have h : PolyTime fun a => f a - g a * (f a / g a) := by fun_prop
  exact h.congr fun a => Nat.mod_eq_sub_mul_div.symm

end Complexity
