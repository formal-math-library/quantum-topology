/-
Relations between the Gaussian operators on the functions on `(ℤ/p)ⁿ`.
-/
import Canon.Lemmas.BraidRep.GaussOp

/-!
# Relations between the Gaussian operators

The powers `u i ^ k = BraidRep.shiftClock χ i k` of the operators of the generators multiply,
commute when the generators are far apart, and commute up to a value of the character `χ` for
neighbours.  From these relations and the orthogonality of the characters of `ℤ/p` come the
relations between the Gaussian operators `G q i = ∑ k, χ (q k²) u i ^ k` and the sums of powers
`S i = ∑ k, u i ^ k` that do not involve a Gauss sum with a linear term.

## Main results

* `BraidRep.shiftClock_mul`, `BraidRep.shiftClock_comm`, `BraidRep.shiftClock_succ_mul`: the
  relations between the powers of the operators of the generators.
* `BraidRep.sum_smul_shiftClock_mul_sum_smul_shiftClock`: combinations of the powers of one
  operator multiply by convolution of the coefficients.
* `BraidRep.gaussOp_mul_gaussOp_neg`: `G q i * G (-q) i = p` for an odd prime `p`, a primitive
  character and `q ≠ 0`.
* `BraidRep.gaussOp_comm`: Gaussian operators of generators far apart commute.
* `BraidRep.gaussOp_mul_sumPow`, `BraidRep.sumPow_mul_gaussOp`: `G q i * S i = S i * G q i` is the
  Gauss sum `∑ k, χ (q k²)` times `S i`.
* `BraidRep.sumPow_mul_self`: `S i * S i = p S i`.
* `BraidRep.sumPow_mul_shiftClock_mul_sumPow`, `BraidRep.sumPow_mul_sumPow_mul_sumPow`,
  `BraidRep.sumPow_mul_gaussOp_mul_sumPow`: for neighbours `i`, `j` and a primitive character,
  `S i * u j ^ l * S i` is `p S i` for `l = 0` and zero otherwise, so that
  `S i * S j * S i = S i * G q j * S i = p S i`.
-/

namespace BraidRep

open Finset

variable {p : ℕ} {n : ℕ}

/-- The dot product of two multiples of unit vectors. -/
theorem smul_single_dotProduct_smul_single (a b : Fin n) (k l : ZMod p) :
    (k • (Pi.single a (1 : ZMod p)) : Fin n → ZMod p) ⬝ᵥ (l • Pi.single b 1) =
      if a = b then k * l else 0 := by
  rw [smul_dotProduct, dotProduct_smul, single_dotProduct, one_mul, Pi.single_apply]
  split_ifs <;> simp

/-- The power zero of the operator of a generator is the identity. -/
theorem shiftClock_zero (χ : AddChar (ZMod p) ℂ) (i : Fin (n - 1)) :
    shiftClock χ i 0 = 1 := by
  rw [shiftClock, zero_smul, zero_smul, weyl_zero_zero]

/-- Powers of the operator of a generator multiply. -/
theorem shiftClock_mul (χ : AddChar (ZMod p) ℂ) (i : Fin (n - 1)) (k l : ZMod p) :
    shiftClock χ i k * shiftClock χ i l = shiftClock χ i (k + l) := by
  rw [shiftClock, shiftClock, weyl_mul, smul_single_dotProduct_smul_single,
    if_neg (Burau.hi_ne_lo i), neg_zero, AddChar.map_zero_eq_one, one_smul, ← add_smul,
    ← add_smul, shiftClock]

/-- Operators of generators far apart commute. -/
theorem shiftClock_comm (χ : AddChar (ZMod p) ℂ) (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val)
    (k l : ZMod p) :
    shiftClock χ i k * shiftClock χ j l = shiftClock χ j l * shiftClock χ i k := by
  have h1 : Burau.hi i ≠ Burau.lo j := by
    intro h
    have := congrArg Fin.val h
    rw [Burau.hi_val, Burau.lo_val] at this
    omega
  have h2 : Burau.hi j ≠ Burau.lo i := by
    intro h
    have := congrArg Fin.val h
    rw [Burau.hi_val, Burau.lo_val] at this
    omega
  rw [shiftClock, shiftClock, weyl_mul_comm, smul_single_dotProduct_smul_single,
    smul_single_dotProduct_smul_single, if_neg h1, if_neg h2, sub_zero, AddChar.map_zero_eq_one,
    one_smul]

/-- Operators of neighbouring generators commute up to a value of the character. -/
theorem shiftClock_succ_mul (χ : AddChar (ZMod p) ℂ) (i j : Fin (n - 1))
    (hij : j.val = i.val + 1) (k l : ZMod p) :
    shiftClock χ j l * shiftClock χ i k =
      χ (-(k * l)) • (shiftClock χ i k * shiftClock χ j l) := by
  have h1 : Burau.hi i = Burau.lo j := by
    apply Fin.ext
    rw [Burau.hi_val, Burau.lo_val]
    omega
  have h2 : Burau.hi j ≠ Burau.lo i := by
    intro h
    have := congrArg Fin.val h
    rw [Burau.hi_val, Burau.lo_val] at this
    omega
  rw [shiftClock, shiftClock, weyl_mul_comm, smul_single_dotProduct_smul_single,
    smul_single_dotProduct_smul_single, if_neg h2, if_pos h1, zero_sub]

/-- Operators of neighbouring generators, in either order, commute up to a value of the
character: the sign `ε` is `-1` when `j` follows `i` and `1` when `i` follows `j`. -/
theorem exists_shiftClock_mul_eq_smul (χ : AddChar (ZMod p) ℂ) (i j : Fin (n - 1))
    (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ m l : ZMod p,
      shiftClock χ j l * shiftClock χ i m =
        χ (m * (ε * l)) • (shiftClock χ i m * shiftClock χ j l) := by
  rcases hij with h | h
  · refine ⟨-1, Or.inr rfl, fun m l => ?_⟩
    rw [shiftClock_succ_mul χ i j h m l]
    congr 2
    ring
  · refine ⟨1, Or.inl rfl, fun m l => ?_⟩
    rw [shiftClock_succ_mul χ j i h l m, smul_smul, ← AddChar.map_add_eq_mul]
    have : m * (1 * l) + -(l * m) = 0 := by ring
    rw [this, AddChar.map_zero_eq_one, one_smul]

section Sums

variable [NeZero p]

/-- The product of two combinations of the powers of the operator of a generator: the
coefficients are convolved. -/
theorem sum_smul_shiftClock_mul_sum_smul_shiftClock (χ : AddChar (ZMod p) ℂ) (i : Fin (n - 1))
    (c d : ZMod p → ℂ) :
    (∑ k : ZMod p, c k • shiftClock χ i k) * (∑ l : ZMod p, d l • shiftClock χ i l) =
      ∑ s : ZMod p, (∑ k : ZMod p, c k * d (s - k)) • shiftClock χ i s := by
  calc (∑ k : ZMod p, c k • shiftClock χ i k) * (∑ l : ZMod p, d l • shiftClock χ i l)
      = ∑ k : ZMod p, ∑ l : ZMod p, (c k * d l) • shiftClock χ i (k + l) := by
        rw [sum_mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        rw [smul_mul_smul_comm, shiftClock_mul]
    _ = ∑ k : ZMod p, ∑ s : ZMod p, (c k * d (s - k)) • shiftClock χ i s := by
        refine sum_congr rfl fun k _ => ?_
        refine Fintype.sum_equiv (Equiv.addLeft k) _ _ fun l => ?_
        simp
    _ = ∑ s : ZMod p, (∑ k : ZMod p, c k * d (s - k)) • shiftClock χ i s := by
        rw [sum_comm]
        exact sum_congr rfl fun s _ => sum_smul.symm

/-- A power of the operator of a generator is absorbed by the sum of the powers, on the left. -/
theorem shiftClock_mul_sumPow (χ : AddChar (ZMod p) ℂ) (i : Fin (n - 1)) (k : ZMod p) :
    shiftClock χ i k * sumPow χ i = sumPow χ i := by
  rw [sumPow, mul_sum]
  simp only [shiftClock_mul]
  exact Fintype.sum_equiv (Equiv.addLeft k) _ _ fun l => rfl

/-- A power of the operator of a generator is absorbed by the sum of the powers, on the
right. -/
theorem sumPow_mul_shiftClock (χ : AddChar (ZMod p) ℂ) (i : Fin (n - 1)) (k : ZMod p) :
    sumPow χ i * shiftClock χ i k = sumPow χ i := by
  rw [sumPow, sum_mul]
  simp only [shiftClock_mul]
  exact Fintype.sum_equiv (Equiv.addRight k) _ _ fun l => rfl

/-- Gaussian operators of generators far apart commute. -/
theorem gaussOp_comm (χ : AddChar (ZMod p) ℂ) (q q' : ZMod p) (i j : Fin (n - 1))
    (hij : i.val + 2 ≤ j.val) :
    gaussOp χ q i * gaussOp χ q' j = gaussOp χ q' j * gaussOp χ q i := by
  rw [gaussOp, gaussOp, sum_mul_sum, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, shiftClock_comm χ i j hij, mul_comm]

/-- A Gaussian operator times the sum of powers: the Gauss sum. -/
theorem gaussOp_mul_sumPow (χ : AddChar (ZMod p) ℂ) (q : ZMod p) (i : Fin (n - 1)) :
    gaussOp χ q i * sumPow χ i = (∑ k : ZMod p, χ (q * k ^ 2)) • sumPow χ i := by
  rw [gaussOp, sum_mul, sum_smul]
  exact sum_congr rfl fun k _ => by rw [smul_mul_assoc, shiftClock_mul_sumPow]

/-- The sum of powers times a Gaussian operator. -/
theorem sumPow_mul_gaussOp (χ : AddChar (ZMod p) ℂ) (q : ZMod p) (i : Fin (n - 1)) :
    sumPow χ i * gaussOp χ q i = (∑ k : ZMod p, χ (q * k ^ 2)) • sumPow χ i := by
  rw [gaussOp, mul_sum, sum_smul]
  exact sum_congr rfl fun k _ => by rw [mul_smul_comm, sumPow_mul_shiftClock]

/-- The sum of powers is `p` times a projection. -/
theorem sumPow_mul_self (χ : AddChar (ZMod p) ℂ) (i : Fin (n - 1)) :
    sumPow χ i * sumPow χ i = (p : ℂ) • sumPow χ i := by
  nth_rewrite 1 [sumPow]
  rw [sum_mul]
  simp only [shiftClock_mul_sumPow]
  rw [sum_const, card_univ, ZMod.card, Nat.cast_smul_eq_nsmul]

/-- A power of the operator of a neighbour between two sums of powers: `p` times the sum of
powers for the power zero, and zero otherwise. -/
theorem sumPow_mul_shiftClock_mul_sumPow (χ : AddChar (ZMod p) ℂ) (hχ : χ.IsPrimitive)
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) (l : ZMod p) :
    sumPow χ i * shiftClock χ j l * sumPow χ i =
      if l = 0 then (p : ℂ) • sumPow χ i else 0 := by
  obtain ⟨ε, hε, h⟩ := exists_shiftClock_mul_eq_smul χ i j hij
  have h1 : sumPow χ i * shiftClock χ j l * sumPow χ i =
      (∑ m : ZMod p, χ (m * (ε * l))) • (sumPow χ i * shiftClock χ j l) := by
    conv_lhs => rw [mul_assoc]; rhs; rw [sumPow, mul_sum]
    rw [mul_sum, sum_smul]
    refine sum_congr rfl fun m _ => ?_
    rw [h, mul_smul_comm, ← mul_assoc (sumPow χ i), sumPow_mul_shiftClock]
  have h2 : ε * l = 0 ↔ l = 0 := by
    rcases hε with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, neg_eq_zero]
  rw [h1, AddChar.sum_mulShift _ hχ, ZMod.card]
  by_cases hl : l = 0
  · rw [if_pos (h2.mpr hl), if_pos hl, hl, shiftClock_zero, mul_one]
  · rw [if_neg (fun h' => hl (h2.mp h')), if_neg hl, Nat.cast_zero, zero_smul]

/-- Sums of powers of neighbours. -/
theorem sumPow_mul_sumPow_mul_sumPow (χ : AddChar (ZMod p) ℂ) (hχ : χ.IsPrimitive)
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    sumPow χ i * sumPow χ j * sumPow χ i = (p : ℂ) • sumPow χ i := by
  conv_lhs => lhs; rhs; rw [sumPow]
  rw [mul_sum, sum_mul]
  simp only [sumPow_mul_shiftClock_mul_sumPow χ hχ i j hij]
  rw [sum_ite_eq' univ (0 : ZMod p), if_pos (mem_univ _)]

/-- A Gaussian operator between two sums of powers of a neighbour. -/
theorem sumPow_mul_gaussOp_mul_sumPow (χ : AddChar (ZMod p) ℂ) (hχ : χ.IsPrimitive)
    (q : ZMod p) (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    sumPow χ i * gaussOp χ q j * sumPow χ i = (p : ℂ) • sumPow χ i := by
  rw [gaussOp, mul_sum, sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc, sumPow_mul_shiftClock_mul_sumPow χ hχ i j hij,
    smul_ite, smul_zero]
  rw [sum_ite_eq' univ (0 : ZMod p), if_pos (mem_univ _)]
  simp

end Sums

/-- The Gaussian operators with parameters `q` and `-q` are inverse up to the factor `p`. -/
theorem gaussOp_mul_gaussOp_neg [Fact p.Prime] (hp : p ≠ 2) (χ : AddChar (ZMod p) ℂ)
    (hχ : χ.IsPrimitive) {q : ZMod p} (hq : q ≠ 0) (i : Fin (n - 1)) :
    gaussOp χ q i * gaussOp χ (-q) i = (p : ℂ) • 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have key : ∀ s : ZMod p, (∑ k : ZMod p, χ (q * k ^ 2) * χ (-q * (s - k) ^ 2)) =
      if s = 0 then (p : ℂ) else 0 := by
    intro s
    have h3 : ∀ k : ZMod p, χ (q * k ^ 2) * χ (-q * (s - k) ^ 2) =
        χ (-(q * s ^ 2)) * χ (k * (2 * q * s)) := by
      intro k
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [h3]
    rw [← mul_sum, AddChar.sum_mulShift _ hχ, ZMod.card]
    by_cases hs : s = 0
    · rw [if_pos hs, if_pos (by rw [hs, mul_zero]), hs]
      simp
    · rw [if_neg hs, if_neg (mul_ne_zero (mul_ne_zero h2 hq) hs), Nat.cast_zero, mul_zero]
  rw [gaussOp, gaussOp, sum_smul_shiftClock_mul_sum_smul_shiftClock]
  simp only [key, ite_smul, zero_smul]
  rw [sum_ite_eq' univ (0 : ZMod p), if_pos (mem_univ _), shiftClock_zero]

end BraidRep
