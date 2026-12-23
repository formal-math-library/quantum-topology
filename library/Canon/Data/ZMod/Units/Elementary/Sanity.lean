import Canon.Data.ZMod.Units.Elementary
import Mathlib.FieldTheory.Finite.Basic

namespace ZModUnitsElementarySanity

/-- Repeated squaring computes the power in `ZMod n`. -/
private theorem npowBinRec_eq_pow (n m : ℕ) (a : ZMod n) : npowBinRec m a = a ^ m := by
  induction m with
  | zero => rw [npowBinRec_zero, pow_zero]
  | succ m ih => rw [npowBinRec_succ, ih, pow_succ]

/-- If `p` is prime, every nonzero class
in `ℤ_p` has a multiplicative inverse, and `α⁻¹` is one. -/
theorem isUnit_of_ne_zero_of_prime {p : ℕ} [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    IsUnit a ∧ a * a⁻¹ = 1 :=
  ⟨isUnit_iff_ne_zero.mpr ha, ZMod.mul_inv_of_unit a (isUnit_iff_ne_zero.mpr ha)⟩

/-- Non-instance for `nt-def-unit-multiplicative-inverse-in-z-nz`: modulo the composite `6`, the
class `[2]` has no multiplicative inverse (`gcd(2, 6) = 2`). -/
theorem not_exists_two_mul_eq_one_zmod_six : ¬∃ b : ZMod 6, 2 * b = 1 := by
  decide

/-- Degenerate case for `nt-def-unit-multiplicative-inverse-in-z-nz`: on the non-unit `[2]` of
`ℤ/4ℤ`, where the source leaves `α⁻¹` undefined, Mathlib's `α⁻¹` is a junk value, not an inverse. -/
theorem two_mul_inv_ne_one_zmod_four : (2 : ZMod 4) * (2 : ZMod 4)⁻¹ ≠ 1 :=
  (by decide : ∀ x : ZMod 4, 2 * x ≠ 1) _

/-- Degenerate case for `nt-def-unit-multiplicative-inverse-in-z-nz`: for `n = 1`, `ℤ/1ℤ` is the
zero ring and its only class `[0] = [1]` is a unit. -/
theorem isUnit_zero_zmod_one : IsUnit (0 : ZMod 1) :=
  isUnit_of_subsingleton 0

/-- Degenerate case for `nt-def-unit-multiplicative-inverse-in-z-nz`: for `n = 0`, `ZMod 0 = ℤ` and
the classes with an inverse are exactly `±1`. -/
theorem isUnit_zmod_zero_iff (x : ZMod 0) : IsUnit x ↔ x = 1 ∨ x = -1 :=
  Int.isUnit_iff

/-- If `1 < d < n` and `d ∣ n`, the
class `[d]` is nonzero but not in `ℤ_n^*`. -/
theorem natCast_ne_zero_not_isUnit {n d : ℕ} (h1 : 1 < d) (h2 : d < n) (hd : d ∣ n) :
    (d : ZMod n) ≠ 0 ∧ ¬IsUnit (d : ZMod n) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  · rw [ZMod.isUnit_iff_coprime] at h
    have hg : d ∣ Nat.gcd d n := Nat.dvd_gcd dvd_rfl hd
    rw [Nat.Coprime.gcd_eq_one h] at hg
    exact absurd (Nat.le_of_dvd one_pos hg) (by omega)

/-- `(ℤ/10ℤ)^* = {[1], [3], [7], [9]}`,
of order `φ(10) = 4`. -/
theorem units_ten :
    (∀ x : ZMod 10, IsUnit x ↔ x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 9) ∧ Fintype.card (ZMod 10)ˣ = 4 := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [isUnit_iff_exists_inv]
    revert x
    decide
  · rw [ZMod.card_units_eq_totient]
    decide

/-- Degenerate case for `nt-def-multiplicative-group-of-units-modulo-n`: for `n = 1`, `(ℤ/1ℤ)^*` is
the trivial group. -/
theorem card_units_zmod_one : Fintype.card (ZMod 1)ˣ = 1 :=
  Fintype.card_unique

/-- Degenerate case for `nt-def-multiplicative-group-of-units-modulo-n`: for `n = 0`, the group is
`ℤˣ = {±1}`, of order `2`. -/
theorem natCard_units_zmod_zero : Nat.card (ZMod 0)ˣ = 2 := by
  show Nat.card ℤˣ = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- `φ(1) = 1`, `φ(2) = 1`, `φ(3) = 2`, `φ(4) = 2`,
`φ(5) = 4`, `φ(12) = 4`, and `φ(p) = p − 1` for `p` prime. -/
theorem totient_test :
    (Nat.totient 1 = 1 ∧ Nat.totient 2 = 1 ∧ Nat.totient 3 = 2 ∧ Nat.totient 4 = 2 ∧
      Nat.totient 5 = 4 ∧ Nat.totient 12 = 4) ∧
    ∀ p : ℕ, p.Prime → Nat.totient p = p - 1 :=
  ⟨by decide, fun _ hp => Nat.totient_prime hp⟩

/-- Agreement for `nt-def-euler-s-totient-function` with the source's definition: for `n ≠ 0`,
`φ(n) = |ℤ_n^*|`. -/
theorem totient_eq_card_units (n : ℕ) [NeZero n] : Nat.totient n = Fintype.card (ZMod n)ˣ :=
  (ZMod.card_units_eq_totient n).symm

/-- Degenerate case for `nt-def-euler-s-totient-function`: Mathlib sets `φ 0 = 0`, while
`|(ZMod 0)ˣ| = |ℤˣ| = 2`, so `φ(n) = |ℤ_n^*|` fails at `n = 0`, outside the source's `n > 0`. -/
theorem totient_zero_ne_natCard_units_zmod_zero :
    Nat.totient 0 = 0 ∧ Nat.card (ZMod 0)ˣ = 2 :=
  ⟨Nat.totient_zero, natCard_units_zmod_zero⟩

/-- Degenerate case for `nt-not-sum-notation-and-integer-scalar-multiples-in-zn`: the empty sum in
`ℤ_n` is `[0]`. -/
theorem sum_empty_zmod (n : ℕ) (f : ℕ → ZMod n) : ∑ i ∈ (∅ : Finset ℕ), f i = 0 :=
  Finset.sum_empty

/-- Characterisation for `nt-not-sum-notation-and-integer-scalar-multiples-in-zn`: for all
integers `k, a`, `k[a] = [ka]`. -/
theorem zsmul_intCast_zmod (n : ℕ) (k a : ℤ) : k • (a : ZMod n) = ((k * a : ℤ) : ZMod n) := by
  rw [zsmul_eq_mul, Int.cast_mul]

/-- Value for `nt-not-sum-notation-and-integer-scalar-multiples-in-zn`: in `ℤ/7ℤ`,
`3 · [5] = [15] = [1]`. -/
theorem three_zsmul_five_zmod_seven : (3 : ℤ) • (5 : ZMod 7) = 1 := by
  decide

/-- Degenerate case for `nt-not-product-notation-and-integer-powers-in-zn`: the empty product in
`ℤ_n` is `[1]`. -/
theorem prod_empty_zmod (n : ℕ) (f : ℕ → ZMod n) : ∏ i ∈ (∅ : Finset ℕ), f i = 1 :=
  Finset.prod_empty

/-- Characterisation for `nt-not-product-notation-and-integer-powers-in-zn`: for a unit `u` of
`ℤ_n` and `k : ℤ`, `u ^ (-k) = (u⁻¹) ^ k`. -/
theorem units_zpow_neg_zmod (n : ℕ) (u : (ZMod n)ˣ) (k : ℤ) : u ^ (-k) = u⁻¹ ^ k := by
  rw [zpow_neg, inv_zpow]

/-- Value for `nt-not-product-notation-and-integer-powers-in-zn`: in `(ℤ/7ℤ)^*`,
`[3] ^ (-1) = [5]`. -/
theorem three_zpow_neg_one_zmod_seven :
    ((ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 7) ^ (-1 : ℤ) : (ZMod 7)ˣ) : ZMod 7) = 5 := by
  set u := ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 7)
  have h : (u : ZMod 7) * 5 = 1 := by
    rw [ZMod.coe_unitOfCoprime]
    decide
  rw [zpow_neg_one]
  calc ((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) = ↑u⁻¹ * ((u : ZMod 7) * 5) := by rw [h, mul_one]
    _ = 5 := Units.inv_mul_cancel_left u 5

/-- Agreement for `ZMod.addVal`: on canonical representatives it returns the representative of
the sum, for every modulus `n > 0`. -/
theorem addVal_val {n : ℕ} [NeZero n] (a b : ZMod n) :
    ZMod.addVal n a.val b.val = (a + b).val := by
  unfold ZMod.addVal
  split_ifs with h
  · rw [ZMod.val_add_of_le h]
  · rw [ZMod.val_add_of_lt (by omega)]

/-- Values of `ZMod.addVal` in `ℤ/7ℤ`: `5 + 4 = 2`, the boundary `3 + 4 = 0`, and `2 + 3 = 5`
(no subtraction). -/
theorem addVal_seven : ZMod.addVal 7 5 4 = 2 ∧ ZMod.addVal 7 3 4 = 0 ∧ ZMod.addVal 7 2 3 = 5 := by
  decide

/-- Agreement for `ZMod.subVal`: on canonical representatives it returns the representative of
the difference, for every modulus `n > 0`. -/
theorem subVal_val {n : ℕ} [NeZero n] (a b : ZMod n) :
    ZMod.subVal n a.val b.val = (a - b).val := by
  unfold ZMod.subVal
  split_ifs with h
  · have hc := ZMod.val_lt (a - b)
    rcases Nat.lt_or_ge ((a - b).val + b.val) n with h2 | h2
    · have h3 := ZMod.val_add_of_lt h2
      rw [sub_add_cancel] at h3
      omega
    · have h3 := ZMod.val_add_of_le h2
      rw [sub_add_cancel] at h3
      omega
  · rw [ZMod.val_sub (by omega)]

/-- Values of `ZMod.subVal` in `ℤ/7ℤ`: `2 − 5 = 4` (negative difference), `5 − 2 = 3`, and
`3 − 3 = 0`. -/
theorem subVal_seven : ZMod.subVal 7 2 5 = 4 ∧ ZMod.subVal 7 5 2 = 3 ∧ ZMod.subVal 7 3 3 = 0 := by
  decide

/-- Agreement for `ZMod.mulVal`: on canonical representatives it returns the representative of
the product (for every `n`, including `n = 0`). -/
theorem mulVal_val (n : ℕ) (a b : ZMod n) : ZMod.mulVal n a.val b.val = (a * b).val :=
  (ZMod.val_mul a b).symm

/-- Values of `ZMod.mulVal` in `ℤ/7ℤ`: `5 · 4 = 6` and `3 · 5 = 1`. -/
theorem mulVal_seven : ZMod.mulVal 7 5 4 = 6 ∧ ZMod.mulVal 7 3 5 = 1 := by
  decide

/-- Correctness of `ZMod.invFermat`: for `p` prime and `α ≠ 0` in `ℤ_p`, `α · α^(p−2) = 1`. -/
theorem mul_invFermat {p : ℕ} [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    a * ZMod.invFermat p a = 1 := by
  have hp := (Fact.out : p.Prime).two_le
  rw [ZMod.invFermat, npowBinRec_eq_pow, ← pow_succ', show p - 2 + 1 = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one ha

/-- Value of `ZMod.invFermat`: in `ℤ/7ℤ`, `3 ^ 5 = 5`, the inverse of `3`. -/
theorem invFermat_seven_three : ZMod.invFermat 7 3 = 5 := by
  rw [ZMod.invFermat, npowBinRec_eq_pow]
  decide

/-- Non-instance for `ZMod.invFermat`: the modulus `4` is not prime, and `3 ^ (4 − 2) = 1` is not
the inverse of `3` in `ℤ/4ℤ`, although `3` is a unit there. -/
theorem invFermat_four_three : (3 : ZMod 4) * ZMod.invFermat 4 3 ≠ 1 ∧ IsUnit (3 : ZMod 4) := by
  refine ⟨?_, ?_⟩
  · rw [ZMod.invFermat, npowBinRec_eq_pow]
    decide
  · rw [isUnit_iff_exists_inv]
    decide

end ZModUnitsElementarySanity

namespace UnitsElementaryFallback

/-- Test for the fallback row of `ZMod.subVal`: with `b ≤ a + n` (`5 ≤ 2 + 7`), the
subtraction `2 − 5` in `ℤ/7ℤ` gives `4`, not the fallback value `0`. -/
theorem subVal_seven_ne_fallback : ZMod.subVal 7 2 5 = 4 ∧ ZMod.subVal 7 2 5 ≠ 0 := by
  decide

/-- Test for the fallback row of `ZMod.mulVal`: with `n = 7 ≠ 0`, the product `5 · 4` in
`ℤ/7ℤ` gives `6`, not the fallback value `5 * 4 = 20`. -/
theorem mulVal_seven_ne_fallback : ZMod.mulVal 7 5 4 = 6 ∧ ZMod.mulVal 7 5 4 ≠ 5 * 4 := by
  decide

/-- Test for the fallback row of `ZMod.invFermat`: with `p = 7 ≥ 2`, the inverse of `3` in
`ℤ/7ℤ` is `5`, not the fallback value `1`. -/
theorem invFermat_seven_ne_fallback : ZMod.invFermat 7 3 = 5 ∧ ZMod.invFermat 7 3 ≠ 1 := by
  rw [ZModUnitsElementarySanity.invFermat_seven_three]
  decide

end UnitsElementaryFallback
