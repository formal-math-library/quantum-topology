/-
Integers written with two natural numbers, and their arithmetic in polynomial time.
-/
import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.Complexity.PolyTime.NatSub
import Canon.Lemmas.Complexity.PolyTime.Cases

/-!
# Integers as differences of natural numbers, in polynomial time

An integer is written with two natural numbers `(a, b)`, which stand for `a - b`
(`Complexity.NatDiff`); the normal form has one of the two equal to `0`
(`Complexity.NatDiff.ofInt`).  The opposite, the test for zero, the combination `p * b - h * a`
and the exact quotient of integers written in this way are computed in polynomial time
(`Complexity.PolyTime`); the quotient returns the normal form
(`Complexity.NatDiff.quot_eq_ofInt`).
-/

namespace Complexity

open PCode

variable {α : Type} [PCode α]

/-- Two natural numbers `(a, b)` that stand for the integer `a - b`. -/
abbrev NatDiff : Type :=
  ℕ × ℕ

namespace NatDiff

/-- The integer `a - b` that the two numbers `(a, b)` stand for. -/
def val (x : NatDiff) : ℤ :=
  (x.1 : ℤ) - x.2

/-- The integer `z` written with two natural numbers, one of which vanishes. -/
def ofInt (z : ℤ) : NatDiff :=
  (z.toNat, (-z).toNat)

/-- The same integer written with two natural numbers, one of which vanishes. -/
def norm (x : NatDiff) : NatDiff :=
  (x.1 - x.2, x.2 - x.1)

/-- The opposite of an integer written with two natural numbers. -/
def neg (x : NatDiff) : NatDiff :=
  (x.2, x.1)

/-- Whether the two numbers stand for the integer `0`. -/
def isZero (x : NatDiff) : Bool :=
  decide (x.1 = x.2)

/-- The integer `p * b - h * a`, all integers written with two natural numbers. -/
def mulSub (p b h a : NatDiff) : NatDiff :=
  (p.1 * b.1 + p.2 * b.2 + (h.1 * a.2 + h.2 * a.1), p.1 * b.2 + p.2 * b.1 + (h.1 * a.1 + h.2 * a.2))

/-- The quotient of two integers written with two natural numbers each, when the division is
exact; the quotient by `0` is `0`. -/
def quot (x d : NatDiff) : NatDiff :=
  ((x.1 - x.2) / (d.1 - d.2) + (x.2 - x.1) / (d.2 - d.1),
    (x.1 - x.2) / (d.2 - d.1) + (x.2 - x.1) / (d.1 - d.2))

/-- The normal form of `z` stands for `z`. -/
theorem val_ofInt (z : ℤ) : (ofInt z).val = z := by
  unfold val ofInt
  omega

/-- The normal form of a pair stands for the same integer. -/
theorem val_norm (x : NatDiff) : (norm x).val = x.val := by
  unfold val norm
  omega

/-- The normal form of a pair is the normal form of its integer. -/
theorem norm_eq_ofInt (x : NatDiff) : norm x = ofInt x.val := by
  unfold val norm ofInt
  ext <;> simp

/-- The opposite of the normal form of `z` is the normal form of `-z`. -/
theorem neg_ofInt (z : ℤ) : neg (ofInt z) = ofInt (-z) := by
  unfold neg ofInt
  simp

/-- The test for zero holds exactly when the pair stands for `0`. -/
theorem isZero_iff (x : NatDiff) : isZero x = true ↔ x.val = 0 := by
  unfold isZero val
  simp
  omega

/-- `mulSub p b h a` stands for `p * b - h * a`. -/
theorem val_mulSub (p b h a : NatDiff) :
    (mulSub p b h a).val = p.val * b.val - h.val * a.val := by
  unfold val mulSub
  push_cast
  ring

/-- The quotient of `x` by a divisor `d` of `x` other than `0`. -/
theorem quot_eq_ofInt (x d : NatDiff) (w : ℤ) (hd : d.val ≠ 0) (h : x.val = w * d.val) :
    quot x d = ofInt w := by
  unfold val at hd h
  rcases lt_trichotomy d.1 d.2 with hlt | heq | hgt
  · have hd0 : d.1 - d.2 = 0 := Nat.sub_eq_zero_of_le hlt.le
    have hpos : 0 < d.2 - d.1 := Nat.sub_pos_of_lt hlt
    have hneg : ((d.1 : ℤ) - d.2) < 0 := by omega
    rcases le_or_gt x.1 x.2 with hx | hx
    · have hw : 0 ≤ w := by
        by_contra hw
        have := mul_pos_of_neg_of_neg (not_le.1 hw) hneg
        omega
      obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le hw
      have hk : x.2 - x.1 = v * (d.2 - d.1) := by
        zify [hx, hlt.le]
        linarith
      have hx0 : x.1 - x.2 = 0 := Nat.sub_eq_zero_of_le hx
      simp [quot, ofInt, hd0, hx0, hk, Nat.mul_div_cancel _ hpos]
    · have hw : w ≤ 0 := by
        by_contra hw
        have := mul_neg_of_pos_of_neg (not_le.1 hw) hneg
        omega
      obtain ⟨v, rfl⟩ : ∃ v : ℕ, w = -(v : ℤ) := ⟨(-w).toNat, by omega⟩
      have hk : x.1 - x.2 = v * (d.2 - d.1) := by
        zify [hx.le, hlt.le]
        linarith
      have hx0 : x.2 - x.1 = 0 := Nat.sub_eq_zero_of_le hx.le
      simp [quot, ofInt, hd0, hx0, hk, Nat.mul_div_cancel _ hpos]
  · exact absurd (by rw [heq]; simp) hd
  · have hd0 : d.2 - d.1 = 0 := Nat.sub_eq_zero_of_le hgt.le
    have hpos : 0 < d.1 - d.2 := Nat.sub_pos_of_lt hgt
    have hposz : 0 < ((d.1 : ℤ) - d.2) := by omega
    rcases le_or_gt x.2 x.1 with hx | hx
    · have hw : 0 ≤ w := by
        by_contra hw
        have := mul_neg_of_neg_of_pos (not_le.1 hw) hposz
        omega
      obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le hw
      have hk : x.1 - x.2 = v * (d.1 - d.2) := by
        zify [hx, hgt.le]
        linarith
      have hx0 : x.2 - x.1 = 0 := Nat.sub_eq_zero_of_le hx
      simp [quot, ofInt, hd0, hx0, hk, Nat.mul_div_cancel _ hpos]
    · have hw : w ≤ 0 := by
        by_contra hw
        have := mul_pos (not_le.1 hw) hposz
        omega
      obtain ⟨v, rfl⟩ : ∃ v : ℕ, w = -(v : ℤ) := ⟨(-w).toNat, by omega⟩
      have hk : x.2 - x.1 = v * (d.1 - d.2) := by
        zify [hx.le, hgt.le]
        linarith
      have hx0 : x.1 - x.2 = 0 := Nat.sub_eq_zero_of_le hx.le
      simp [quot, ofInt, hd0, hx0, hk, Nat.mul_div_cancel _ hpos]

end NatDiff

section Operations

variable {f g h k : α → NatDiff}

/-- The normal form of an integer written with two natural numbers is computed in polynomial
time. -/
@[fun_prop]
theorem PolyTime.natDiffNorm (hf : PolyTime f) : PolyTime fun a => (f a).norm := by
  unfold NatDiff.norm
  fun_prop

/-- The opposite of an integer written with two natural numbers is computed in polynomial
time. -/
@[fun_prop]
theorem PolyTime.natDiffNeg (hf : PolyTime f) : PolyTime fun a => (f a).neg := by
  unfold NatDiff.neg
  fun_prop

/-- The test for zero of an integer written with two natural numbers is computed in polynomial
time. -/
@[fun_prop]
theorem PolyTime.natDiffIsZero (hf : PolyTime f) : PolyTime fun a => (f a).isZero := by
  unfold NatDiff.isZero
  fun_prop

/-- The integer `p * b - h * a` is computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.natDiffMulSub (hf : PolyTime f) (hg : PolyTime g) (hh : PolyTime h)
    (hk : PolyTime k) : PolyTime fun a => NatDiff.mulSub (f a) (g a) (h a) (k a) := by
  unfold NatDiff.mulSub
  fun_prop

/-- The exact quotient of two integers written with two natural numbers each is computed in
polynomial time. -/
@[fun_prop]
theorem PolyTime.natDiffQuot (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => NatDiff.quot (f a) (g a) := by
  unfold NatDiff.quot
  fun_prop

end Operations

end Complexity
