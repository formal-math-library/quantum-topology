import Canon.Data.ZMod.Elementary
import Mathlib.Tactic.LinearCombination

namespace ZModElementarySanity

/-- Characterisation of `nt-not-ideal-generated-by-n-in-z`: `3ℤ` contains the multiple `6` of `3`
and not `7`, which is not a multiple of `3`.
See more: Stein, *Elementary Number Theory*, p. 22.
Catalogue: nt-not-ideal-generated-by-n-in-z. -/
theorem six_mem_three_not_seven :
    (6 : ℤ) ∈ Ideal.span {((3 : ℕ) : ℤ)} ∧ (7 : ℤ) ∉ Ideal.span {((3 : ℕ) : ℤ)} := by
  simp only [Ideal.mem_span_singleton]
  decide

/-- Degenerate case of `nt-not-ideal-generated-by-n-in-z`: for `n = 0` the ideal `0ℤ` is the zero
ideal.
See more: Stein, *Elementary Number Theory*, p. 22.
Catalogue: nt-not-ideal-generated-by-n-in-z. -/
theorem span_natCast_zero : Ideal.span {((0 : ℕ) : ℤ)} = ⊥ := by
  rw [Nat.cast_zero, Ideal.span_singleton_eq_bot]

/-- Degenerate case of `nt-not-ideal-generated-by-n-in-z`: for `n = 1` the ideal `1ℤ` is the whole
ring `ℤ`.
See more: Stein, *Elementary Number Theory*, p. 22.
Catalogue: nt-not-ideal-generated-by-n-in-z. -/
theorem span_natCast_one : Ideal.span {((1 : ℕ) : ℤ)} = ⊤ := by
  rw [Nat.cast_one, Ideal.span_singleton_one]

/-- Test for `nt-def-ring-of-integers-modulo-n` (Stein, Example 2.1.5): `ℤ/3ℤ` has three elements,
and an integer `a` lies in the class of `0`, of `1` or of `2` exactly when its remainder modulo `3`
is `0`, `1` or `2`, i.e. the classes are `{…, −3, 0, 3, …}`, `{…, −2, 1, 4, …}`, `{…, −1, 2, 5, …}`.
See more: Stein, *Elementary Number Theory*, Definition 2.1.4.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §2.5.
Catalogue: nt-def-ring-of-integers-modulo-n. -/
theorem zmod_three_classes :
    Fintype.card (ZMod 3) = 3 ∧
      ∀ a : ℤ, ((a : ZMod 3) = 0 ↔ a % 3 = 0) ∧ ((a : ZMod 3) = 1 ↔ a % 3 = 1) ∧
        ((a : ZMod 3) = 2 ↔ a % 3 = 2) := by
  refine ⟨ZMod.card 3, fun a => ⟨?_, ?_, ?_⟩⟩
  · simpa only [Int.cast_zero, Nat.cast_ofNat, Int.zero_emod] using
      ZMod.intCast_eq_intCast_iff' a 0 3
  · simpa only [Int.cast_one, Nat.cast_ofNat, Int.reduceMod] using
      ZMod.intCast_eq_intCast_iff' a 1 3
  · simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.reduceMod] using
      ZMod.intCast_eq_intCast_iff' a 2 3

/-- Characterisation of `nt-def-ring-of-integers-modulo-n` (the sources' definition as a
quotient): the isomorphism `ℤ ⧸ (n) ≃+* ZMod n` sends the class `a + nℤ` to `(a : ZMod n)`.
See more: Stein, *Elementary Number Theory*, Definition 2.1.4.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §2.5.
Catalogue: nt-def-ring-of-integers-modulo-n. -/
theorem quotientSpanNatEquivZMod_mk (n : ℕ) (a : ℤ) :
    Int.quotientSpanNatEquivZMod n (Ideal.Quotient.mk (Ideal.span {(n : ℤ)}) a) =
      (a : ZMod n) :=
  rfl

/-- Degenerate case of `nt-def-ring-of-integers-modulo-n`: for `n = 1` every integer is congruent
to `0`, so `ℤ/1ℤ` has a single element (the zero ring).
See more: Stein, *Elementary Number Theory*, Definition 2.1.4.
Catalogue: nt-def-ring-of-integers-modulo-n. -/
theorem zmod_one_subsingleton : Subsingleton (ZMod 1) :=
  inferInstance

/-- Characterisation of `nt-not-notation-for-a-residue-class`: modulo `3`, the classes of `−2` and
of `1` are equal (`−2 ≡ 1`), and the classes of `2` and of `1` are not.
See more: Stein, *Elementary Number Theory*, p. 23.
Catalogue: nt-not-notation-for-a-residue-class. -/
theorem intCast_neg_two_eq_one_mod_three :
    ((-2 : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) ∧ ((2 : ℤ) : ZMod 3) ≠ ((1 : ℤ) : ZMod 3) := by
  decide

/-- Characterisation of `nt-not-notation-for-a-residue-class`: the class of `5` is the same whether
`5` is read in `ℕ` or in `ℤ`.
See more: Stein, *Elementary Number Theory*, p. 23.
Catalogue: nt-not-notation-for-a-residue-class. -/
theorem natCast_five_eq_intCast_five : ((5 : ℕ) : ZMod 3) = ((5 : ℤ) : ZMod 3) := by
  rw [← Int.cast_natCast]
  rfl

/-- Degenerate case of `nt-not-notation-for-a-residue-class`: modulo `0` two integers have the same
class exactly when they are equal. The cast is written `Int.cast` because `ZMod 0` is `ℤ` by
definition, so a type ascription alone would insert no cast.
See more: Stein, *Elementary Number Theory*, p. 23.
Catalogue: nt-not-notation-for-a-residue-class. -/
theorem intCast_zmod_zero_eq_iff (a b : ℤ) : (Int.cast a : ZMod 0) = Int.cast b ↔ a = b := by
  rw [ZMod.intCast_eq_intCast_iff, Nat.cast_zero, Int.modEq_zero_iff]

/-- Reduction modulo `3` sends `7` and `1` to the same
class, so `7` is a lift of `1 (mod 3)`; it does not send `8` there, so `8` is not.
See more: Stein, *Elementary Number Theory*, Definition 2.1.8.
Catalogue: nt-con-reduction-modulo-n. -/
theorem seven_lifts_one_mod_three :
    Int.castRingHom (ZMod 3) 7 = Int.castRingHom (ZMod 3) 1 ∧
      Int.castRingHom (ZMod 3) 8 ≠ Int.castRingHom (ZMod 3) 1 := by
  simp only [Int.coe_castRingHom]
  exact ⟨(ZMod.intCast_eq_intCast_iff' 7 1 3).2 (by decide),
    fun h => absurd ((ZMod.intCast_eq_intCast_iff' 8 1 3).1 h) (by decide)⟩

/-- Characterisation of `nt-con-reduction-modulo-n`: every class has a lift, namely
`ZMod.cast x : ℤ`, which reduction modulo `n` sends back to `x`.
See more: Stein, *Elementary Number Theory*, Definition 2.1.8.
Catalogue: nt-con-reduction-modulo-n. -/
theorem castRingHom_cast (n : ℕ) (x : ZMod n) : Int.castRingHom (ZMod n) (x.cast : ℤ) = x := by
  rw [Int.coe_castRingHom]
  exact ZMod.intCast_zmod_cast x

/-- Degenerate case of `nt-con-reduction-modulo-n`: for `n = 0` reduction is injective, so every
class has exactly one lift.
See more: Stein, *Elementary Number Theory*, Definition 2.1.8.
Catalogue: nt-con-reduction-modulo-n. -/
theorem castRingHom_zmod_zero_injective : Function.Injective (Int.castRingHom (ZMod 0)) :=
  fun a b h => by
    rwa [Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff, Nat.cast_zero,
      Int.modEq_zero_iff] at h

/-- Characterisation of `nt-con-modular-inverse-via-extended-euclidean-algorithm` (the source's
worked example): on `(17, 61)` the extended Euclidean algorithm outputs `x = 18`, and
`17 · 18 ≡ 1 (mod 61)`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.8.
Catalogue: nt-con-modular-inverse-via-extended-euclidean-algorithm. -/
theorem gcdA_seventeen_sixtyOne :
    Int.gcdA 17 61 = 18 ∧ 17 * Int.gcdA 17 61 ≡ 1 [ZMOD 61] := by
  have hc : Int.gcdA 17 61 = 18 := by
    show Nat.gcdA 17 61 = 18
    simp (disch := decide) only [Nat.gcdA, Nat.xgcd, Nat.xgcdAux_rec, Nat.reduceMod,
      Nat.xgcd_zero_left]
    decide
  rw [hc]
  decide

/-- Characterisation of `nt-con-modular-inverse-via-extended-euclidean-algorithm` (the source's
correctness claim): when `gcd(a, n) = 1`, the output `x` satisfies `ax ≡ 1 (mod n)`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.8.
Catalogue: nt-con-modular-inverse-via-extended-euclidean-algorithm. -/
theorem mul_gcdA_modEq_one {a n : ℤ} (h : Int.gcd a n = 1) : a * Int.gcdA a n ≡ 1 [ZMOD n] := by
  have hg := Int.gcd_eq_gcd_ab a n
  rw [h, Nat.cast_one] at hg
  exact (Int.modEq_iff_dvd.2 ⟨-Int.gcdB a n, by linear_combination -hg⟩).symm

/-- Degenerate case of `nt-con-modular-inverse-via-extended-euclidean-algorithm`: for `n = 0` the
input `a = −1` is coprime to `n`, and the output is `−1`, its own inverse.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.8.
Catalogue: nt-con-modular-inverse-via-extended-euclidean-algorithm. -/
theorem gcdA_neg_one_zero : Int.gcdA (-1) 0 = -1 := by
  show -Nat.gcdA 1 0 = -1
  rw [Nat.gcdA_zero_right one_ne_zero]

/-- Characterisation of `nt-con-square-and-multiply-exponentiation` (the source's conclusion): run
in `ZMod n`, square-and-multiply computes the power `a ^ m`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.13.
Catalogue: nt-con-square-and-multiply-exponentiation. -/
theorem npowBinRec_eq_pow (n m : ℕ) (a : ZMod n) : npowBinRec m a = a ^ m := by
  induction m with
  | zero => rw [npowBinRec_zero, pow_zero]
  | succ m ih => rw [npowBinRec_succ, ih, pow_succ]

/-- Characterisation of `nt-con-square-and-multiply-exponentiation` on a value: with
`13 = 1101₂`, the procedure gives `2 ^ 13 ≡ 2 (mod 7)`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.13.
Catalogue: nt-con-square-and-multiply-exponentiation. -/
theorem npowBinRec_thirteen_two_mod_seven : npowBinRec 13 (2 : ZMod 7) = 2 := by
  decide

/-- Degenerate case of `nt-con-square-and-multiply-exponentiation`: the exponent `0` (no binary
digits) gives the empty product `1`, and the exponent `1` gives `a`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.13.
Catalogue: nt-con-square-and-multiply-exponentiation. -/
theorem npowBinRec_zero_one (n : ℕ) (a : ZMod n) : npowBinRec 0 a = 1 ∧ npowBinRec 1 a = a := by
  refine ⟨npowBinRec_zero a, ?_⟩
  rw [npowBinRec_succ, npowBinRec_zero, one_mul]

/-- Test for `nt-con-chinese-remainder-theorem-algorithm` (the source's worked example, also
Sage's `CRT(2, 3, 3, 5)`): for `x ≡ 2 (mod 3)`, `x ≡ 3 (mod 5)` the algorithm finds
`2 · 3 − 1 · 5 = 1`, so `c = 2`, and outputs `x = 2 + (3 − 2) · 2 · 3 = 8`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.2.3 (Chinese Remainder Theorem).
Catalogue: nt-con-chinese-remainder-theorem-algorithm. -/
theorem chineseRemainderXgcd_three_five : Int.chineseRemainderXgcd 3 5 2 3 = 8 := by
  have hc : Int.gcdA 3 5 = 2 := by
    show Nat.gcdA 3 5 = 2
    simp (disch := decide) only [Nat.gcdA, Nat.xgcd, Nat.xgcdAux_rec, Nat.reduceMod,
      Nat.xgcd_zero_left]
    decide
  simp only [Int.chineseRemainderXgcd, hc]
  decide

/-- Characterisation of `nt-con-chinese-remainder-theorem-algorithm` on the second step of the
Sunzi problem (`x ≡ 8 (mod 15)`, `x ≡ 2 (mod 7)`): `1 · 15 − 2 · 7 = 1`, so the output is
`8 + (2 − 8) · 1 · 15 = −82`, the unreduced integer, which is `≡ 23 (mod 105)`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.2.3 (Chinese Remainder Theorem).
Catalogue: nt-con-chinese-remainder-theorem-algorithm. -/
theorem chineseRemainderXgcd_sunzi :
    Int.chineseRemainderXgcd 15 7 8 2 = -82 ∧
      Int.chineseRemainderXgcd 15 7 8 2 ≡ 23 [ZMOD 105] := by
  have hc : Int.gcdA 15 7 = 1 := by
    show Nat.gcdA 15 7 = 1
    simp (disch := decide) only [Nat.gcdA, Nat.xgcd, Nat.xgcdAux_rec, Nat.reduceMod,
      Nat.xgcd_zero_left]
    decide
  simp only [Int.chineseRemainderXgcd, hc]
  decide

/-- Characterisation of `nt-con-chinese-remainder-theorem-algorithm` (the source's correctness
claim): for coprime `m, n` and any `a, b`, the output `x` satisfies `x ≡ a (mod m)` and
`x ≡ b (mod n)`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.2.3 (Chinese Remainder Theorem).
Catalogue: nt-con-chinese-remainder-theorem-algorithm. -/
theorem chineseRemainderXgcd_modEq {m n : ℤ} (h : Int.gcd m n = 1) (a b : ℤ) :
    Int.chineseRemainderXgcd m n a b ≡ a [ZMOD m] ∧
      Int.chineseRemainderXgcd m n a b ≡ b [ZMOD n] := by
  have hg := Int.gcd_eq_gcd_ab m n
  rw [h, Nat.cast_one] at hg
  unfold Int.chineseRemainderXgcd
  exact ⟨Int.modEq_iff_dvd.2 ⟨-((b - a) * Int.gcdA m n), by ring⟩,
    Int.modEq_iff_dvd.2 ⟨(b - a) * Int.gcdB m n, by linear_combination (b - a) * hg⟩⟩

/-- Degenerate case of `nt-con-chinese-remainder-theorem-algorithm`: with `m = 1` the congruence
modulo `m` is empty, the extended Euclidean algorithm gives `c = 1` (`1 · 1 + 0 · n = 1`), and
the output is `a + (b − a) = b` exactly, for every `n`, `a`, `b`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.2.3 (Chinese Remainder Theorem).
Catalogue: nt-con-chinese-remainder-theorem-algorithm. -/
theorem chineseRemainderXgcd_one_left (n a b : ℤ) : Int.chineseRemainderXgcd 1 n a b = b := by
  have hc : Int.gcdA 1 n = 1 := by
    show Nat.gcdA 1 n.natAbs = 1
    rw [Nat.gcdA, Nat.xgcd, Nat.xgcdAux_rec Nat.one_pos, Nat.mod_one, Nat.xgcd_zero_left]
  simp only [Int.chineseRemainderXgcd, hc]
  ring

end ZModElementarySanity
