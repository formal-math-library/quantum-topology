import Canon.Data.Nat.Digits.Schoolbook

namespace Nat.Schoolbook.Sanity

/-- `QuoRem(7, -2) = (⌊-7/2⌋, 7 mod -2) = (-4, -1)`: floor quotient, remainder with the sign of the
divisor (Euclidean division gives `(-3, 1)`, truncating division `(-3, 1)`).
Catalogue: nt-not-quorem-x-y. -/
theorem quoRem_seven_neg_two : Int.quoRem 7 (-2) = (-4, -1) := by decide

/-- `QuoRem(-7, 2) = (-4, 1)` (truncating division gives `(-3, -1)`).
Catalogue: nt-not-quorem-x-y. -/
theorem quoRem_neg_seven_two : Int.quoRem (-7) 2 = (-4, 1) := by decide

/-- Degenerate divisor: `QuoRem(x, 0) = (0, x)`, the value decided outside the source's range.
Catalogue: nt-not-quorem-x-y. -/
theorem quoRem_zero_right (x : ℤ) : Int.quoRem x 0 = (0, x) := by simp [Int.quoRem]

/-- Zero is represented by the sign bit `false` and the empty digit vector, in every base.
Catalogue: nt-def-radix-base-b-representation-of-an-integer. -/
theorem radixRepr_zero (B : ℕ) : Int.radixRepr B 0 = (false, []) := by simp [Int.radixRepr]

/-- `-1234` in base `10` is the sign bit `true` with the little-endian digits `4, 3, 2, 1`.
Catalogue: nt-def-radix-base-b-representation-of-an-integer. -/
theorem radixRepr_neg_1234 : Int.radixRepr 10 (-1234) = (true, [4, 3, 2, 1]) := by
  norm_num [Int.radixRepr]

/-- `B^k - 1` has `k` digits all equal to `B - 1`; here `16^3 - 1 = (F F F)_16`.
Catalogue: nt-def-radix-base-b-representation-of-an-integer. -/
theorem radixRepr_4095 : Int.radixRepr 16 4095 = (false, [15, 15, 15]) := by
  norm_num [Int.radixRepr]

/-- The sign bit `true` with digits `4, 3, 2, 1` in base `10` represents `-1234`.
Catalogue: nt-def-radix-base-b-representation-of-an-integer. -/
theorem ofRadixRepr_neg_1234 : Int.ofRadixRepr 10 (true, [4, 3, 2, 1]) = -1234 := by decide

/-- Every integer is recovered from its base-`B` representation.
Catalogue: nt-def-radix-base-b-representation-of-an-integer. -/
theorem ofRadixRepr_radixRepr (B : ℕ) (a : ℤ) : Int.ofRadixRepr B (Int.radixRepr B a) = a := by
  show (if decide (a < 0) = true then (-1 : ℤ) else 1) *
      ((Nat.ofDigits B (Nat.digits B a.natAbs) : ℕ) : ℤ) = a
  rw [Nat.ofDigits_digits]
  by_cases h : a < 0
  · rw [if_pos (decide_eq_true h), Int.ofNat_natAbs_of_nonpos h.le]
    ring
  · rw [if_neg (fun hc => h (of_decide_eq_true hc)), Int.natAbs_of_nonneg (not_lt.mp h)]
    ring

/-- `99 + 1 = 100` in base `10`: the carry propagates through the second loop into `c_k`.
Catalogue: nt-con-schoolbook-addition-algorithm. -/
theorem schoolbookAdd_99_1 : Nat.schoolbookAdd 10 [9, 9] [1] = [0, 0, 1] := by decide

/-- `1 + 99 = 100` in base `10`: the case `k < l` (the source swaps the summands).
Catalogue: nt-con-schoolbook-addition-algorithm. -/
theorem schoolbookAdd_1_99 : Nat.schoolbookAdd 10 [1] [9, 9] = [0, 0, 1] := by decide

/-- `2 + 3 = (0 5)_10`: the output has `k + 1` digits, the top digit `c_k = 0` being kept.
Catalogue: nt-con-schoolbook-addition-algorithm. -/
theorem schoolbookAdd_2_3 : Nat.schoolbookAdd 10 [2] [3] = [5, 0] := by decide

/-- `100 - 1 = 99` in base `10`: the borrow propagates, and the final carry is `0` since `a ≥ b`.
Catalogue: nt-con-schoolbook-subtraction-algorithm. -/
theorem schoolbookSub_100_1 : Nat.schoolbookSub 10 [0, 0, 1] [1] = ([9, 9, 0], 0) := by decide

/-- `1 - 2` in base `10`: `c_0 = 9`, final carry `-1`, and `b - a = 10 - 9 = 1`.
Catalogue: nt-con-schoolbook-subtraction-algorithm. -/
theorem schoolbookSub_1_2 : Nat.schoolbookSub 10 [1] [2] = ([9], -1) := by decide

/-- `43 - 5 = 38` in base `10`: a borrow out of the first column, none out of the last.
Catalogue: nt-con-schoolbook-subtraction-algorithm. -/
theorem schoolbookSub_43_5 : Nat.schoolbookSub 10 [3, 4] [5] = ([8, 3], 0) := by decide

/-- `99 · 99 = 9801` in base `10`: every row ends with a non-zero carry `c_{i+l}`.
Catalogue: nt-con-schoolbook-multiplication-algorithm. -/
theorem schoolbookMul_99_99 : Nat.schoolbookMul 10 [9, 9] [9, 9] = [1, 0, 8, 9] := by decide

/-- `12 · 34 = 408 = (0 4 0 8)_10`: the output has `k + l` digits, leading zero kept.
Catalogue: nt-con-schoolbook-multiplication-algorithm. -/
theorem schoolbookMul_12_34 : Nat.schoolbookMul 10 [2, 1] [4, 3] = [8, 0, 4, 0] := by decide

/-- `3 · 3 = 9 = (1 0 0 1)_2` in base `2`.
Catalogue: nt-con-schoolbook-multiplication-algorithm. -/
theorem schoolbookMul_binary : Nat.schoolbookMul 2 [1, 1] [1, 1] = [1, 0, 0, 1] := by decide

/-- `1234 = 7 · 176 + 2` in base `10`: quotient digits `(0 1 7 6)_10`, remainder `2`.
Catalogue: nt-con-division-with-remainder-algorithm-for-a-single-digit-base-b. -/
theorem schoolbookDivDigit_1234_7 :
    Nat.schoolbookDivDigit 10 7 [4, 3, 2, 1] = ([6, 7, 1, 0], 2) := by decide

/-- The quotient and remainder satisfy `a = q · b₀ + r`, for every base and every digit vector.
Catalogue: nt-con-division-with-remainder-algorithm-for-a-single-digit-base-b. -/
theorem schoolbookDivDigit_spec (B b₀ : ℕ) (a : List ℕ) :
    Nat.ofDigits B (Nat.schoolbookDivDigit B b₀ a).1 * b₀ + (Nat.schoolbookDivDigit B b₀ a).2 =
      Nat.ofDigits B a := by
  induction a with
  | nil => simp [Nat.schoolbookDivDigit]
  | cons x as ih =>
    have h : Nat.schoolbookDivDigit B b₀ (x :: as) =
        (((Nat.schoolbookDivDigit B b₀ as).2 * B + x) / b₀ :: (Nat.schoolbookDivDigit B b₀ as).1,
          ((Nat.schoolbookDivDigit B b₀ as).2 * B + x) % b₀) := rfl
    rw [h]
    generalize Nat.schoolbookDivDigit B b₀ as = s at ih ⊢
    rw [Nat.ofDigits_cons, Nat.ofDigits_cons, ← ih]
    have hd := Nat.div_add_mod (s.2 * B + x) b₀
    nlinarith [hd]

/-- The remainder is less than a non-zero divisor.
Catalogue: nt-con-division-with-remainder-algorithm-for-a-single-digit-base-b. -/
theorem schoolbookDivDigit_snd_lt (B b₀ : ℕ) (a : List ℕ) (h : 0 < b₀) :
    (Nat.schoolbookDivDigit B b₀ a).2 < b₀ := by
  cases a with
  | nil => exact h
  | cons x as => exact Nat.mod_lt _ h

/-- `1234 = 87 · 14 + 16` in base `10` with the normalised divisor `87`: quotient `(0 1 4)_10`.
Catalogue: nt-con-long-division-algorithm. -/
theorem longDivNormalized_1234_87 :
    Nat.longDivNormalized 10 [4, 3, 2, 1] [7, 8] = ([4, 1, 0], 16) := by decide

/-- `4790 = 599 · 7 + 597` in base `10`: the estimate `⌊47 / 5⌋ = 9` exceeds the true digit `7`
by two, and the correction loop runs twice.
Catalogue: nt-con-long-division-algorithm. -/
theorem longDivNormalized_4790_599 :
    Nat.longDivNormalized 10 [0, 9, 7, 4] [9, 9, 5] = ([7, 0], 597) := by decide

/-- The case `k < l`: `q = 0` (the empty vector) and `r = a`.
Catalogue: nt-con-long-division-algorithm. -/
theorem longDivNormalized_short : Nat.longDivNormalized 10 [5] [7, 8] = ([], 5) := by decide

/-- `1000 = 7 · 142 + 6` in base `16`: the divisor `7` is normalised to `14` by one doubling, and
the remainder `12` of `2000 ÷ 14` is shifted back to `6`.
Catalogue: nt-con-long-division-algorithm. -/
theorem longDiv_1000_7 : Nat.longDiv 4 [8, 14, 3] [7] = ([14, 8, 0, 0], 6) := by decide

/-- `43981 = 18 · 2443 + 7` in base `16` (`0xABCD = 0x12 · 0x98B + 7`), with a two-digit divisor
normalised by three doublings.
Catalogue: nt-con-long-division-algorithm. -/
theorem longDiv_43981_18 :
    Nat.longDiv 4 [13, 12, 11, 10] [2, 1] = ([11, 8, 9, 0], 7) := by decide

/-- ⸢RUN NIKITA⸣ encodes to `143338425831991`.
Catalogue: nt-con-base-27-encoding-of-a-phrase-as-a-number. -/
theorem base27Encode_run_nikita :
    Nat.base27Encode? ['R', 'U', 'N', ' ', 'N', 'I', 'K', 'I', 'T', 'A'] =
      some 143338425831991 := by decide

/-- ⸢BA⸣ encodes to `2 · 27 + 1 = 55`: the first character is the most significant digit.
Catalogue: nt-con-base-27-encoding-of-a-phrase-as-a-number. -/
theorem base27Encode_BA : Nat.base27Encode? ['B', 'A'] = some 55 := by decide

/-- A lower-case letter is not in the alphabet: ⸢a⸣ has no encoding.
Catalogue: nt-con-base-27-encoding-of-a-phrase-as-a-number. -/
theorem base27Encode_lower : Nat.base27Encode? ['a'] = none := by decide

end Nat.Schoolbook.Sanity
