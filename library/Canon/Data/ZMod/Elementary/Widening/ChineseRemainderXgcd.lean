import Canon.Data.ZMod.Elementary
import Mathlib.Tactic.LinearCombination

namespace ZModElementaryWidening.ChineseRemainder

/-- An instance of `nt-con-chinese-remainder-theorem-algorithm` at a negative modulus: at `m = −3`,
`n = 5`, `a = 2`, `b = 3` the algorithm outputs `x = 8` (here `c = Int.gcdA (−3) 5 = −2`, so
`x = 2 + (3 − 2) · (−2) · (−3)`), and `x ≡ 2 (mod −3)`, `x ≡ 3 (mod 5)`; the moduli are coprime and
`m = −3` is not positive, which the module's statement of the source's hypothesis allows.
See more: Stein, *Elementary Number Theory*, Algorithm 2.2.3 (Chinese Remainder Theorem).
Catalogue: nt-con-chinese-remainder-theorem-algorithm. -/
theorem chineseRemainderXgcd_neg_three_five :
    Int.chineseRemainderXgcd (-3) 5 2 3 = 8 ∧
      Int.chineseRemainderXgcd (-3) 5 2 3 ≡ 2 [ZMOD (-3)] ∧
      Int.chineseRemainderXgcd (-3) 5 2 3 ≡ 3 [ZMOD 5] ∧
      Int.gcd (-3) 5 = 1 ∧ ¬ (0 < (-3 : ℤ)) := by
  have hc : Int.gcdA (-3) 5 = -2 := by
    show -(Nat.gcdA 3 5 : ℤ) = -2
    simp (disch := decide) only [Nat.gcdA, Nat.xgcd, Nat.xgcdAux_rec, Nat.reduceMod,
      Nat.xgcd_zero_left]
    decide
  simp only [Int.chineseRemainderXgcd, hc]
  decide

/-- Widening of `nt-con-chinese-remainder-theorem-algorithm` to moduli that are not coprime: at
`m = 4`, `n = 6`, `a = 1`, `b = 2` the algorithm is still defined and outputs `x = −3` (here
`c = Int.gcdA 4 6 = −1`, from `(−1) · 4 + 1 · 6 = 2`), which is `≡ 1 (mod 4)` but not
`≡ 2 (mod 6)`; the moduli have `gcd(4, 6) = 2`, so the source's coprimality fails.
See more: Stein, *Elementary Number Theory*, Algorithm 2.2.3 (Chinese Remainder Theorem).
Catalogue: nt-con-chinese-remainder-theorem-algorithm. -/
theorem chineseRemainderXgcd_four_six :
    Int.chineseRemainderXgcd 4 6 1 2 = -3 ∧
      Int.chineseRemainderXgcd 4 6 1 2 ≡ 1 [ZMOD 4] ∧
      ¬ Int.chineseRemainderXgcd 4 6 1 2 ≡ 2 [ZMOD 6] ∧
      Int.gcd 4 6 ≠ 1 := by
  have hc : Int.gcdA 4 6 = -1 := by
    show Nat.gcdA 4 6 = -1
    simp (disch := decide) only [Nat.gcdA, Nat.xgcd, Nat.xgcdAux_rec, Nat.reduceMod,
      Nat.xgcd_zero_left]
    decide
  simp only [Int.chineseRemainderXgcd, hc]
  decide

/-- The printed case of `nt-con-chinese-remainder-theorem-algorithm` given back, narrowed to
positive moduli: for coprime
positive moduli `m, n` and any integers `a, b`, the output `x` satisfies `x ≡ a (mod m)` and
`x ≡ b (mod n)`. The positivity hypotheses are not used by the proof.
See more: Stein, *Elementary Number Theory*, Algorithm 2.2.3 (Chinese Remainder Theorem).
Catalogue: nt-con-chinese-remainder-theorem-algorithm. -/
theorem chineseRemainderXgcd_modEq_of_pos {m n : ℤ} (_hm : 0 < m) (_hn : 0 < n)
    (h : Int.gcd m n = 1) (a b : ℤ) :
    Int.chineseRemainderXgcd m n a b ≡ a [ZMOD m] ∧
      Int.chineseRemainderXgcd m n a b ≡ b [ZMOD n] := by
  have hg := Int.gcd_eq_gcd_ab m n
  rw [h, Nat.cast_one] at hg
  unfold Int.chineseRemainderXgcd
  exact ⟨Int.modEq_iff_dvd.2 ⟨-((b - a) * Int.gcdA m n), by ring⟩,
    Int.modEq_iff_dvd.2 ⟨(b - a) * Int.gcdB m n, by linear_combination (b - a) * hg⟩⟩

end ZModElementaryWidening.ChineseRemainder
