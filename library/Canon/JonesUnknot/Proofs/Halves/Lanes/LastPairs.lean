/-
The last pairs of discs, excluded one by one.
-/
import Canon.JonesUnknot.Proofs.Halves.StrandTests

/-!
# The last pairs of discs

Nearly all pairs of discs that do not make up a diagram with the least number of crossings are
excluded many at a time.  For each of the few others a strand is named that is too long.

* `RefinedNotions.JonesUnknot.LongStrand`: the second disc of such a pair, and the strand.
* `RefinedNotions.JonesUnknot.excludedBy`: the lanes of the second discs.
* `RefinedNotions.JonesUnknot.Draws.testBit_excludedBy`: they are not drawn together with the first
  disc.
-/

open scoped Manifold

namespace RefinedNotions.JonesUnknot

/-- A disc and a strand that is too long in the diagram made up of another disc and this one. -/
structure LongStrand where
  /-- The number of the disc. -/
  word : ℕ
  /-- The number of its letters. -/
  letters : ℕ
  /-- The picture of the disc that belongs to the diagram. -/
  picture : ℕ
  /-- The strand has one more crossing. -/
  length : ℕ
  /-- The shorter way has one more corner. -/
  corners : ℕ
  /-- The darts of the strand and of the corners. -/
  darts : ℕ

/-- The lanes of `y` in which the number `a` has its last `w` digits in the columns `d`. -/
def lanesWith (d : ℕ → ℕ) (a y w : ℕ) : ℕ :=
  w.rec y fun k z => cond (Nat.beq (Nat.mod (Nat.shiftRight a k) 2) 1) (Nat.land (d k) z)
    (Nat.xor z (Nat.land (d k) z))

/-- The number `c` is a word of `N` letters and has at most `96` digits. -/
def isWordOf (c N : ℕ) : Bool :=
  and (Nat.beq (Nat.shiftRight c (Nat.mul 8 N)) 1) (Nat.beq (Nat.shiftRight c 96) 0)

/-- The lanes of `y` with discs that have `m` ends and do not make up a diagram with the disc of the
number `c`, a word of `N` letters.  The columns `d` have the numbers of the discs in the lanes, and
the columns `p` their pictures. -/
def excludedBy (m : ℕ) (d p : ℕ → ℕ) (y c N : ℕ) (l : List LongStrand) : ℕ :=
  l.rec 0 fun e _ z => Nat.lor z <|
    cond (and (and (isWordOf c N) (isWordOf e.word e.letters)) <| and (Nat.blt e.picture 32)
        (haveLongStrand c N e.word e.letters m e.picture e.length e.corners e.darts))
      (lanesWith p e.picture (lanesWith d e.word y 96) 5) 0

variable {d p : ℕ → ℕ} {a j w y : ℕ}

/-- These are the lanes with the number. -/
theorem testBit_lanesWith : ∀ {w : ℕ}, (lanesWith d a y w).testBit j =
    (y.testBit j && decide (∀ k < w, (d k).testBit j = a.testBit k))
  | 0 => by simp [lanesWith]
  | w + 1 => by
    change (cond (Nat.beq (a >>> w % 2) 1) (d w &&& lanesWith d a y w)
      (lanesWith d a y w ^^^ (d w &&& lanesWith d a y w))).testBit j = _
    have h1 : Nat.beq (a >>> w % 2) 1 = a.testBit w := by
      rw [Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
      cases a.testBit w <;> rfl
    simp only [h1, Nat.forall_lt_succ_right, Bool.decide_and]
    cases h2 : a.testBit w
    · rw [cond_false, Nat.testBit_xor, Nat.testBit_and, testBit_lanesWith]
      cases (d w).testBit j <;> simp
    · rw [cond_true, Nat.testBit_and, testBit_lanesWith]
      cases (d w).testBit j <;> simp

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {A B : Disc}
  {b c m N s : ℕ}

/-- Numbers with the same digits are equal. -/
theorem eq_of_testBit_lanesWith (h : (lanesWith d a y w).testBit j = true)
    (hd : ∀ k < w, (d k).testBit j = b.testBit k) (ha : a < 2 ^ w) (hb : b < 2 ^ w) : a = b := by
  rw [testBit_lanesWith, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < w
  · exact (h.2 k hk).symm.trans (hd k hk)
  · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hk))),
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hk)))]

/-- These are the digits of a word. -/
theorem isWordOf_iff : isWordOf c N = true ↔ c / 256 ^ N = 1 ∧ c < 2 ^ 96 := by
  rw [isWordOf, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]
  change c >>> (8 * N) = 1 ∧ c >>> 96 = 0 ↔ _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_mul, Nat.div_eq_zero_iff_lt
    (by norm_num), show 2 ^ 8 = 256 by norm_num]

/-- **The discs in these lanes are not drawn together with the first disc.** -/
theorem Draws.testBit_excludedBy (h : Draws K A (B.turn s)) (hA : Spells c A) (hB : Spells b B)
    (hm : A.rim.length = m) (hA' : A.size ≤ 32) (hB' : B.size ≤ 64) (hb : b < 2 ^ 96)
    (hs : s < 2 ^ 5) (hd : ∀ k < 96, (d k).testBit j = b.testBit k)
    (hp : ∀ k < 5, (p k).testBit j = s.testBit k) (l : List LongStrand) :
    (excludedBy m d p y c N l).testBit j = false := by
  induction l with
  | nil => exact Nat.zero_testBit j
  | cons e l ih =>
    change (excludedBy m d p y c N l ||| cond _ _ _).testBit j = false
    rw [Nat.testBit_or, ih, Bool.false_or, Bool.eq_false_iff]
    intro h1
    cases h2 : (isWordOf c N && isWordOf e.word e.letters) && (Nat.blt e.picture 32 &&
      haveLongStrand c N e.word e.letters m e.picture e.length e.corners e.darts) with
    | false =>
      rw [h2, cond_false, Nat.zero_testBit] at h1
      exact Bool.false_ne_true h1
    | true =>
      rw [h2, cond_true] at h1
      simp only [Bool.and_eq_true, isWordOf_iff, Nat.blt_eq] at h2
      obtain ⟨⟨⟨hc, -⟩, hN, hw⟩, h3, h4⟩ := h2
      have h5 := h1
      rw [testBit_lanesWith, Bool.and_eq_true] at h5
      obtain rfl := eq_of_testBit_lanesWith h5.1 hd hw hb
      obtain rfl := eq_of_testBit_lanesWith h1 hp h3 hs
      subst hm
      exact hA.not_draws hc hA' hB hN hB' h4 h

end RefinedNotions.JonesUnknot
