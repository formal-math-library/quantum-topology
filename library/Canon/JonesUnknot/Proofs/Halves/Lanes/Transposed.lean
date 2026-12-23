/-
Columns of binary digits are written as rows.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Basic

/-!
# Transposed columns

Columns of binary digits, one for each place of a digit, are written one after the other in a long
number.  When digits of the places of its bits are exchanged, it contains the rows instead.

* `RefinedNotions.Lanes.exchangeDigits`: two digits of all places are exchanged.
* `RefinedNotions.Lanes.rows`: the rows.
* `RefinedNotions.Lanes.testBit_rows`: these are the right ones.
-/

namespace RefinedNotions.Lanes

/-- The bits below `2 ^ n` whose places have the digit `s`. -/
def withDigit (s n : ℕ) : ℕ :=
  n.rec 0 fun n y => bif n.beq s then (1 <<< 2 ^ n - 1) <<< 2 ^ n else y ^^^ y <<< 2 ^ n

variable {s n k l p x : ℕ}

/-- These are the right bits. -/
theorem testBit_withDigit : ∀ {n p : ℕ}, s < n →
    (withDigit s n).testBit p = (decide (p < 2 ^ n) && p.testBit s)
  | n + 1, p, h => by
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
    rw [withDigit]
    dsimp only
    rw [← withDigit]
    by_cases hn : n = s
    · subst hn
      rw [show n.beq n = true from Nat.beq_refl n, cond_true, Nat.testBit_shiftLeft,
        Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_eq_decide_div_mod_eq]
      have h1 := Nat.div_add_mod p (2 ^ n)
      have h2 := Nat.mod_lt p (Nat.two_pow_pos n)
      rw [← Bool.decide_and, ← Bool.decide_and, decide_eq_decide]
      constructor
      · rintro ⟨h3, h4⟩
        have : p / 2 ^ n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        exact ⟨by lia, by rw [this]⟩
      · rintro ⟨h3, h4⟩
        have h5 : p / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by omega)
        have h6 : p / 2 ^ n = 1 := by generalize p / 2 ^ n = q at *; lia
        rw [h6, mul_one] at h1
        lia
    · have ih := fun {p} => testBit_withDigit (n := n) (p := p) (by lia : s < n)
      rw [show n.beq s = false from Bool.eq_false_iff.2 fun h => hn (Nat.eq_of_beq_eq_true h),
        cond_false, Nat.testBit_xor, Nat.testBit_shiftLeft, ih, ih]
      by_cases h1 : 2 ^ n ≤ p
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [Nat.testBit_two_pow_add_gt (by lia), Nat.add_sub_cancel_left]
        simp [hp]
      · simp [h1, show p < 2 ^ n by omega, show p < 2 ^ (n + 1) by omega]

/-- The bits of `x`, where the digits `k` and `l` of their places below `2 ^ n` are exchanged. -/
def exchangeDigits (n k l x : ℕ) : ℕ :=
  let t := (x ^^^ x >>> (2 ^ l - 2 ^ k)) &&&
    (withDigit k n ^^^ withDigit k n &&& withDigit l n)
  x ^^^ t ^^^ t <<< (2 ^ l - 2 ^ k)

/-- The digit `k` is taken away from a number, and the digit `l` is added. -/
theorem testBit_add_sub (hkl : k < l) (hk : p.testBit k) (hl : p.testBit l = false) :
    (p + (2 ^ l - 2 ^ k)).testBit k = false ∧ (p + (2 ^ l - 2 ^ k)).testBit l := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.ge_two_pow_of_testBit hk)
  have h1 : 2 ^ k ≤ 2 ^ l := Nat.pow_le_pow_right two_pos hkl.le
  have h2 : r.testBit k = false := by
    rw [Nat.testBit_two_pow_add_eq] at hk
    simpa using hk
  have h3 : r.testBit l = false := by
    have h4 : r % 2 ^ (k + 1) < 2 ^ k := by
      have := Nat.mod_pow_succ (x := r) (b := 2) (k := k)
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h2
      rw [this, show r / 2 ^ k % 2 = 0 by lia, mul_zero, add_zero]
      exact Nat.mod_lt _ (Nat.two_pow_pos k)
    have h5 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    rw [← Nat.div_add_mod r (2 ^ (k + 1)), add_left_comm,
      Nat.testBit_two_pow_mul_add _ (by omega), if_neg (by lia)] at hl
    rw [← Nat.div_add_mod r (2 ^ (k + 1)), Nat.testBit_two_pow_mul_add _ (by omega),
      if_neg (by omega), hl]
  rw [show 2 ^ k + r + (2 ^ l - 2 ^ k) = 2 ^ l + r by omega, Nat.testBit_two_pow_add_gt hkl,
    Nat.testBit_two_pow_add_eq, h2, h3]
  exact ⟨rfl, rfl⟩

/-- These bits are right. -/
theorem testBit_exchangeDigits (hkl : k < l) (hl : l < n) (hp : p < 2 ^ n) :
    (p.testBit k = p.testBit l → (exchangeDigits n k l x).testBit p = x.testBit p) ∧
      (p.testBit k → p.testBit l = false →
        (exchangeDigits n k l x).testBit p = x.testBit (p + (2 ^ l - 2 ^ k)) ∧
          (exchangeDigits n k l x).testBit (p + (2 ^ l - 2 ^ k)) = x.testBit p) := by
  obtain ⟨m, hm⟩ : ∃ m, withDigit k n ^^^ withDigit k n &&& withDigit l n = m := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ l - 2 ^ k = d := ⟨_, rfl⟩
  have hbit : ∀ q, m.testBit q = (decide (q < 2 ^ n) && q.testBit k && !q.testBit l) := fun q => by
    rw [← hm, Nat.testBit_xor, Nat.testBit_and, testBit_withDigit (hkl.trans hl),
      testBit_withDigit hl]
    cases q.testBit k <;> cases q.testBit l <;> simp
  have key : ∀ q, (exchangeDigits n k l x).testBit q = (x.testBit q ^^
      ((x.testBit q ^^ x.testBit (q + d)) && m.testBit q) ^^
        (decide (d ≤ q) && ((x.testBit (q - d) ^^ x.testBit (q - d + d)) && m.testBit (q - d)))) :=
    fun q => by
      simp only [exchangeDigits, hm, hd, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, ge_iff_le, add_comm d]
  have hno : ∀ q, q.testBit k = q.testBit l ∨ q.testBit k = true → d ≤ q →
      m.testBit (q - d) = false := fun q hq hdq => by
    by_contra h
    simp only [hbit, Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true'] at h
    have := testBit_add_sub hkl h.1.2 h.2
    rw [hd, Nat.sub_add_cancel hdq] at this
    simp [this.1, this.2] at hq
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · have h3 : m.testBit p = false := by
      rw [hbit, h]
      cases p.testBit l <;> simp
    rw [key, h3]
    by_cases h1 : d ≤ p
    · simp [hno p (Or.inl h) h1]
    · simp [h1]
  · have h2 := testBit_add_sub hkl h h'
    rw [hd] at h2 ⊢
    have h3 : m.testBit p = true := by simp [hbit, hp, h, h']
    have h4 : m.testBit (p + d) = false := by simp [hbit, h2.1]
    constructor
    · rw [key, h3]
      by_cases h1 : d ≤ p
      · simp [hno p (Or.inr h) h1]
      · simp [h1]
    · rw [key, h4, Nat.add_sub_cancel, h3]
      cases x.testBit p <;> cases x.testBit (p + d) <;> simp

/-- The number `j` with the first `s` digits of `i`. -/
def mixed (s i j : ℕ) : ℕ := 2 ^ s * (j / 2 ^ s) + i % 2 ^ s

variable {i j m : ℕ}

/-- The digits of this number. -/
theorem testBit_mixed (t : ℕ) :
    (mixed s i j).testBit t = if t < s then i.testBit t else j.testBit t := by
  rw [mixed, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos s))]
  split_ifs with h
  · rw [Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]
  · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (not_lt.1 h)]

/-- This number is not longer. -/
theorem mixed_lt (hs : s ≤ m) (hj : j < 2 ^ m) : mixed s i j < 2 ^ m :=
  Nat.lt_pow_two_of_testBit _ fun t ht => by
    rw [testBit_mixed, if_neg (by lia)]
    exact Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right two_pos ht))

/-- One more digit is changed. -/
theorem mixed_succ : mixed (s + 1) i j + 2 ^ s * (j.testBit s).toNat =
    mixed s i j + 2 ^ s * (i.testBit s).toNat := by
  have h1 := Nat.mod_pow_succ (x := i) (b := 2) (k := s)
  have h2 := congrArg (2 ^ s * ·) (Nat.div_add_mod (j / 2 ^ s) 2)
  rw [Nat.div_div_eq_div_mul, ← pow_succ, mul_add, ← mul_assoc, ← pow_succ] at h2
  rw [mixed, mixed, h1, Nat.toNat_testBit, Nat.toNat_testBit]
  lia

/-- The first `2 ^ k` columns with `2 ^ m` bits in the number `x`, when the first `s` digits of the
numbers of a column and of a bit are exchanged. -/
def transposed (k m x s : ℕ) : ℕ := s.rec x fun s y => exchangeDigits (m + k) s (m + s) y

/-- The bits of these numbers. -/
theorem testBit_transposed (hk : k ≤ m) (hi : i < 2 ^ k) (hj : j < 2 ^ m) : ∀ {s}, s ≤ k →
    (transposed k m x s).testBit (2 ^ m * mixed s j i + mixed s i j) = x.testBit (2 ^ m * i + j)
  | 0, _ => by simp [transposed, mixed, Nat.mod_one]
  | s + 1, hs => by
    rw [← testBit_transposed hk hi hj (Nat.le_of_succ_le hs), transposed]
    dsimp only
    rw [← transposed]
    obtain ⟨x, hx⟩ : ∃ y, transposed k m x s = y := ⟨_, rfl⟩
    rw [hx]
    have hb : ∀ s' t, s' ≤ k → t < m → (2 ^ m * mixed s' j i + mixed s' i j).testBit t =
        (mixed s' i j).testBit t ∧ (2 ^ m * mixed s' j i + mixed s' i j).testBit (m + t) =
          (mixed s' j i).testBit t := fun s' t hs' ht => by
      have h := mixed_lt (i := i) (hs'.trans hk) hj
      rw [Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul_add _ h, if_pos ht,
        if_neg (by lia), Nat.add_sub_cancel_left]
      exact ⟨rfl, rfl⟩
    have hlt : ∀ s' ≤ k, 2 ^ m * mixed s' j i + mixed s' i j < 2 ^ (m + k) := fun s' hs' => by
      have h1 := mixed_lt (i := i) (hs'.trans hk) hj
      have h2 := Nat.mul_le_mul_left (2 ^ m) (Nat.succ_le_of_lt (mixed_lt (i := j) hs' hi))
      rw [Nat.mul_succ, ← pow_add] at h2
      omega
    obtain ⟨h1, h2⟩ := hb s s (Nat.le_of_succ_le hs) (by omega)
    obtain ⟨h3, h4⟩ := hb (s + 1) s hs (by omega)
    simp only [testBit_mixed, lt_irrefl, lt_add_one, if_true, if_false] at h1 h2 h3 h4
    have e1 := mixed_succ (s := s) (i := i) (j := j)
    have e2 := congrArg (2 ^ m * ·) (mixed_succ (s := s) (i := j) (j := i))
    simp only [mul_add, ← mul_assoc, ← pow_add] at e2
    have hd : 2 ^ s ≤ 2 ^ (m + s) := Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _)
    have h5 := testBit_exchangeDigits (x := x) (show s < m + s by lia)
      (show m + s < m + k by omega) (hlt s (Nat.le_of_succ_le hs))
    have h6 := testBit_exchangeDigits (x := x) (show s < m + s by omega)
      (show m + s < m + k by omega) (hlt (s + 1) hs)
    rw [h1, h2] at h5
    rw [h3, h4] at h6
    cases hi' : i.testBit s <;> cases hj' : j.testBit s <;> rw [hi', hj'] at e1 e2 h5 h6 <;>
      simp only [Bool.toNat_true, Bool.toNat_false, mul_zero, mul_one, add_zero] at e1 e2
    · rw [e1, e2]
      exact h5.1 rfl
    · rw [← (h5.2 rfl rfl).2]
      congr 1
      lia
    · rw [(h6.2 rfl rfl).1]
      congr 1
      omega
    · rw [Nat.add_right_cancel e1, Nat.add_right_cancel e2]
      exact h5.1 rfl

/-- The columns `c a`, `c (a + 1)`, … with `w` bits, one after the other, if there are `2 ^ k`. -/
def stacked (c : ℕ → ℕ) (w k : ℕ) : ℕ → ℕ :=
  k.rec (fun a => low w (c a)) fun k f a => f a ^^^ f (a + 2 ^ k) <<< (w * 2 ^ k)

/-- The bits of these columns. -/
theorem testBit_stacked {c : ℕ → ℕ} {w : ℕ} (hw : 0 < w) : ∀ {k a p : ℕ},
    (stacked c w k a).testBit p = (decide (p < w * 2 ^ k) && (c (a + p / w)).testBit (p % w))
  | 0, a, p => by
    change (low w (c a)).testBit p = _
    rw [testBit_low, pow_zero, mul_one]
    by_cases h : p < w
    · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · simp [h]
  | k + 1, a, p => by
    have ih := fun {a p} => testBit_stacked (c := c) hw (k := k) (a := a) (p := p)
    rw [stacked]
    dsimp only
    rw [← stacked, Nat.testBit_xor, Nat.testBit_shiftLeft, ih, ih, pow_succ, ← mul_assoc, mul_two]
    by_cases h : w * 2 ^ k ≤ p
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
      simp [Nat.mul_add_div hw, add_assoc]
    · simp [h, show p < w * 2 ^ k by lia, show p < w * 2 ^ k + w * 2 ^ k by omega]

/-- The rows of the digits of `2 ^ k` columns with `2 ^ m` bits, one after the other. -/
def rows (c : ℕ → ℕ) (k m : ℕ) : ℕ := transposed k m (stacked c (2 ^ m) k 0) k

/-- **The row of each bit of the columns.** -/
theorem testBit_rows {c : ℕ → ℕ} (hk : k ≤ m) (hj : j < 2 ^ m) (hi : i < 2 ^ k) :
    (rows c k m).testBit (2 ^ k * (2 ^ (m - k) * (j % 2 ^ k) + j / 2 ^ k) + i) =
      (c i).testBit j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h3 := testBit_transposed (x := stacked c (2 ^ (k + d)) k 0) hk hi hj le_rfl
  rw [testBit_stacked (Nat.two_pow_pos _), Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, mixed, mixed, Nat.div_eq_of_lt hi,
    Nat.mod_eq_of_lt hi] at h3
  have h4 : 2 ^ (k + d) * i + j < 2 ^ (k + d) * 2 ^ k := by
    have := Nat.mul_le_mul_left (2 ^ (k + d)) (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at this
    omega
  rw [decide_eq_true h4, Bool.true_and, mul_zero, zero_add, add_zero, zero_add] at h3
  rw [rows, ← h3, Nat.add_sub_cancel_left]
  congr 1
  ring

/-- Each bit of the columns has a row. -/
theorem exists_row {c : ℕ → ℕ} (hk : k ≤ m) (hj : j < 2 ^ m) :
    ∃ r < 2 ^ m, ∀ i < 2 ^ k, (rows c k m).testBit (2 ^ k * r + i) = (c i).testBit j := by
  refine ⟨2 ^ (m - k) * (j % 2 ^ k) + j / 2 ^ k, ?_, fun i hi => testBit_rows hk hj hi⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : j / 2 ^ k < 2 ^ d := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  have := Nat.mul_le_mul_left (2 ^ d) (Nat.succ_le_of_lt (Nat.mod_lt j (Nat.two_pow_pos k)))
  rw [Nat.mul_succ, ← pow_add, add_comm d] at this
  rw [Nat.add_sub_cancel_left]
  omega

end RefinedNotions.Lanes
