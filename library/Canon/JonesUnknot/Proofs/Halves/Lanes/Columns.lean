/-
Rows and columns of binary digits.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Basic

/-!
# Columns

The binary digits of many numbers, the rows, are gathered in columns: the column `i` is a long
number that tells for each row whether it has the digit `i`.  First the rows are written one after
the other in one number.

* `RefinedNotions.Lanes.joinRows`: the rows of a list, one after the other.
* `RefinedNotions.Lanes.column`: the columns of these rows.
* `RefinedNotions.Lanes.exists_lane`: each row has a lane.
-/

namespace RefinedNotions.Lanes

/-- The value of `f` at the first `2 ^ n` numbers of a list, with `w` digits each, one after the
other, and at the rest of the list. -/
def joinRows (w n : ℕ) : List ℕ → (ℕ → List ℕ → ℕ) → ℕ :=
  n.rec (fun l f => l.rec (f 0 []) fun a l _ => f a l) fun n g l f =>
    g l fun a l => g l fun b l => f (a ^^^ b <<< (w <<< n)) l

/-- The digits of the rows. -/
theorem exists_joinRows {w : ℕ} : ∀ {n : ℕ} {l : List ℕ}, (∀ a ∈ l, a < 2 ^ w) →
    ∃ v < 2 ^ (w <<< n), (∀ r < 2 ^ n, ∀ i < w,
      v.testBit (w * r + i) = (l.getD r 0).testBit i) ∧ ∀ f, joinRows w n l f = f v (l.drop (2 ^ n))
  | 0, [], _ => ⟨0, by simp, by simp, fun _ => rfl⟩
  | 0, a :: l, h => ⟨a, by simpa using h a (by simp), by simp, fun _ => rfl⟩
  | n + 1, l, h => by
    obtain ⟨a, ha, ha', h1⟩ := exists_joinRows (n := n) h
    obtain ⟨b, hb, hb', h2⟩ := exists_joinRows (n := n) (l := l.drop (2 ^ n)) fun a ha =>
      h a (List.mem_of_mem_drop ha)
    have hs : w <<< (n + 1) = w <<< n + w <<< n := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      ring
    have hlt : b <<< (w <<< n) < 2 ^ (w <<< (n + 1)) := by
      rw [Nat.shiftLeft_eq, hs, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
    have hle : 2 ^ (w <<< n) ≤ 2 ^ (w <<< (n + 1)) :=
      Nat.pow_le_pow_right two_pos (hs ▸ Nat.le_add_right _ _)
    refine ⟨a ^^^ b <<< (w <<< n), Nat.xor_lt_two_pow (ha.trans_le hle) hlt, fun r hr i hi => ?_,
      fun f => ?_⟩
    · rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
      by_cases h3 : r < 2 ^ n
      · have h4 := Nat.mul_le_mul_left w h3
        rw [Nat.mul_succ, ← Nat.shiftLeft_eq] at h4
        rw [ha' r h3 i hi, decide_eq_false (by omega), Bool.false_and, Bool.xor_false]
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h3)
        have h4 : w * (2 ^ n + d) + i = w <<< n + (w * d + i) := by
          rw [Nat.shiftLeft_eq]
          ring
        rw [h4, Nat.add_sub_cancel_left, hb' d (by rw [pow_succ] at hr; lia) i hi,
          Nat.testBit_lt_two_pow
            (ha.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))),
          decide_eq_true (Nat.le_add_right _ _)]
        simp [List.getD_eq_getElem?_getD]
    · refine (h1 _).trans ((h2 _).trans ?_)
      rw [List.drop_drop, pow_succ, mul_two]

/-- The bits whose places are multiples of `w` below `w * 2 ^ k`. -/
def comb (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => comb w k ^^^ comb w k <<< (w * 2 ^ k)

/-- These are the right bits. -/
theorem testBit_comb {w i : ℕ} (hi : i < w) : ∀ {k t : ℕ},
    (comb w k).testBit (w * t + i) = (decide (t < 2 ^ k) && decide (i = 0))
  | 0, t => by
    rw [comb, ← Bool.decide_and, Bool.eq_iff_iff, Nat.testBit_one_eq_true_iff_self_eq_zero,
      decide_eq_true_iff]
    refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by
      simp [Nat.lt_one_iff.1 (h.trans_eq (pow_zero 2)), h']⟩
    have h1 : w * t = 0 := by lia
    exact ⟨by simp [(Nat.mul_eq_zero.1 h1).resolve_left (by lia)], by lia⟩
  | k + 1, t => by
    rw [comb, Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_comb hi]
    by_cases h : t < 2 ^ k
    · have h1 : w * t + i < w * 2 ^ k := by
        have := Nat.mul_le_mul_left w (show t + 1 ≤ 2 ^ k from h)
        rw [mul_add, mul_one] at this
        omega
      simp [h, h1.not_ge, h.trans (Nat.pow_lt_pow_succ one_lt_two)]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [mul_add, add_assoc, Nat.add_sub_cancel_left, testBit_comb hi]
      simp [pow_succ, mul_two]

/-- The digits `i` of the rows with `w` digits in the numbers `ps`, with `2 ^ k` rows in each. -/
def column (k w : ℕ) (ps : List ℕ) (i : ℕ) : ℕ :=
  ps.foldr (fun p y => (p >>> i &&& comb w k) ^^^ y <<< 1) 0

/-- These digits are right. -/
theorem testBit_column {k w i : ℕ} : ∀ {ps : List ℕ} {t g : ℕ}, t < 2 ^ k → ps.length ≤ w →
    g < w → (column k w ps i).testBit (w * t + g) = (ps.getD g 0).testBit (w * t + i)
  | [], t, g, _, _, _ => by simp [column]
  | p :: ps, t, g, ht, h, hg => by
    have ih := fun {t g} (ht : t < 2 ^ k) => testBit_column (i := i) (ps := ps) (g := g) ht
      ((Nat.le_succ _).trans h)
    rw [column, List.foldr_cons, ← column, Nat.testBit_xor, Nat.testBit_and, testBit_comb hg,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft, decide_eq_true ht]
    cases g with
    | zero =>
      cases t with
      | zero => simp
      | succ t =>
        have h1 : w * (t + 1) - 1 = w * t + (w - 1) := by
          rw [mul_add, mul_one]
          lia
        rw [add_zero, h1, ih (by omega) (by omega),
          List.getD_eq_default _ _ (Nat.le_sub_one_of_lt h)]
        simp [add_comm]
    | succ g => simp [← add_assoc, ih ht (show g < w by omega)]

/-- The number `a` in `n` parts with `s` digits. -/
def parts (s a n : ℕ) : List ℕ := (List.range n).map fun g => low s (a >>> (s * g))

/-- **Each row has a lane.** -/
theorem exists_lane {l : List ℕ} {k m n w : ℕ} (hl : ∀ a ∈ l, a < 2 ^ w) (hm : l.length ≤ 2 ^ m)
    (hk : l.length ≤ n * 2 ^ k) (hn : n ≤ w) {a : ℕ} (ha : a ∈ l) : ∃ j < w * 2 ^ k, ∀ i < w,
      (column k w (parts (w * 2 ^ k) (joinRows w m l fun v _ => v) n) i).testBit j =
        a.testBit i := by
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨v, -, hv, hf⟩ := exists_joinRows (n := m) hl
  have h2 : r % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hg : r / 2 ^ k < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  have hle := Nat.mul_le_mul_left w h2
  rw [Nat.mul_succ] at hle
  refine ⟨w * (r % 2 ^ k) + r / 2 ^ k, by omega, fun i hi => ?_⟩
  rw [hf, testBit_column h2 (by simpa [parts] using hn) (by lia), parts,
    List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map, List.getElem_range, testBit_low,
    decide_eq_true (by omega), Bool.true_and, Nat.testBit_shiftRight, ← add_assoc, mul_assoc,
    ← mul_add, Nat.div_add_mod, hv r (by omega) i hi, List.getD_eq_getElem _ _ hr]

end RefinedNotions.Lanes
