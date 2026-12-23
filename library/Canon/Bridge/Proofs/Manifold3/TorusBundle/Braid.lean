import Canon.Bridge.Proofs.Manifold3.TorusBundle.Blocks
import Canon.Bridge.Proofs.Manifold3.TorusBundle.Flat
import Canon.Bridge.Proofs.Manifold3.TorusBundle.Rows
import Canon.Bridge.Proofs.Manifold3.TorusBundle.WordLevels

/-!
# The necklace as a closed braid

A turn about the axis is divided into eight stages: the even loops change places with the odd
ones and back, the ring that travels goes round the circle to the other end of the row, the odd
loops change places with the even ones and back, and the ring comes home. In each stage the
strands have the levels of one word, so the necklace is the closure of the product of the words.

## Main results

* `Canon.TorusNecklace.exists_isClosureOn_necklacePiece`: the necklace is a closed necklace braid.
-/

noncomputable section

open Real Set Function

namespace Canon.TorusNecklace

variable {m : ℕ} {i j : Fin (2 * m + 1)} {d : ℤ} {x : ℝ}

/-! ### The row without travel -/

/-- The point at a place of the row, when the places after the circle are taken by the loops with
numbers from `d` on. -/
def slot (m : ℕ) (d : ℤ) (i : Fin (2 * m + 1)) (x : ℝ) : ℝ × ℝ :=
  if (i : ℕ) = 0 then (0, 0) else rowStrand m (((i : ℕ) : ℤ) - 1 + d) x

theorem slot_mem (hd : d = 0 ∨ d = 1) (hi : (i : ℕ) ≠ 0) :
    ((i : ℕ) : ℤ) - 1 + d ∈ Icc (0 : ℤ) (2 * m) := by
  have := i.isLt
  constructor <;> omega

theorem neighbourSine_slot (d : ℤ) (i : ℕ) (x : ℝ) :
    neighbourSine ((i : ℤ) - 1 + d) x =
      if Odd i then neighbourSine d x else -neighbourSine d x := by
  rcases Nat.even_or_odd i with h | h <;> rcases Int.even_or_odd d with h' | h' <;>
    simp [neighbourSine, h, h', Int.not_even_iff_odd.2, Nat.not_odd_iff_even.2, parity_simps]

theorem slot_fst_lt (hd : d = 0 ∨ d = 1) (hij : i < j) (hT : -(√2 / 2) ≤ neighbourSine d x)
    (h : Odd (i : ℕ) → (j : ℕ) = i + 1 → neighbourSine d x ≤ √2 / 2) :
    (slot m d i x).1 < (slot m d j x).1 := by
  have hij' : (i : ℕ) < j := hij
  simp only [slot, show (j : ℕ) ≠ 0 by omega, if_false]
  split_ifs with hi
  · exact rowStrand_fst_pos (slot_mem hd (by omega)) x
  refine rowStrand_fst_lt (slot_mem hd hi) (slot_mem hd (by omega)) ?_
  rcases eq_or_lt_of_le (show (i : ℕ) + 1 ≤ j by omega) with e | hlt
  · rw [← e]
    push_cast
    rw [show ((i : ℕ) : ℤ) + 1 - 1 + d = ((i : ℕ) : ℤ) - 1 + d + 1 by ring]
    refine (neighbour_apart ?_).1
    rw [neighbourSine_slot]
    split_ifs with ho
    · exact h ho e.symm
    · linarith
  · linarith [two_thirds_le_rowPosition_sub
      (show ((i : ℕ) : ℤ) - 1 + d + 2 ≤ ((j : ℕ) : ℤ) - 1 + d by omega) x]

theorem slot_fst_gt (hd : d = 0 ∨ d = 1) (hi : Odd (i : ℕ)) (hj : (j : ℕ) = i + 1)
    (hT : 923 / 1000 ≤ neighbourSine d x) (hc : cos (phase x) ≤ -(38 / 100)) :
    (slot m d j x).1 < (slot m d i x).1 := by
  have hi0 : (i : ℕ) ≠ 0 := by obtain ⟨k, hk⟩ := hi; omega
  simp only [slot, hi0, show (j : ℕ) ≠ 0 by omega, if_false]
  refine rowStrand_fst_lt (slot_mem hd (by omega)) (slot_mem hd hi0) ?_
  have := neighbour_swapped (a := ((i : ℕ) : ℤ) - 1 + d) (x := x)
    (by rw [neighbourSine_slot, if_pos hi]; exact hT) hc
  rw [show ((i : ℕ) : ℤ) - 1 + d + 1 = ((j : ℕ) : ℤ) - 1 + d by omega] at this
  linarith

/-- Only pairs beginning at an odd place meet, and these in the middle of an exchange. -/
theorem slot_meet (hd : d = 0 ∨ d = 1) (hij : i < j) (hT : -(√2 / 2) ≤ neighbourSine d x)
    (e : (slot m d i x).1 = (slot m d j x).1) :
    (i : ℕ) ≠ 0 ∧ Odd (i : ℕ) ∧ (j : ℕ) = i + 1 ∧ √2 / 2 < neighbourSine d x := by
  by_contra hn
  refine (slot_fst_lt hd hij hT fun h1 h2 => not_lt.1 fun h3 => hn ⟨?_, h1, h2, h3⟩).ne e
  obtain ⟨k, hk⟩ := h1
  omega

theorem slot_snd_early (hd : d = 0 ∨ d = 1) (hij : i < j) (hT : 0 ≤ neighbourSine d x)
    (hc : -(383 / 1000) ≤ cos (phase x)) (e : (slot m d i x).1 = (slot m d j x).1) :
    (slot m d j x).2 < (slot m d i x).2 ∧ Odd (i : ℕ) ∧ (j : ℕ) = i + 1 := by
  obtain ⟨hi, ho, hj, hT'⟩ := slot_meet hd hij (by linarith [sqrt_nonneg 2]) e
  refine ⟨?_, ho, hj⟩
  simp only [slot, hi, show (j : ℕ) ≠ 0 by omega, if_false] at e ⊢
  rw [show ((j : ℕ) : ℤ) - 1 + d = ((i : ℕ) : ℤ) - 1 + d + 1 by omega] at e ⊢
  obtain ⟨-, -, h⟩ := exists_eq_add_one_of_rowStrand_fst_eq (slot_mem hd hi)
    (by have := slot_mem (m := m) (i := j) hd (by omega); simp only [mem_Icc] at this ⊢; omega)
    (lt_add_one _) e
  exact rowStrand_snd_lt (by have := slot_mem (m := m) (i := j) hd (by omega)
                             simp only [mem_Icc] at this ⊢; omega) (slot_mem hd hi) e.symm
    (by linarith [neighbour_early (by rw [neighbourSine_slot, if_pos ho]; exact hT) hc h])

theorem slot_snd_late (hd : d = 0 ∨ d = 1) (hij : i < j) (hT : -(√2 / 2) ≤ neighbourSine d x)
    (hT' : neighbourSine d x ≤ 37 / 40) (e : (slot m d i x).1 = (slot m d j x).1) :
    (slot m d i x).2 < (slot m d j x).2 ∧ Odd (i : ℕ) ∧ (j : ℕ) = i + 1 := by
  obtain ⟨hi, ho, hj, -⟩ := slot_meet hd hij hT e
  refine ⟨?_, ho, hj⟩
  simp only [slot, hi, show (j : ℕ) ≠ 0 by omega, if_false] at e ⊢
  rw [show ((j : ℕ) : ℤ) - 1 + d = ((i : ℕ) : ℤ) - 1 + d + 1 by omega] at e ⊢
  have hlate := neighbour_late (a := ((i : ℕ) : ℤ) - 1 + d) (x := x)
    (by rw [neighbourSine_slot, if_pos ho]; exact hT')
  exact rowStrand_snd_lt (slot_mem hd hi)
    (by have := slot_mem (m := m) (i := j) hd (by omega); simp only [mem_Icc] at this ⊢; omega) e
    (by linarith)

variable [NeZero m]

theorem rowSystem_point_eq (p : Fin (2 * m + 1)) (x : ℝ) :
    (rowSystem m).point p x = if (p : ℕ) = 0 then (0, 0) else
      if (p : ℕ) = 1 then tripPoint m x else rowStrand m (((p : ℕ) : ℤ) - 1) x := by
  cases p using Fin.cases with
  | zero => simp [rowSystem, rowPoint]
  | succ k =>
    simp only [Fin.val_succ, Nat.succ_ne_zero, if_false]
    rcases eq_or_ne (k : ℕ) 0 with hk | hk
    · simp only [hk, zero_add, if_true]
      exact congrArg (fun q => rowPoint m q x) (congrArg Fin.succ (Fin.ext hk))
    · simp only [show (k : ℕ) + 1 ≠ 1 by omega, if_false]
      rw [show (((k : ℕ) + 1 : ℕ) : ℤ) - 1 = (k : ℕ) by omega]
      exact rowPoint_of_ne_zero k hk x

theorem rowSystem_point_of_share_zero (h : tripShare x = 0) (p : Fin (2 * m + 1)) :
    (rowSystem m).point p x = slot m 0 p x := by
  rw [rowSystem_point_eq, slot, add_zero]
  split_ifs with h0 h1
  · rfl
  · rw [tripPoint_of_share_zero h, h1]; simp
  · rfl

/-! ### The ring on its way -/

omit [NeZero m] in
theorem rowStrand_apart (hS : |sin (phase x)| ≤ √2 / 2) {a b : ℤ}
    (ha : a ∈ Icc (0 : ℤ) (2 * m)) (hb : b ∈ Icc (0 : ℤ) (2 * m)) (hab : a < b) :
    (rowStrand m a x).1 < (rowStrand m b x).1 := by
  refine rowStrand_fst_lt ha hb ?_
  rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with rfl | hlt
  · obtain ⟨h1, h2⟩ := abs_le.1 hS
    refine (neighbour_apart ?_).1
    unfold neighbourSine
    split_ifs <;> linarith
  · linarith [two_thirds_le_rowPosition_sub (show a + 2 ≤ b by omega) x]

/-- Of two strands at one distance while the ring is away one is the ring or the circle. -/
theorem away_meet (hS : |sin (phase x)| ≤ √2 / 2) (hij : i < j)
    (e : ((rowSystem m).point i x).1 = ((rowSystem m).point j x).1) :
    ((i : ℕ) = 0 ∧ (j : ℕ) = 1 ∧ (rowSystem m).point i x = (0, 0) ∧
        (rowSystem m).point j x = tripPoint m x ∧ (tripPoint m x).1 = 0) ∨
      ((i : ℕ) = 1 ∧ 2 ≤ (j : ℕ) ∧ (rowSystem m).point i x = tripPoint m x ∧
        (rowSystem m).point j x = rowStrand m (((j : ℕ) : ℤ) - 1) x ∧
        (tripPoint m x).1 = (rowStrand m (((j : ℕ) : ℤ) - 1) x).1) := by
  have hij' : (i : ℕ) < j := hij
  have := j.isLt
  simp only [rowSystem_point_eq, show (j : ℕ) ≠ 0 by omega, if_false] at e ⊢
  rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ 2 ≤ (i : ℕ) by omega) with hi | hi | hi
  · rw [if_pos hi] at e
    rcases eq_or_ne (j : ℕ) 1 with hj | hj
    · rw [if_pos hj] at e
      exact .inl ⟨hi, hj, by simp [hi], by simp [hj], e.symm⟩
    · rw [if_neg hj] at e
      exact absurd e (rowStrand_fst_pos (m := m) ⟨by omega, by omega⟩ x).ne
  · simp only [hi, one_ne_zero, if_false, if_true, show (j : ℕ) ≠ 1 by omega] at e ⊢
    exact .inr ⟨trivial, by omega, trivial, trivial, e⟩
  · simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, show (j : ℕ) ≠ 1 by omega,
      if_false] at e
    exact absurd e (rowStrand_apart hS (a := ((i : ℕ) : ℤ) - 1) (b := ((j : ℕ) : ℤ) - 1)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)).ne

/-! ### Signs and angles -/

/-- A sign for ordered pairs gives it for all pairs. -/
theorem forall_pair_pos {n : ℕ} {v : Fin n → ℝ × ℝ} {g : Fin n → ℝ}
    (h : ∀ p q, p < q → (v p).1 = (v q).1 →
      ((v q).2 < (v p).2 ∧ g p < g q) ∨ ((v p).2 < (v q).2 ∧ g q < g p))
    (p q : Fin n) (hpq : p ≠ q) (e : (v p).1 = (v q).1) :
    0 < ((v p).2 - (v q).2) * (g q - g p) := by
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · rcases h p q hlt e with ⟨a, b⟩ | ⟨a, b⟩
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · rcases h q p hlt e.symm with ⟨a, b⟩ | ⟨a, b⟩
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)

theorem pi_div_eight_bounds : (923 / 1000 ≤ cos (π / 8) ∧ cos (π / 8) ≤ 37 / 40) ∧
    38 / 100 ≤ sin (π / 8) ∧ sin (π / 8) ≤ 383 / 1000 := by
  obtain ⟨e1, -⟩ := sqrt_two_bounds
  have e2 : √2 < 141422 / 100000 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [cos_pi_div_eight, sin_pi_div_eight]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [(le_sqrt (x := 1846 / 1000) (by norm_num) (by linarith)).2
      (by linarith : (1846 / 1000 : ℝ) ^ 2 ≤ 2 + √2)]
  · linarith [(sqrt_le_left (y := 37 / 20) (by norm_num)).2
      (by linarith : 2 + √2 ≤ (37 / 20 : ℝ) ^ 2)]
  · linarith [(le_sqrt (x := 76 / 100) (by norm_num) (by linarith)).2
      (by linarith : (76 / 100 : ℝ) ^ 2 ≤ 2 - √2)]
  · linarith [(sqrt_le_left (y := 766 / 1000) (by norm_num)).2
      (by linarith : 2 - √2 ≤ (766 / 1000 : ℝ) ^ 2)]

theorem sqrt_two_div_two_le_sin {w : ℝ} (h1 : π / 4 ≤ w) (h2 : w ≤ 3 * π / 4) :
    √2 / 2 ≤ sin w := by
  rw [← cos_sub_pi_div_two, ← cos_abs (w - π / 2), ← cos_pi_div_four]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
    (abs_le.2 ⟨by linarith, by linarith⟩)

theorem sin_le_late {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) (h : π / 8 ≤ |w - π / 2|) :
    sin w ≤ 37 / 40 := by
  rw [← cos_sub_pi_div_two, ← cos_abs (w - π / 2)]
  exact (cos_le_cos_of_nonneg_of_le_pi (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)
    h).trans pi_div_eight_bounds.1.2

theorem le_cos_early {w : ℝ} (h : |w| ≤ 5 * π / 8) : -(383 / 1000) ≤ cos w := by
  rw [← cos_abs]
  refine le_trans ?_ (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h)
  rw [show 5 * π / 8 = π / 8 + π / 2 by ring, cos_add_pi_div_two]
  linarith [pi_div_eight_bounds.2.2]

theorem abs_sin_le_of_abs_le {w : ℝ} (h : |w| ≤ π / 4) : |sin w| ≤ √2 / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [← sin_pi_div_four, abs_le, ← sin_neg]
  constructor <;> apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [pi_pos]

theorem share_zero_of_le {y : ℝ} (h : √2 / 2 ≤ sin (phase y)) : tripShare y = 0 :=
  tripShare_eq_zero (by nlinarith [sqrt_two_bounds.1, mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])

theorem share_one_of_le {y : ℝ} (h : sin (phase y) ≤ -(√2 / 2)) : tripShare y = 1 :=
  tripShare_eq_one (by nlinarith [sqrt_two_bounds.1, mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])

theorem phase_add_half (t : ℝ) : phase (t + 1 / 2) = 2 * π * t + π / 4 := by
  simp only [phase]; ring

/-! ### The eight stages -/

/-- The times at the ends of the stages. -/
def stageTime : Fin 9 → ℝ := ![0, 3 / 16, 1 / 4, 3 / 8, 1 / 2, 9 / 16, 3 / 4, 7 / 8, 1]

theorem strictMono_stageTime : StrictMono stageTime :=
  Fin.strictMono_iff_lt_succ.2 fun k => by
    fin_cases k <;> simp [stageTime] <;> norm_num

theorem rowSystem_point_of_share_one (h : tripShare x = 1) (p : Fin (2 * m + 1)) :
    (rowSystem m).point p x = slot m 1 (cycleDown m p) x := by
  rw [rowSystem_point_eq, slot, cycleDown_val]
  rcases (show (p : ℕ) = 0 ∨ (p : ℕ) = 1 ∨ 2 ≤ (p : ℕ) by omega) with hp | hp | hp
  · simp [hp]
  · have := Nat.pos_of_ne_zero (NeZero.ne m)
    simp only [hp, one_ne_zero, if_false, if_true, show 2 * m ≠ 0 by omega]
    rw [tripPoint_of_share_one h]
    push_cast
    ring_nf
  · simp only [show (p : ℕ) ≠ 0 by omega, show (p : ℕ) ≠ 1 by omega,
      show (p : ℕ) - 1 ≠ 0 by omega, if_false]
    rw [show (((p : ℕ) - 1 : ℕ) : ℤ) - 1 + 1 = ((p : ℕ) : ℤ) - 1 by omega]

omit [NeZero m] in
theorem slot_order (hd : d = 0 ∨ d = 1) (hT : |neighbourSine d x| ≤ √2 / 2) (h : i < j) :
    (slot m d i x).1 < (slot m d j x).1 :=
  slot_fst_lt hd h (abs_le.1 hT).1 fun _ _ => (abs_le.1 hT).2

omit [NeZero m] in
theorem slot_order_swapped (hd : d = 0 ∨ d = 1) (hT : 923 / 1000 ≤ neighbourSine d x)
    (hc : cos (phase x) ≤ -(38 / 100)) (h : pairSwap m i < pairSwap m j) :
    (slot m d i x).1 < (slot m d j x).1 := by
  have hv : (pairSwap m i : ℕ) < pairSwap m j := h
  rw [pairSwap_val, pairSwap_val] at hv
  have hT0 : -(√2 / 2) ≤ neighbourSine d x := by linarith [sqrt_nonneg 2]
  rcases lt_trichotomy (i : ℕ) j with hlt | he | hlt
  · refine slot_fst_lt hd hlt hT0 fun ho hj => ?_
    rw [Nat.odd_iff] at ho
    split_ifs at hv <;> omega
  · rw [he] at hv
    omega
  · have : (i : ℕ) = j + 1 ∧ Odd (j : ℕ) := by
      rw [Nat.odd_iff]
      split_ifs at hv <;> omega
    exact slot_fst_gt hd this.2 this.1 hT hc

/-- The exchange of the places of the circle and the first ring. -/
abbrev firstSwap (m : ℕ) [NeZero m] : Equiv.Perm (Fin (2 * m + 1)) :=
  Equiv.swap ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ (Nat.mul_pos two_pos (NeZero.pos m))⟩

theorem swap_zero_one_val (a : Fin (2 * m + 1)) :
    (firstSwap m a : ℕ) = if (a : ℕ) = 0 then 1 else if (a : ℕ) = 1 then 0 else (a : ℕ) := by
  rw [firstSwap, Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

theorem order_half (h : tripShare x = 1 / 2) (hS : |sin (phase x)| ≤ √2 / 2)
    {p q : Fin (2 * m + 1)}
    (hpq : firstSwap m p < firstSwap m q) :
    ((rowSystem m).point p x).1 < ((rowSystem m).point q x).1 := by
  have hlt : (firstSwap m p : ℕ) < firstSwap m q :=
    hpq
  rw [swap_zero_one_val, swap_zero_one_val] at hlt
  have hneg := tripPoint_fst_neg (m := m) h
  have hp' := p.isLt
  have hq' := q.isLt
  simp only [rowSystem_point_eq]
  split_ifs at hlt ⊢
  any_goals omega
  all_goals first
    | exact hneg
    | exact rowStrand_fst_pos (m := m) ⟨by omega, by omega⟩ x
    | exact hneg.trans (rowStrand_fst_pos (m := m) ⟨by omega, by omega⟩ x)
    | exact rowStrand_apart hS ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)

theorem levels_out (hS : 0 ≤ sin (phase x)) (hS' : sin (phase x) ≤ √2 / 2)
    {g : Fin (2 * m + 1) → ℝ}
    (hg : ∀ p q : Fin (2 * m + 1), (p : ℕ) = 0 → (q : ℕ) = 1 → g p < g q)
    (p q : Fin (2 * m + 1)) (hpq : p ≠ q)
    (e : ((rowSystem m).point p x).1 = ((rowSystem m).point q x).1) :
    0 < (((rowSystem m).point p x).2 - ((rowSystem m).point q x).2) * (g q - g p) := by
  refine forall_pair_pos (v := fun p => (rowSystem m).point p x) (fun p q hlt e => ?_) p q hpq e
  rcases away_meet (abs_le.2 ⟨by linarith [sqrt_nonneg 2], hS'⟩) hlt e with
    ⟨hp, hq, ep, eq', he⟩ | ⟨hp, hq, ep, eq', he⟩
  · refine .inl ⟨?_, hg p q hp hq⟩
    rw [ep, eq']
    exact trip_snd_neg (tripShare_le_half hS) he
  · have := q.isLt
    exact absurd he (trip_fst_lt hS' hS (by omega) (by omega)).ne

theorem levels_home (hS : -(√2 / 2) ≤ sin (phase x)) (hS' : sin (phase x) ≤ 0)
    {g : Fin (2 * m + 1) → ℝ}
    (hg : ∀ p q : Fin (2 * m + 1), (p : ℕ) = 0 → (q : ℕ) = 1 → g q < g p)
    (hg' : ∀ p q : Fin (2 * m + 1), (p : ℕ) = 1 → 2 ≤ (q : ℕ) → g p < g q)
    (p q : Fin (2 * m + 1)) (hpq : p ≠ q)
    (e : ((rowSystem m).point p x).1 = ((rowSystem m).point q x).1) :
    0 < (((rowSystem m).point p x).2 - ((rowSystem m).point q x).2) * (g q - g p) := by
  refine forall_pair_pos (v := fun p => (rowSystem m).point p x) (fun p q hlt e => ?_) p q hpq e
  rcases away_meet (abs_le.2 ⟨hS, by linarith [sqrt_nonneg 2]⟩) hlt e with
    ⟨hp, hq, ep, eq', he⟩ | ⟨hp, hq, ep, eq', he⟩
  · refine .inr ⟨?_, hg p q hp hq⟩
    rw [ep, eq']
    exact trip_snd_pos (half_le_tripShare hS') he
  · refine .inl ⟨?_, hg' p q hp hq⟩
    rw [ep, eq']
    have := q.isLt
    exact trip_snd_lt hS hS' (by omega) (by omega) he.symm

theorem blockPerm_order (i : Fin 9) {p q : Fin (2 * m + 1)}
    (h : blockPerm m i p < blockPerm m i q) :
    ((rowSystem m).point p (stageTime i + 1 / 2)).1 <
      ((rowSystem m).point q (stageTime i + 1 / 2)).1 := by
  have h2 := sqrt_two_bounds.2
  have hs := phase_add_half (stageTime i)
  generalize stageTime i + 1 / 2 = y at hs ⊢
  have half : sin (phase y) = 0 →
      firstSwap m p < firstSwap m q →
      ((rowSystem m).point p y).1 < ((rowSystem m).point q y).1 := fun h0 h =>
    order_half (tripShare_of_sin_zero h0) (by rw [h0, abs_zero]; positivity) h
  have e0 : neighbourSine 0 y = sin (phase y) := by simp [neighbourSine]
  have e1 : neighbourSine 1 y = -sin (phase y) := by simp [neighbourSine]
  obtain ⟨⟨b1, -⟩, b2, -⟩ := pi_div_eight_bounds
  -- the two orders of the row when the loops are apart
  have apart₀ : sin (phase y) = √2 / 2 → p < q →
      ((rowSystem m).point p y).1 < ((rowSystem m).point q y).1 := fun e h => by
    simp only [rowSystem_point_of_share_zero (share_zero_of_le e.ge)]
    exact slot_order (.inl rfl) (by rw [e0, e, abs_of_pos]; positivity) h
  have apart₁ : sin (phase y) = -(√2 / 2) → cycleDown m p < cycleDown m q →
      ((rowSystem m).point p y).1 < ((rowSystem m).point q y).1 := fun e h => by
    simp only [rowSystem_point_of_share_one (share_one_of_le e.le)]
    exact slot_order (.inr rfl) (by rw [e1, e, neg_neg, abs_of_pos]; positivity) h
  fin_cases i <;> simp [blockPerm, stageTime] at h hs
  · exact apart₀ (by rw [hs, sin_pi_div_four]) h
  · replace hs : phase y = π / 8 + π / 2 := by rw [hs]; ring
    simp only [rowSystem_point_of_share_zero (share_zero_of_le (by rw [hs, sin_add_pi_div_two]; linarith))]
    exact slot_order_swapped (.inl rfl) (by rw [e0, hs, sin_add_pi_div_two]; linarith)
      (by rw [hs, cos_add_pi_div_two]; linarith) h
  · replace hs : phase y = π - π / 4 := by rw [hs]; ring
    exact apart₀ (by rw [hs, sin_pi_sub, sin_pi_div_four]) h
  · replace hs : phase y = π := by rw [hs]; ring
    exact half (by simp [hs]) h
  · replace hs : phase y = π / 4 + π := by rw [hs]; ring
    exact apart₁ (by rw [hs, sin_add_pi, sin_pi_div_four]) h
  · replace hs : phase y = π / 2 - π / 8 + π := by rw [hs]; ring
    simp only [rowSystem_point_of_share_one (share_one_of_le (by rw [hs, sin_add_pi, sin_pi_div_two_sub]; linarith))]
    exact slot_order_swapped (.inr rfl) (by rw [e1, hs, sin_add_pi, sin_pi_div_two_sub]; linarith)
      (by rw [hs, cos_add_pi, cos_pi_div_two_sub]; linarith) h
  · replace hs : phase y = -(π / 4) + 2 * π := by rw [hs]; ring
    exact apart₁ (by rw [hs, sin_add_two_pi, sin_neg, sin_pi_div_four]) h
  · replace hs : phase y = 2 * π := by rw [hs]; ring
    exact half (by simp [hs]) h
  · replace hs : phase y = π / 4 + 2 * π := by rw [hs]; ring
    exact apart₀ (by rw [hs, sin_add_two_pi, sin_pi_div_four]) h

omit [NeZero m] in
theorem pairSwap_val_of_odd {i j : Fin (2 * m + 1)} (hi : Odd (i : ℕ))
    (hj : (j : ℕ) = i + 1) :
    (pairSwap m i : ℕ) = i + 1 ∧ (pairSwap m j : ℕ) = i := by
  rw [Nat.odd_iff] at hi
  constructor <;> rw [pairSwap_val] <;> split_ifs <;> omega

theorem blockLevels (k : Fin 8) {t : ℝ} (ht : t ∈ Ioo (stageTime k.castSucc) (stageTime k.succ))
    (p q : Fin (2 * m + 1)) (hpq : p ≠ q)
    (e : ((rowSystem m).point p (t + 1 / 2)).1 = ((rowSystem m).point q (t + 1 / 2)).1) :
    0 < (((rowSystem m).point p (t + 1 / 2)).2 - ((rowSystem m).point q (t + 1 / 2)).2) *
      ((blockRank m k (blockPerm m k.castSucc q) : ℝ) -
        blockRank m k (blockPerm m k.castSucc p)) := by
  obtain ⟨ht1, ht2⟩ := ht
  have hπ := pi_pos
  have hs := phase_add_half t
  generalize t + 1 / 2 = y at hs e ⊢
  have e0 : neighbourSine 0 y = sin (phase y) := by simp [neighbourSine]
  have e1 : neighbourSine 1 y = -sin (phase y) := by simp [neighbourSine]
  -- the levels of pairs, with ranks as functions of the places
  have shared₀ : ∀ g : Fin (2 * m + 1) → ℝ, √2 / 2 ≤ sin (phase y) →
      (∀ i j, i < j → (slot m 0 i y).1 = (slot m 0 j y).1 →
        ((slot m 0 j y).2 < (slot m 0 i y).2 ∧ g i < g j) ∨
          ((slot m 0 i y).2 < (slot m 0 j y).2 ∧ g j < g i)) →
      0 < (((rowSystem m).point p y).2 - ((rowSystem m).point q y).2) * (g q - g p) :=
    fun g h0 hg => by
      simp only [rowSystem_point_of_share_zero (share_zero_of_le h0)] at e ⊢
      exact forall_pair_pos (v := fun i => slot m 0 i y) hg p q hpq e
  have shared₁ : ∀ g : Fin (2 * m + 1) → ℝ, sin (phase y) ≤ -(√2 / 2) →
      (∀ i j, i < j → (slot m 1 i y).1 = (slot m 1 j y).1 →
        ((slot m 1 j y).2 < (slot m 1 i y).2 ∧ g i < g j) ∨
          ((slot m 1 i y).2 < (slot m 1 j y).2 ∧ g j < g i)) →
      0 < (((rowSystem m).point p y).2 - ((rowSystem m).point q y).2) *
        (g (cycleDown m q) - g (cycleDown m p)) :=
    fun g h0 hg => by
      simp only [rowSystem_point_of_share_one (share_one_of_le h0)] at e ⊢
      exact forall_pair_pos (v := fun i => slot m 1 i y) hg _ _ ((cycleDown m).injective.ne hpq) e
  fin_cases k <;> simp [stageTime] at ht1 ht2 <;> simp [blockPerm, blockRank, -sub_neg_eq_add]
  · have hlo : √2 / 2 ≤ sin (phase y) :=
      sqrt_two_div_two_le_sin (by rw [hs]; nlinarith) (by rw [hs]; nlinarith)
    refine shared₀ (fun i => ((i : ℕ) : ℝ)) hlo fun i j hij e' => .inl ⟨?_, by exact_mod_cast hij⟩
    exact (slot_snd_early (.inl rfl) hij (by rw [e0]; linarith [sqrt_nonneg 2])
      (le_cos_early (abs_le.2 ⟨by rw [hs]; nlinarith, by rw [hs]; nlinarith⟩)) e').1
  · have hlo : √2 / 2 ≤ sin (phase y) :=
      sqrt_two_div_two_le_sin (by rw [hs]; nlinarith) (by rw [hs]; nlinarith)
    refine shared₀ (fun i => ((pairSwap m i : ℕ) : ℝ)) hlo fun i j hij e' => .inr ?_
    have hhi : sin (phase y) ≤ 37 / 40 := sin_le_late (by rw [hs]; nlinarith)
      (by rw [hs]; nlinarith) (le_trans (by rw [hs]; nlinarith) (le_abs_self _))
    obtain ⟨hz, ho, hj⟩ := slot_snd_late (.inl rfl) hij (by rw [e0]; linarith [sqrt_nonneg 2])
      (by rw [e0]; exact hhi) e'
    obtain ⟨s1, s2⟩ := pairSwap_val_of_odd ho hj
    exact ⟨hz, by rw [s1, s2]; push_cast; linarith⟩
  · refine levels_out (sin_nonneg_of_nonneg_of_le_pi (by rw [hs]; nlinarith) (by rw [hs]; nlinarith))
      ?_ (g := fun a => ((a : ℕ) : ℝ)) (fun a b ha hb => by simp [ha, hb]) p q hpq e
    rw [← sin_pi_sub]
    exact (le_abs_self _).trans (abs_sin_le_of_abs_le
      (abs_le.2 ⟨by rw [hs]; nlinarith, by rw [hs]; nlinarith⟩))
  · have hS : |sin (phase y - π)| ≤ √2 / 2 :=
      abs_sin_le_of_abs_le (abs_le.2 ⟨by rw [hs]; nlinarith, by rw [hs]; nlinarith⟩)
    have hS0 : 0 ≤ sin (phase y - π) :=
      sin_nonneg_of_nonneg_of_le_pi (by rw [hs]; nlinarith) (by rw [hs]; nlinarith)
    rw [sin_sub_pi] at hS hS0
    refine levels_home (by linarith [le_abs_self (-sin (phase y))]) (by linarith)
      (g := fun a => ((firstSwap m a : ℕ) : ℝ))
      (fun a b ha hb => by simp [swap_zero_one_val, ha, hb]) (fun a b ha hb => ?_) p q hpq e
    rw [swap_zero_one_val, swap_zero_one_val, if_neg (by omega), if_pos ha, if_neg (by omega),
      if_neg (by omega)]
    exact_mod_cast (show 0 < (b : ℕ) by omega)
  · have hlo : √2 / 2 ≤ sin (phase y - π) :=
      sqrt_two_div_two_le_sin (by rw [hs]; nlinarith) (by rw [hs]; nlinarith)
    have hhi : sin (phase y - π) ≤ 37 / 40 := sin_le_late (by rw [hs]; nlinarith)
      (by rw [hs]; nlinarith) (le_trans (by rw [hs]; nlinarith) (neg_le_abs _))
    rw [sin_sub_pi] at hlo hhi
    refine shared₁ (fun i => -((i : ℕ) : ℝ)) (by linarith) fun i j hij e' => .inr
      ⟨(slot_snd_late (.inr rfl) hij (by rw [e1]; linarith [sqrt_nonneg 2])
        (by rw [e1]; exact hhi) e').1, by simpa using hij⟩
  · have hlo : √2 / 2 ≤ sin (phase y - π) :=
      sqrt_two_div_two_le_sin (by rw [hs]; nlinarith) (by rw [hs]; nlinarith)
    have hc : -(383 / 1000) ≤ cos (phase y - 2 * π) :=
      le_cos_early (abs_le.2 ⟨by rw [hs]; nlinarith, by rw [hs]; nlinarith⟩)
    rw [sin_sub_pi] at hlo
    rw [cos_sub_two_pi] at hc
    refine shared₁ (fun i => -((pairSwap m i : ℕ) : ℝ)) (by linarith) fun i j hij e' => .inl ?_
    obtain ⟨hz, ho, hj⟩ := slot_snd_early (.inr rfl) hij (by rw [e1]; linarith [sqrt_nonneg 2])
      hc e'
    obtain ⟨s1, s2⟩ := pairSwap_val_of_odd ho hj
    exact ⟨hz, by rw [s1, s2]; push_cast; linarith⟩
  · have hS : |sin (phase y - 2 * π)| ≤ √2 / 2 :=
      abs_sin_le_of_abs_le (abs_le.2 ⟨by rw [hs]; nlinarith, by rw [hs]; nlinarith⟩)
    have hS0 : sin (phase y - 2 * π) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by rw [hs]; nlinarith) (by rw [hs]; nlinarith)
    rw [sin_sub_two_pi] at hS hS0
    refine levels_home (abs_le.1 hS).1 hS0 (g := fun a => -((cycleDown m a : ℕ) : ℝ))
      (fun a b ha hb => by simp [cycleDown_val, ha, hb]; omega) (fun a b ha hb => ?_) p q hpq e
    have := b.isLt
    rw [cycleDown_val, cycleDown_val, if_neg (by omega), if_pos ha, if_neg (by omega),
      if_neg (by omega)]
    exact neg_lt_neg (Nat.cast_lt.2 (by omega))
  · have hS : |sin (phase y - 2 * π)| ≤ √2 / 2 :=
      abs_sin_le_of_abs_le (abs_le.2 ⟨by rw [hs]; nlinarith, by rw [hs]; nlinarith⟩)
    have hS0 : 0 ≤ sin (phase y - 2 * π) :=
      sin_nonneg_of_nonneg_of_le_pi (by rw [hs]; nlinarith) (by rw [hs]; nlinarith)
    rw [sin_sub_two_pi] at hS hS0
    exact levels_out hS0 (abs_le.1 hS).2
      (g := fun a => -((firstSwap m a : ℕ) : ℝ))
      (fun a b ha hb => by simp [swap_zero_one_val, ha, hb]) p q hpq e

/-- The round circle and the rings of the row are a closed necklace braid. -/
theorem isClosureOn_row : (BraidGroup.necklaceBraid m (-1) (-1)).IsClosureOn
    (Fin.cons (α := fun _ => Set (EuclideanSpace ℝ (Fin 3))) (range roundCircle)
      fun k => range (chartCurve (ringCurve (rowAngle m) (rowDepth m) k))) := by
  have hQperm : ((rowSystem m).shift (1 / 2)).perm = 1 := rfl
  have h := StrandSystem.isClosureOn_of_words _ hQperm strictMono_stageTime rfl rfl (blocks m)
    (blocks_ne_nil m) (blockRank m) (injective_blockRank m) (frontOrdered_blocks m) (blockPerm m)
    (blockPerm_zero m) (blockPerm_succ m) (fun i p q h => blockPerm_order i h)
    fun k t ht p q hpq e => blockLevels k ht p q hpq e
  rw [ofWord_blocks] at h
  obtain ⟨e, ψ, c, hc, he⟩ := (rowSystem m).isIsotopicMatching_shift (1 / 2)
  refine (h.map ψ.symm).congr fun p => ?_
  rw [← range_sweep_rowSystem, ← StrandSystem.range_curve_componentOf (rowSystem m) rfl p,
    ← StrandSystem.range_curve_componentOf _ hQperm p, show ((rowSystem m).shift (1 / 2)).componentOf p =
      e ((rowSystem m).componentOf p) from (he p).symm, ← range_comp]
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨(c ((rowSystem m).componentOf p)).symm.toFun
      s, ?_⟩) (range_subset_iff.2 fun s => ⟨(c ((rowSystem m).componentOf p)).toFun s, ?_⟩)
  · have := hc ((rowSystem m).componentOf p) ((c ((rowSystem m).componentOf p)).symm.toFun s)
    rw [show (c ((rowSystem m).componentOf p)).toFun ((c ((rowSystem m).componentOf p)).symm.toFun s) =
      s from (c ((rowSystem m).componentOf p)).toFun_symm s] at this
    show _ = ψ.symm.toFun 1 _
    rw [← this]
    exact (ψ.left_inv 1 _).symm
  · show ψ.symm.toFun 1 (((rowSystem m).shift (1 / 2)).toLink.curve
      (e ((rowSystem m).componentOf p)) _) = _
    erw [← hc ((rowSystem m).componentOf p) s]
    exact ψ.left_inv 1 _

variable (m)

/-- The first coordinate circle and the rings of the necklace are a closed necklace braid. -/
theorem exists_isClosureOn_necklacePiece : ∃ ε δ : ℤ, ε * ε = 1 ∧ δ * δ = 1 ∧
    (BraidGroup.necklaceBraid m ε δ).IsClosureOn fun p =>
      necklacePiece m (finSuccEquiv (2 * m) p) := by
  obtain ⟨ψ, hO, hψ⟩ := chartIsotopic_row m
  obtain ⟨φ, hO', hφ⟩ := exists_isotopy_necklacePiece m
  have back : ∀ {A B : Set (EuclideanSpace ℝ (Fin 3))}, ψ.toFun 1 '' A = B →
      ψ.symm.toFun 1 '' B = A := fun {A B} h => by
    rw [← h, ← image_comp]
    exact (image_congr fun a _ => ψ.left_inv 1 a).trans (image_id A)
  refine ⟨-1, -1, rfl, rfl, ((isClosureOn_row.map ψ.symm).map φ).congr fun p => ?_⟩
  cases p using Fin.cases with
  | zero => simpa [back hO] using hO'
  | succ k => simpa [back (hψ k)] using hφ k

end Canon.TorusNecklace

end
