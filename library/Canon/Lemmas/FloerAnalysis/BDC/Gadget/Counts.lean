/-
The counts of domains at a strip on the two arcs of its circle.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Profile
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Strip
import Mathlib.Data.Set.Card

/-!
# The counts of domains at a strip

The junction of a strip, between the rungs `0` and `1`, cuts the circle in two arcs: the crossings
`1, …, k` and the others.  Domains of index one between generators with their points at the
crossings of the strip correspond when both points are moved across the strip, and no other
domain leaves the first arc.

## Main results

* `FloerAnalysis.Gadget.IsStrip.ncard_fst_right`, `FloerAnalysis.Gadget.IsStrip.ncard_fst_left`:
  the domains that leave the first arc are domains that enter it.
* `FloerAnalysis.Gadget.IsStrip.ncard_strand`, `FloerAnalysis.Gadget.IsStrip.ncard_fixed`: the
  domains within the arcs at the crossings of the strip correspond.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap cornerSum)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {x y : Finset (Fin m)} {D : Fin m × ZMod 4 → ℤ} {a b : ℕ}

/-- All domains of index one between two generators take the values zero and one only. -/
def IsBinary (hc : IsDartCode edge circ) (P : Finset (Fin m × ZMod 4)) : Prop :=
  ∀ x y, IsGenerator circ x → IsGenerator circ y → ∀ D ∈ indexOne hc P x y, ∀ d, D d ≤ 1

/-- In a nice code in which jumps along one family force a domain to vanish, the domains of index
one are polygons, so take the values zero and one only. -/
theorem isBinary_of_nice (hnice : HasBigonSquareFaces edge P)
    (hjump : ∀ (e : Bool) (f : Fin m × ZMod 4 → ℤ), (∀ d, f (faceNext edge d) = f d) →
      (∀ d ∈ P, f d = 0) → (∀ d, CodeDarts.endColour d = e → f (edge d) = f d) → f = 0) :
    IsBinary hc P := by
  intro x y hx hy D hD d
  obtain ⟨S, rfl, -⟩ := CodeDarts.exists_polygon hc hnice hx hy hjump hD.1 hD.2.1 hD.2.2
  unfold CodeDarts.ind
  split_ifs <;> omega

/-- A domain of index one along the strip. -/
theorem IsStrip.isProfile (h : IsStrip hc o P L k N) (hB : IsBinary hc P)
    (hx : IsGenerator circ x) (hy : IsGenerator circ y) (hD : D ∈ indexOne hc P x y)
    (ha : IsAt hc o L x a) (hb : IsAt hc o L y b) :
    IsProfile L k N a b (jump hc o D) (squareVal hc o D) := by
  have hf := hD.1.1
  have hle := hB x y hx hy D hD
  refine ⟨h.one_le, h.lt_left, h.lt_right, ha.1, hb.1, fun i => h.jump_eq hf hD.1 ha hb,
    h.jump_period, ?_, fun i _ => ?_, fun i hi => ?_, fun i _ => ⟨hD.2.1 _, hle _⟩,
    h.squareVal_zero hD.1.2.1, h.squareVal_last hf hD.1.2.1⟩
  · rw [h.jump_sub_jump hf hD.1 0]
    simp only [ha.2 0 h.pos_pos, hb.2 0 h.pos_pos, eq_comm (a := (0 : ℕ))]
  · rw [jump_right]
    constructor <;> linarith [hD.2.1 (corner hc o i 1), hle (corner hc o i 1)]
  · rw [h.jump_left hf hi]
    constructor <;> linarith [hD.2.1 (corner hc o (k + i) 2), hle (corner hc o (k + i) 2)]

theorem IsStrip.cornerSum_left_eq (h : IsStrip hc o P L k N)
    (hf : ∀ d, D (faceNext edge d) = D d) {i : ℕ} (hi : i ≤ N) :
    cornerSum D (pt hc o (k + i)) = leftSum (jump hc o D) (squareVal hc o D) k i :=
  h.cornerSum_left hf hi

theorem cornerSum_right_eq (hf : ∀ d, D (faceNext edge d) = D d) (i : ℕ) :
    cornerSum D (pt hc o i) = rightSum (jump hc o D) (squareVal hc o D) i :=
  cornerSum_pt hf i

/-- The sums at the crossings of the strip of an interval of squares that starts or ends there. -/
theorem endsSum_right {lo hi i : ℕ} (hi' : hi < k) (h : i = lo ∨ i = hi) (hle : lo ≤ hi) :
    endsSum k lo hi i = if lo < hi then 1 else 0 := by
  simp only [endsSum, between]
  split_ifs <;> omega

/-- The sums at the crossings of the left strand. -/
theorem endsSum_left {lo hi i : ℕ} (hi' : hi < k) (h : i = lo ∨ i = hi) (hle : lo ≤ hi) :
    endsSum k lo hi (k + i) = if lo < hi then 1 else 0 := by
  simp only [endsSum, between]
  split_ifs <;> omega

/-- The translation by a fixed function is a bijection of two sets of domains. -/
theorem ncard_eq_of_translate {S T : Set (Fin m × ZMod 4 → ℤ)} (c : Fin m × ZMod 4 → ℤ)
    (h₁ : ∀ D ∈ S, D + c ∈ T) (h₂ : ∀ D ∈ T, D - c ∈ S) : S.ncard = T.ncard := by
  have : T = (fun D => D + c) '' S := by
    ext D
    refine ⟨fun hD => ⟨D - c, h₂ D hD, sub_add_cancel D c⟩, ?_⟩
    rintro ⟨E, hE, rfl⟩
    exact h₁ E hE
  rw [this, Set.ncard_image_of_injective _ fun _ _ => add_right_cancel]

/-- A generator moved across a rung is a generator. -/
theorem IsStrip.isGenerator_move (h : IsStrip hc o P L k N) (hx : IsGenerator circ x)
    (ha : IsAt hc o L x a) {a' : ℕ} (ha' : a' < L)
    (hu : circ (pt hc o a', true) = circ (pt hc o a, true)) :
    IsGenerator circ (move hc o x a a') := by
  have hxa : pt hc o a ∈ x := (ha.2 a ha.1).2 rfl
  have hnot : pt hc o a' ∉ x.erase (pt hc o a) := fun hm => by
    obtain rfl := (ha.2 a' ha').1 (mem_of_mem_erase hm)
    exact notMem_erase _ _ hm
  intro s i
  have hs : circ (pt hc o a', s) = circ (pt hc o a, s) := by
    cases s
    · rw [h.circ_pt, h.circ_pt]
    · exact hu
  rw [move, filter_insert, hs, filter_erase]
  by_cases hi : circ (pt hc o a, s) = i
  · rw [if_pos hi, card_insert_of_notMem (fun hm => hnot ?_),
      card_erase_of_mem (mem_filter.2 ⟨hxa, hi⟩), hx s i]
    rw [mem_erase, mem_filter] at hm
    exact mem_erase.2 ⟨hm.1, hm.2.1⟩
  · rw [if_neg hi, erase_eq_of_notMem, hx s i]
    exact fun hm => hi (mem_filter.1 hm).2

/-- The moved generator across the rung `i`. -/
theorem IsStrip.isGenerator_rung (h : IsStrip hc o P L k N) (hx : IsGenerator circ x) {i : ℕ}
    (hi : i ≤ N) :
    (IsAt hc o L x i → IsGenerator circ (move hc o x i (k + i))) ∧
      (IsAt hc o L x (k + i) → IsGenerator circ (move hc o x (k + i) i)) := by
  have := h.lt_left
  have := h.lt_right
  exact ⟨fun ha => h.isGenerator_move hx ha (by omega) (h.circ_rung hi),
    fun ha => h.isGenerator_move hx ha (by omega) (h.circ_rung hi).symm⟩

variable (h : IsStrip hc o P L k N) (hB : IsBinary hc P) (hx : IsGenerator circ x)
  (hy : IsGenerator circ y)

include h hB hx hy

/-- From the crossing `n` to the start the domain gives one without the squares below `n`. -/
theorem IsStrip.sub_fst_right {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (ha : IsAt hc o L x n)
    (hb : IsAt hc o L y 0) (hD : D ∈ indexOne hc P x y) :
    D + (-1 : ℤ) • interval hc o k 0 n ∈
      indexOne hc P (move hc o x n (k + n)) (move hc o y 0 k) := by
  have := h.lt_left
  have := h.lt_right
  obtain ⟨hval, hsum⟩ := (h.isProfile hB hx hy hD ha hb).fst_right ⟨hn, hnN⟩ rfl
  refine h.add_interval_mem hD.1.1 hD ha hb (by omega) (by omega) (Nat.zero_le n) hnN
    (fun i h1 h2 => by rw [hval i h1 h2]; norm_num) (fun i _ => ?_) ?_
  · simp only [unit, endsDefect]
    split_ifs <;> omega
  · have e0 := h.cornerSum_left_eq hD.1.1 (Nat.zero_le N)
    have en := h.cornerSum_left_eq hD.1.1 hnN
    have s0 := endsSum_left (k := k) (lo := 0) (hi := n) (i := 0) (by omega) (Or.inl rfl)
      (Nat.zero_le n)
    have sn := endsSum_left (k := k) (lo := 0) (hi := n) (i := n) (by omega) (Or.inr rfl)
      (Nat.zero_le n)
    rw [if_pos (by omega)] at s0 sn
    rw [Nat.add_zero] at e0 s0
    rw [e0, en, cornerSum_right_eq hD.1.1, cornerSum_right_eq hD.1.1, s0, sn]
    linarith

/-- From the end of the first arc into the left strand. -/
theorem IsStrip.sub_fst_left {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (ha : IsAt hc o L x k)
    (hb : IsAt hc o L y (k + n)) (hD : D ∈ indexOne hc P x y) :
    D + (-1 : ℤ) • interval hc o k 0 n ∈
      indexOne hc P (move hc o x k 0) (move hc o y (k + n) n) := by
  have := h.lt_left
  have := h.lt_right
  obtain ⟨hval, hsum⟩ := (h.isProfile hB hx hy hD ha hb).fst_left rfl ⟨hn, hnN⟩ rfl
  refine h.add_interval_mem hD.1.1 hD ha hb (by omega) (by omega) (Nat.zero_le n) hnN
    (fun i h1 h2 => by rw [hval i h1 h2]; norm_num) (fun i _ => ?_) ?_
  · simp only [unit, endsDefect]
    split_ifs <;> omega
  · have e0 := h.cornerSum_left_eq hD.1.1 (Nat.zero_le N)
    have en := h.cornerSum_left_eq hD.1.1 hnN
    have s0 := endsSum_right (k := k) (lo := 0) (hi := n) (i := 0) (by omega) (Or.inl rfl)
      (Nat.zero_le n)
    have sn := endsSum_right (k := k) (lo := 0) (hi := n) (i := n) (by omega) (Or.inr rfl)
      (Nat.zero_le n)
    rw [if_pos (by omega)] at s0 sn
    rw [Nat.add_zero] at e0
    rw [cornerSum_right_eq hD.1.1 0, cornerSum_right_eq hD.1.1 n, e0, en, s0, sn]
    linarith

/-- Across the junction on the right. -/
theorem IsStrip.add_cross_right {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (ha : IsAt hc o L x 0)
    (hb : IsAt hc o L y n) (hD : D ∈ indexOne hc P x y) :
    D + (1 : ℤ) • interval hc o k 0 n ∈
      indexOne hc P (move hc o x 0 k) (move hc o y n (k + n)) := by
  have := h.lt_left
  have := h.lt_right
  obtain ⟨hval, hsum⟩ := (h.isProfile hB hx hy hD ha hb).cross_right rfl ⟨hn, hnN⟩ rfl
  refine h.add_interval_mem hD.1.1 hD ha hb (by omega) (by omega) (Nat.zero_le n) hnN
    (fun i h1 h2 => by rw [hval i h1 h2]; norm_num) (fun i _ => ?_) ?_
  · simp only [unit, endsDefect]
    split_ifs <;> omega
  · have e0 := h.cornerSum_left_eq hD.1.1 (Nat.zero_le N)
    have en := h.cornerSum_left_eq hD.1.1 hnN
    have s0 := endsSum_left (k := k) (lo := 0) (hi := n) (i := 0) (by omega) (Or.inl rfl)
      (Nat.zero_le n)
    have sn := endsSum_left (k := k) (lo := 0) (hi := n) (i := n) (by omega) (Or.inr rfl)
      (Nat.zero_le n)
    rw [if_pos (by omega)] at s0 sn
    rw [Nat.add_zero] at e0 s0
    rw [e0, en, cornerSum_right_eq hD.1.1, cornerSum_right_eq hD.1.1, s0, sn]
    linarith

/-- Across the junction on the left. -/
theorem IsStrip.add_cross_left {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (ha : IsAt hc o L x (k + n))
    (hb : IsAt hc o L y k) (hD : D ∈ indexOne hc P x y) :
    D + (1 : ℤ) • interval hc o k 0 n ∈
      indexOne hc P (move hc o x (k + n) n) (move hc o y k 0) := by
  have := h.lt_left
  have := h.lt_right
  obtain ⟨hval, hsum⟩ := (h.isProfile hB hx hy hD ha hb).cross_left rfl ⟨hn, hnN⟩ rfl
  refine h.add_interval_mem hD.1.1 hD ha hb (by omega) (by omega) (Nat.zero_le n) hnN
    (fun i h1 h2 => by rw [hval i h1 h2]; norm_num) (fun i _ => ?_) ?_
  · simp only [unit, endsDefect]
    split_ifs <;> omega
  · have e0 := h.cornerSum_left_eq hD.1.1 (Nat.zero_le N)
    have en := h.cornerSum_left_eq hD.1.1 hnN
    have s0 := endsSum_right (k := k) (lo := 0) (hi := n) (i := 0) (by omega) (Or.inl rfl)
      (Nat.zero_le n)
    have sn := endsSum_right (k := k) (lo := 0) (hi := n) (i := n) (by omega) (Or.inr rfl)
      (Nat.zero_le n)
    rw [if_pos (by omega)] at s0 sn
    rw [Nat.add_zero] at e0
    rw [cornerSum_right_eq hD.1.1 n, cornerSum_right_eq hD.1.1 0, e0, en, s0, sn]
    linarith

/-- The change of a domain when both points go from the left strand to the right one. -/
noncomputable def strandShift (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (k i j : ℕ) :
    Fin m × ZMod 4 → ℤ :=
  (if i ≤ j then (-1 : ℤ) else 1) • interval hc o k (min i j) (max i j)

/-- Along the left strand to the right one. -/
theorem IsStrip.add_outer {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ N) (hj : 1 ≤ j ∧ j ≤ N)
    (ha : IsAt hc o L x (k + i)) (hb : IsAt hc o L y (k + j)) (hD : D ∈ indexOne hc P x y) :
    D + strandShift hc o k i j ∈
      indexOne hc P (move hc o x (k + i) i) (move hc o y (k + j) j) := by
  have := h.lt_left
  have := h.lt_right
  obtain ⟨hup, hdown, hsum⟩ := (h.isProfile hB hx hy hD ha hb).outer rfl hi hj rfl
  refine h.add_interval_mem hD.1.1 hD ha hb (by omega) (by omega) (by omega) (by omega)
    (fun l h1 h2 => ?_) (fun l _ => ?_) ?_
  · split_ifs with hij
    · rw [hup hij l (by omega) (by omega)]
      norm_num
    · rw [hdown (by omega) l (by omega) (by omega)]
      norm_num
  · simp only [unit, endsDefect]
    split_ifs <;> omega
  · rw [endsSum_right (by omega) (by omega) (by omega), endsSum_right (by omega) (by omega)
      (by omega), cornerSum_right_eq hD.1.1, cornerSum_right_eq hD.1.1,
      h.cornerSum_left_eq hD.1.1 hi.2, h.cornerSum_left_eq hD.1.1 hj.2, hsum]
    split_ifs <;> omega

/-- Along the right strand to the left one. -/
theorem IsStrip.sub_inner {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ N) (hj : 1 ≤ j ∧ j ≤ N)
    (ha : IsAt hc o L x i) (hb : IsAt hc o L y j) (hD : D ∈ indexOne hc P x y) :
    D - strandShift hc o k i j ∈
      indexOne hc P (move hc o x i (k + i)) (move hc o y j (k + j)) := by
  have := h.lt_left
  have := h.lt_right
  obtain ⟨hup, hdown, hsum⟩ := (h.isProfile hB hx hy hD ha hb).inner hi hj
  rw [strandShift, sub_eq_add_neg, ← neg_smul]
  refine h.add_interval_mem hD.1.1 hD ha hb (by omega) (by omega) (by omega) (by omega)
    (fun l h1 h2 => ?_) (fun l _ => ?_) ?_
  · split_ifs with hij
    · rw [hup hij l (by omega) (by omega)]
      norm_num
    · rw [hdown (by omega) l (by omega) (by omega)]
      norm_num
  · simp only [unit, endsDefect]
    split_ifs <;> omega
  · rw [endsSum_left (by omega) (by omega) (by omega), endsSum_left (by omega) (by omega)
      (by omega), h.cornerSum_left_eq hD.1.1 hi.2, h.cornerSum_left_eq hD.1.1 hj.2,
      cornerSum_right_eq hD.1.1, cornerSum_right_eq hD.1.1, hsum]
    split_ifs <;> omega

/-- Between the crossings that start the two strands. -/
theorem IsStrip.mem_fixed {a a' : ℕ} (he : a = 0 ∧ a' = k ∨ a = k ∧ a' = 0)
    (ha : IsAt hc o L x a) (hb : IsAt hc o L y a) (hD : D ∈ indexOne hc P x y) :
    D ∈ indexOne hc P (move hc o x a a') (move hc o y a a') := by
  have := h.lt_left
  have := h.lt_right
  have hsum := (h.isProfile hB hx hy hD ha hb).fixed rfl
  have e0 := h.cornerSum_left_eq hD.1.1 (Nat.zero_le N)
  rw [Nat.add_zero, hsum, ← cornerSum_right_eq hD.1.1] at e0
  have key := h.add_interval_mem hD.1.1 hD ha hb (a' := a') (b' := a') (lo := 0) (hi := 0)
    (s := 0) (by omega) (by omega) le_rfl (Nat.zero_le N) (fun l h1 h2 => absurd h1 (by omega))
    (fun l _ => by simp only [unit]; omega) ?_
  · simpa using key
  · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [zero_mul, add_zero, e0]

/-- **The domains from the first arc to the start.** -/
theorem IsStrip.ncard_fst_right {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (ha : IsAt hc o L x n)
    (hb : IsAt hc o L y 0) :
    (indexOne hc P x y).ncard =
      (indexOne hc P (move hc o x n (k + n)) (move hc o y 0 k)).ncard := by
  have := h.lt_left
  have := h.lt_right
  have hy' : IsGenerator circ (move hc o y 0 k) := by
    have := (h.isGenerator_rung hy (Nat.zero_le N)).1 hb
    rwa [Nat.add_zero] at this
  refine ncard_eq_of_translate ((-1 : ℤ) • interval hc o k 0 n)
    (fun D hD => h.sub_fst_right hB hx hy hn hnN ha hb hD) fun D hD => ?_
  have key := h.add_cross_left hB ((h.isGenerator_rung hx hnN).1 ha) hy' hn hnN
    (h.isAt_move ha (by omega)) (h.isAt_move hb (by omega)) hD
  rw [move_move ha (by omega), move_move hb (by omega)] at key
  simpa [sub_eq_add_neg] using key

/-- **The domains from the end of the first arc into the left strand.** -/
theorem IsStrip.ncard_fst_left {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (ha : IsAt hc o L x k)
    (hb : IsAt hc o L y (k + n)) :
    (indexOne hc P x y).ncard =
      (indexOne hc P (move hc o x k 0) (move hc o y (k + n) n)).ncard := by
  have := h.lt_left
  have := h.lt_right
  have hx' : IsGenerator circ (move hc o x k 0) := by
    have := (h.isGenerator_rung hx (Nat.zero_le N)).2
    rw [Nat.add_zero] at this
    exact this ha
  refine ncard_eq_of_translate ((-1 : ℤ) • interval hc o k 0 n)
    (fun D hD => h.sub_fst_left hB hx hy hn hnN ha hb hD) fun D hD => ?_
  have key := h.add_cross_right hB hx' ((h.isGenerator_rung hy hnN).2 hb) hn hnN
    (h.isAt_move ha (by omega)) (h.isAt_move hb (by omega)) hD
  rw [move_move ha (by omega), move_move hb (by omega)] at key
  simpa [sub_eq_add_neg] using key

/-- **The domains along the two strands.** -/
theorem IsStrip.ncard_strand {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ N) (hj : 1 ≤ j ∧ j ≤ N)
    (ha : IsAt hc o L x (k + i)) (hb : IsAt hc o L y (k + j)) :
    (indexOne hc P x y).ncard =
      (indexOne hc P (move hc o x (k + i) i) (move hc o y (k + j) j)).ncard := by
  have := h.lt_left
  have := h.lt_right
  refine ncard_eq_of_translate (strandShift hc o k i j)
    (fun D hD => h.add_outer hB hx hy hi hj ha hb hD) fun D hD => ?_
  have key := h.sub_inner hB ((h.isGenerator_rung hx hi.2).2 ha)
    ((h.isGenerator_rung hy hj.2).2 hb) hi hj
    (h.isAt_move ha (by omega)) (h.isAt_move hb (by omega)) hD
  rwa [move_move ha (by omega), move_move hb (by omega)] at key

/-- **The domains that stay at the starts of the strands.** -/
theorem IsStrip.ncard_fixed (ha : IsAt hc o L x 0) (hb : IsAt hc o L y 0) :
    (indexOne hc P x y).ncard = (indexOne hc P (move hc o x 0 k) (move hc o y 0 k)).ncard := by
  have := h.lt_left
  have := h.lt_right
  have h1 := fun {z : Finset (Fin m)} (hz : IsGenerator circ z) =>
    (h.isGenerator_rung hz (Nat.zero_le N)).1
  simp only [Nat.add_zero] at h1
  refine ncard_eq_of_translate 0
    (fun D hD => by
      simpa using h.mem_fixed hB hx hy (Or.inl ⟨rfl, rfl⟩) ha hb hD) fun D hD => ?_
  have key := h.mem_fixed hB (h1 hx ha) (h1 hy hb) (a := k) (a' := 0) (Or.inr ⟨rfl, rfl⟩)
    (h.isAt_move ha (by omega)) (h.isAt_move hb (by omega)) hD
  rw [move_move ha (by omega), move_move hb (by omega)] at key
  simpa using key

end FloerAnalysis.Gadget
