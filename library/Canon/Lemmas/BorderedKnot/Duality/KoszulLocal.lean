/-
The Koszul complex at one point of a slice.
-/
import Canon.Lemmas.BorderedKnot.Duality.SliceFlip
import Mathlib.Algebra.Field.ZMod
import Mathlib.Logic.Function.Basic

/-!
# The Koszul complex at one point of a slice

A pair of weights over complementary middle states has a slot at a point: the two weights there,
if some middle state with the given counts elsewhere carries them.  The slots of one total weight
at the point form a ladder, and a cycle on a ladder has a primitive, whichever way the arrows
run.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.Frame.isLadder_slot`: the slots of one total weight form a ladder.
* `BorderedKnot.Duality.IsLadder.exists_primitive`,
  `BorderedKnot.Duality.IsLadder.exists_primitive'`: primitives on a ladder.
-/

namespace BorderedKnot.Duality

open SliceState

/-- The data around a point `i`: middle states have the counts of `w₀` away from `i`, the two
ends are complementary in number. -/
structure Frame (m i : ℕ) (w₀ y x : Finset ℕ) : Prop where
  one_le : 1 ≤ i
  le : i ≤ m
  base_le : ∀ a ∈ w₀, a ≤ m
  right_le : ∀ a ∈ y, a ≤ m
  left_le : ∀ a ∈ x, a ≤ m
  card_eq : w₀.card = y.card
  card_compl : w₀.card + x.card = m + 1

/-- The weights `β` and `γ` at `i` are carried by a middle state: one to `y`, the other to `x` at
the complementary state. -/
def Slot (m i : ℕ) (w₀ y x : Finset ℕ) (U V : ℕ → ℕ) (β γ : ℕ) : Prop :=
  ∃ w : Finset ℕ, (∀ a ∈ w, a ≤ m) ∧ (∀ t, t ≠ i → countFrom w t = countFrom w₀ t) ∧
    Admits m w y (Function.update U i β) ∧
    Admits m (Finset.range (m + 1) \ w) x (Function.update V i γ)

variable {m i : ℕ} {w₀ y x : Finset ℕ} {U V : ℕ → ℕ} {β γ β' γ' : ℕ}

/-- The complement is bounded. -/
theorem sdiff_le {w : Finset ℕ} : ∀ a ∈ Finset.range (m + 1) \ w, a ≤ m := fun a ha => by
  have := Finset.mem_range.1 (Finset.mem_sdiff.1 ha).1
  omega

/-- The complements agree away from `i` when the states do. -/
theorem countFrom_sdiff_congr {w w' : Finset ℕ} (hw : ∀ a ∈ w, a ≤ m) (hw' : ∀ a ∈ w', a ≤ m)
    {t : ℕ} (h : countFrom w t = countFrom w' t) :
    countFrom (Finset.range (m + 1) \ w) t = countFrom (Finset.range (m + 1) \ w') t := by
  rcases le_or_gt t (m + 1) with ht | ht
  · have := countFrom_sdiff hw ht
    have := countFrom_sdiff hw' ht
    omega
  · rw [countFrom_of_bound sdiff_le (by omega), countFrom_of_bound sdiff_le (by omega)]

/-- The complementary data. -/
theorem Frame.swap (F : Frame m i w₀ y x) : Frame m i (Finset.range (m + 1) \ w₀) x y := by
  have h : w₀ ⊆ Finset.range (m + 1) := fun a ha => Finset.mem_range.2 (by
    have := F.base_le a ha; omega)
  have hc : (Finset.range (m + 1) \ w₀).card = m + 1 - w₀.card := by
    rw [Finset.card_sdiff_of_subset h, Finset.card_range]
  have := F.card_compl
  have := F.card_eq
  exact ⟨F.one_le, F.le, sdiff_le, F.left_le, F.right_le, by omega, by omega⟩

/-- A slot read from the other side. -/
theorem Slot.swap (F : Frame m i w₀ y x) (h : Slot m i w₀ y x U V β γ) :
    Slot m i (Finset.range (m + 1) \ w₀) x y V U γ β := by
  obtain ⟨w, hw, hag, h1, h2⟩ := h
  refine ⟨_, sdiff_le, fun t ht => countFrom_sdiff_congr hw F.base_le (hag t ht), h2, ?_⟩
  have hss : w ⊆ Finset.range (m + 1) := fun a ha => Finset.mem_range.2 (by
    have := hw a ha; omega)
  rwa [sdiff_sdiff_right_self, Finset.inf_eq_inter, Finset.inter_eq_right.2 hss]

/-- The two directions of reading a slot. -/
theorem Frame.slot_swap_iff (F : Frame m i w₀ y x) :
    Slot m i (Finset.range (m + 1) \ w₀) x y V U γ β ↔ Slot m i w₀ y x U V β γ := by
  refine ⟨fun h => ?_, Slot.swap F⟩
  have hss : w₀ ⊆ Finset.range (m + 1) := fun a ha => Finset.mem_range.2 (by
    have := F.base_le a ha; omega)
  have := h.swap F.swap
  rwa [sdiff_sdiff_right_self, Finset.inf_eq_inter, Finset.inter_eq_right.2 hss] at this

/-- Middle states of slots whose weights have the same parity are equal. -/
theorem Frame.slot_state_unique (F : Frame m i w₀ y x) {w w' : Finset ℕ} {W W' : ℕ → ℕ}
    (hag : ∀ t, t ≠ i → countFrom w t = countFrom w₀ t)
    (hag' : ∀ t, t ≠ i → countFrom w' t = countFrom w₀ t) (h : Admits m w y W)
    (h' : Admits m w' y W') (he : Even (W i + W' i)) : w = w' := by
  refine eq_of_countFrom_eq fun t => ?_
  rcases eq_or_ne t i with rfl | ht
  · have h1 := countFrom_eq_succ_add_ind w t
    have h1' := countFrom_eq_succ_add_ind w' t
    have := ind_le_one w t
    have := ind_le_one w' t
    have := hag (t + 1) (by omega)
    have := hag' (t + 1) (by omega)
    have p := h.parity t
    have p' := h'.parity t
    rw [Int.even_iff] at p p'
    rw [Nat.even_iff] at he
    omega
  · rw [hag t ht, hag' t ht]

/-- Two slots with weights of the same parity to `y` may exchange their other weights. -/
theorem Slot.combine (F : Frame m i w₀ y x) (h : Slot m i w₀ y x U V β γ)
    (h' : Slot m i w₀ y x U V β' γ') (he : Even (β + β')) : Slot m i w₀ y x U V β γ' := by
  obtain ⟨w, hw, hag, h1, -⟩ := h
  obtain ⟨w', -, hag', h1', h2'⟩ := h'
  obtain rfl := F.slot_state_unique hag hag' h1 h1' (by simpa using he)
  exact ⟨w, hw, hag, h1, h2'⟩

/-- Two units less on one side. -/
theorem Slot.lower (h : Slot m i w₀ y x U V β γ) (hβ : 2 ≤ β) :
    Slot m i w₀ y x U V (β - 2) γ := by
  obtain ⟨w, hw, hag, h1, h2⟩ := h
  refine ⟨w, hw, hag, h1.change (i := i) (fun t ht => by simp [ht]) ?_ ?_ (Or.inr ?_), h2⟩
  · have hp := h1.parity i
    have hg := h1.close.abs_gap_le i
    simp only [Function.update_self, Int.even_iff] at hp ⊢
    rw [abs_le] at hg ⊢
    omega
  · have hp := h1.parity i
    simp only [Function.update_self, Int.even_iff] at hp ⊢
    omega
  · simp only [Function.update_self]
    omega

/-- Two units more on one side that is not empty. -/
theorem Slot.raise (h : Slot m i w₀ y x U V β γ) (hβ : 1 ≤ β) :
    Slot m i w₀ y x U V (β + 2) γ := by
  obtain ⟨w, hw, hag, h1, h2⟩ := h
  refine ⟨w, hw, hag, h1.change (i := i) (fun t ht => by simp [ht]) ?_ ?_ ?_, h2⟩
  · have hg := h1.close.abs_gap_le i
    simp only [Function.update_self]
    rw [abs_le] at hg ⊢
    omega
  · have hp := h1.parity i
    simp only [Function.update_self, Int.even_iff] at hp ⊢
    omega
  · have hp := h1.parity i
    simp only [Function.update_self, Int.even_iff] at hp ⊢
    omega

/-- When both weights are positive the middle state moves: one side is lowered and the other
either lowered or raised. -/
theorem Slot.flip (F : Frame m i w₀ y x) (h : Slot m i w₀ y x U V β γ) (hβ : 1 ≤ β)
    (hγ : 1 ≤ γ) :
    Slot m i w₀ y x U V (β - 1) (γ - 1) ∧ Slot m i w₀ y x U V (β - 1) (γ + 1) := by
  obtain ⟨w, hw, hag, h1, h2⟩ := h
  set w' := Finset.range (m + 1) \ w with hw'
  have hi := F.one_le
  have him := F.le
  have hsd := countFrom_sdiff hw (t := i) (by omega)
  have hi1 := ind_sdiff (m := m) (u := w) him
  have hi2 := ind_sdiff (m := m) (u := w) (a := i - 1) (by omega)
  have b1 := ind_le_one w i
  have b2 := ind_le_one w (i - 1)
  have p1 := h1.parity i
  have p2 := h2.parity i
  have g1 := h1.close.abs_gap_le i
  have g2 := h2.close.abs_gap_le i
  simp only [Function.update_self, Int.even_iff] at p1 p2
  rw [abs_le] at g1 g2
  have hsum : ind w (i - 1) + ind w i = 1 := by
    have hA : ¬ (ind w i = 0 ∧ ind w (i - 1) = 0) := fun hh => by
      have := h1.lt_two_of_free hi him hh.1 hh.2
      have := h1.close.gap_eq_zero_of_free hi hh.1 hh.2
      simp only [Function.update_self] at *
      omega
    have hB : ¬ (ind w i = 1 ∧ ind w (i - 1) = 1) := fun hh => by
      have := h2.lt_two_of_free hi him (by rw [hw'] at *; omega) (by rw [hw'] at *; omega)
      have := h2.close.gap_eq_zero_of_free hi (by rw [hw'] at *; omega) (by rw [hw'] at *; omega)
      simp only [Function.update_self] at *
      omega
    omega
  obtain ⟨v, hv, hcard, hoff, hon⟩ := exists_moved hi him hw hsum
  have hsv := countFrom_sdiff hv (t := i) (by omega)
  have hag' : ∀ t, t ≠ i → countFrom v t = countFrom w₀ t := fun t ht =>
    (hoff t ht).trans (hag t ht)
  have hcw : w.card = w₀.card := by
    have := hag 0 (by omega)
    rw [countFrom_zero, countFrom_zero] at this
    omega
  have hd1 : Admits m v y (Function.update U i (β - 1)) := by
    refine h1.down (i := i) hoff hv F.right_le (by rw [hcard, hcw, F.card_eq])
      (fun t ht => by simp [ht]) (by simp; omega) ?_ ?_
    · simp only [Function.update_self, abs_le]
      have e1 := fun h => (h1.close.ind_of_gap_eq_one hi h).1
      have e2 := fun h => (h1.close.symm.ind_of_gap_eq_one hi h).2
      omega
    · simp only [Function.update_self, Int.even_iff]
      omega
  have hoffV : ∀ t, t ≠ i →
      countFrom (Finset.range (m + 1) \ v) t = countFrom w' t := fun t ht =>
    countFrom_sdiff_congr hv hw (hoff t ht)
  have hd2 : Admits m (Finset.range (m + 1) \ v) x (Function.update V i (γ - 1)) := by
    refine h2.down (i := i) hoffV sdiff_le F.left_le ?_ (fun t ht => by simp [ht])
      (by simp; omega) ?_ ?_
    · have hss : v ⊆ Finset.range (m + 1) := fun a ha => Finset.mem_range.2 (by
        have := hv a ha; omega)
      rw [Finset.card_sdiff_of_subset hss, Finset.card_range, hcard, hcw]
      have := F.card_compl
      omega
    · simp only [Function.update_self, abs_le]
      have e1 := fun h => (h2.close.ind_of_gap_eq_one hi h).1
      have e2 := fun h => (h2.close.symm.ind_of_gap_eq_one hi h).2
      rw [hw'] at *
      omega
    · simp only [Function.update_self, Int.even_iff]
      rw [hw'] at *
      omega
  refine ⟨⟨v, hv, hag', hd1, hd2⟩, v, hv, hag', hd1, ?_⟩
  rcases Nat.lt_or_ge γ 2 with hγ' | hγ'
  · refine h2.up (i := i) hi hoffV ?_ ?_ (fun t ht => by simp [ht]) (by simp; omega)
    · have e1 := fun h => (h2.close.ind_of_gap_eq_one hi h).1
      have e2 := fun h => (h2.close.symm.ind_of_gap_eq_one hi h).2
      rw [hw'] at *
      omega
    · omega
  · refine hd2.change (i := i) (fun t ht => by simp [ht]) ?_ ?_ ?_
    · have := hd2.close.abs_gap_le i
      simp only [Function.update_self]
      rw [abs_le] at this ⊢
      omega
    · have hp := hd2.parity i
      simp only [Function.update_self, Int.even_iff] at hp ⊢
      omega
    · have hp := hd2.parity i
      simp only [Function.update_self, Int.even_iff] at hp ⊢
      omega

/-- The excess of the two ends over a full row at `t`. -/
def excess (m : ℕ) (x y : Finset ℕ) (t : ℕ) : ℤ :=
  countFrom x t + countFrom y t - ((m + 1 - t : ℕ) : ℤ)

/-- The excess does not depend on the order of the ends. -/
theorem excess_comm (m : ℕ) (x y : Finset ℕ) (t : ℕ) : excess m x y t = excess m y x t := by
  unfold excess
  ring

/-- The conditions that make the ladder at `i` work. -/
def IsGood (m i : ℕ) (y x : Finset ℕ) (U V : ℕ → ℕ) (Z : ℕ) : Prop :=
  3 ≤ Z ∨
  (Z = 2 ∧ (i - 1 = 0 ∨ (U (i - 1) = 0 ∧ V (i - 1) = 0) ∨
    (U (i - 1) + V (i - 1) = 1 ∧ excess m x y (i - 1) = 1))) ∨
  (Z = 1 ∧ excess m x y i = 1 ∧ (i = m ∨ (U (i + 1) = 0 ∧ V (i + 1) = 0))) ∨
  (Z = 1 ∧ excess m x y i = -1 ∧ (i - 1 = 0 ∨ (U (i - 1) = 0 ∧ V (i - 1) = 0)))

/-- The conditions are the same from the other side. -/
theorem IsGood.swap {Z : ℕ} (h : IsGood m i y x U V Z) : IsGood m i x y V U Z := by
  simp only [IsGood, excess_comm m x y, add_comm (U _) (V _), and_comm (a := U _ = 0)] at h
  exact h

/-- The weight one at `i` goes to the other side where the excess at `i` allows it. -/
theorem Slot.across (F : Frame m i w₀ y x) (h : Slot m i w₀ y x U V 0 1)
    (hg : IsGood m i y x U V 1) : Slot m i w₀ y x U V 1 0 := by
  obtain ⟨w, hw, hag, h1, h2⟩ := h
  have hi := F.one_le
  have him := F.le
  have hsd := countFrom_sdiff hw (t := i) (by omega)
  have g1 := h1.min_le i
  simp only [Function.update_self, Nat.cast_zero, abs_nonpos_iff] at g1
  have hcw : w.card = w₀.card := by
    have := hag 0 (by omega)
    rw [countFrom_zero, countFrom_zero] at this
    omega
  have hss : w ⊆ Finset.range (m + 1) := fun a ha => Finset.mem_range.2 (by
    have := hw a ha; omega)
  have hcx : (Finset.range (m + 1) \ w).card = x.card := by
    rw [Finset.card_sdiff_of_subset hss, Finset.card_range]
    have := F.card_compl
    omega
  -- the gaps at a neighbour without weight vanish
  have hzero : ∀ t, t = 0 ∨ m < t ∨ (t ≠ i ∧ U t = 0 ∧ V t = 0) →
      countFrom w t = countFrom y t ∧
        countFrom (Finset.range (m + 1) \ w) t = countFrom x t := by
    rintro t (rfl | ht | ⟨ht, hU, hV⟩)
    · rw [countFrom_zero, countFrom_zero, countFrom_zero, countFrom_zero, hcw, F.card_eq, hcx]
      exact ⟨rfl, rfl⟩
    · rw [countFrom_of_bound hw ht, countFrom_of_bound F.right_le ht,
        countFrom_of_bound sdiff_le ht, countFrom_of_bound F.left_le ht]
      exact ⟨rfl, rfl⟩
    · have a1 := h1.min_le t
      have a2 := h2.min_le t
      simp [ht, hU, hV, sub_eq_zero] at a1 a2
      exact ⟨a1, a2⟩
  set w' := Finset.range (m + 1) \ w with hw'
  have i1 := ind_sdiff (m := m) (u := w) him
  have i2 := ind_sdiff (m := m) (u := w) (a := i - 1) (by omega)
  rw [← hw'] at i1 i2
  have bb := fun a => ind_le_one w a
  have b1 := bb i
  have b2 := bb (i - 1)
  have by1 := ind_le_one y i
  have by2 := ind_le_one y (i - 1)
  have cy := countFrom_eq_succ_add_ind y i
  have cy' := countFrom_pred y hi
  have cw := countFrom_eq_succ_add_ind w i
  have cw' := countFrom_pred w hi
  have cv := countFrom_eq_succ_add_ind w' i
  have cv' := countFrom_pred w' hi
  have cx := countFrom_eq_succ_add_ind x i
  have cx' := countFrom_pred x hi
  have bx1 := ind_le_one x i
  have bx2 := ind_le_one x (i - 1)
  obtain ⟨hsum, hdir, hl, hr⟩ : ind w (i - 1) + ind w i = 1 ∧
      ((ind w i = 1 ∧ countFrom w (i + 1) = countFrom y (i + 1)) ∨
        (ind w i = 0 ∧ countFrom w (i - 1) = countFrom y (i - 1))) ∧
      (i - 1 = 0 ∨ U (i - 1) = 0 ∨ ind w (i - 1) = 0) ∧
      (m ≤ i ∨ U (i + 1) = 0 ∨ ind w i = 0) := by
    rcases hg with hg | hg | ⟨-, he, hz⟩ | ⟨-, he, hz⟩
    · omega
    · exact absurd hg.1 (by omega)
    · unfold excess at he
      obtain ⟨z1, z2⟩ := hzero (i + 1) (by
        rcases hz with hz | hz
        exacts [Or.inr (Or.inl (by omega)), Or.inr (Or.inr ⟨by omega, hz⟩)])
      have := h2.close.symm.ind_of_gap_eq_one hi (by omega)
      refine ⟨by omega, Or.inl ⟨by omega, z1⟩, Or.inr (Or.inr (by omega)), ?_⟩
      rcases hz with hz | hz
      exacts [Or.inl (by omega), Or.inr (Or.inl hz.1)]
    · unfold excess at he
      obtain ⟨z1, z2⟩ := hzero (i - 1) (by
        rcases hz with hz | hz
        exacts [Or.inl hz, Or.inr (Or.inr ⟨by omega, hz⟩)])
      have := h2.close.ind_of_gap_eq_one hi (by omega)
      refine ⟨by omega, Or.inr ⟨by omega, z1⟩, ?_, Or.inr (Or.inr (by omega))⟩
      rcases hz with hz | hz
      exacts [Or.inl hz, Or.inr (Or.inl hz.1)]
  obtain ⟨v, hv, hcard, hoff, hon⟩ := exists_moved hi him hw hsum
  have hsv := countFrom_sdiff hv (t := i) (by omega)
  refine ⟨v, hv, fun t ht => (hoff t ht).trans (hag t ht), ?_, ?_⟩
  · have hc : Close v y := by
      intro a
      have := h1.close a
      rcases eq_or_ne a i with rfl | ha
      · have := hoff (a + 1) (by omega)
        omega
      rcases eq_or_ne (a + 1) i with rfl | ha'
      · simp only [Nat.add_sub_cancel] at *
        have := hoff a ha
        omega
      · rw [hoff a ha, hoff (a + 1) ha']
        exact this
    refine h1.move (i := i) hoff hc (fun t ht => by simp [ht]) (by simp) ?_ ?_ ?_ ?_
    · simp only [Function.update_self, Nat.cast_one, abs_le]
      omega
    · simp only [Function.update_self, Nat.cast_one, Int.even_iff]
      omega
    · rcases hl with hl | hl | hl
      · exact Or.inl hl
      · exact Or.inr (Or.inl (by simp [show i - 1 ≠ i by omega, hl]))
      · exact Or.inr (Or.inr (Or.inr fun hm => by rw [mem_inter_iff_ind] at hm; omega))
    · rcases hr with hr | hr | hr
      · exact Or.inl hr
      · exact Or.inr (Or.inl (by simp [hr]))
      · exact Or.inr (Or.inr (Or.inr fun hm => by rw [mem_inter_iff_ind] at hm; omega))
  · have hoffV : ∀ t, t ≠ i →
        countFrom (Finset.range (m + 1) \ v) t = countFrom w' t := fun t ht =>
      countFrom_sdiff_congr hv hw (hoff t ht)
    have hss' : v ⊆ Finset.range (m + 1) := fun a ha => Finset.mem_range.2 (by
      have := hv a ha; omega)
    have g2 := h2.close.abs_gap_le i
    have p2 := h2.parity i
    simp only [Function.update_self, Nat.cast_one, Int.even_iff] at p2
    rw [abs_le] at g2
    refine h2.down (i := i) hoffV sdiff_le F.left_le ?_ (fun t ht => by simp [ht])
      (by simp) ?_ ?_
    · rw [← hcx, Finset.card_sdiff_of_subset hss', hw', Finset.card_sdiff_of_subset hss, hcard]
    · simp only [Function.update_self, Nat.cast_zero, abs_nonpos_iff]
      have e1 := fun h => (h2.close.ind_of_gap_eq_one hi h).1
      have e2 := fun h => (h2.close.symm.ind_of_gap_eq_one hi h).2
      omega
    · simp only [Function.update_self, Nat.cast_zero, Int.even_iff]
      have e1 := fun h => (h2.close.ind_of_gap_eq_one hi h).1
      have e2 := fun h => (h2.close.symm.ind_of_gap_eq_one hi h).2
      omega

/-- An empty weight at `i` is raised to two on one side, if the left neighbour allows it. -/
theorem Slot.raise_or_raise (F : Frame m i w₀ y x) (h : Slot m i w₀ y x U V 0 0)
    (hg : IsGood m i y x U V 2) : Slot m i w₀ y x U V 2 0 ∨ Slot m i w₀ y x U V 0 2 := by
  obtain ⟨w, hw, hag, h1, h2⟩ := h
  have hi := F.one_le
  have him := F.le
  have g1 := h1.min_le i
  have g2 := h2.min_le i
  simp only [Function.update_self, Nat.cast_zero, abs_nonpos_iff] at g1 g2
  obtain ⟨-, hz⟩ : (2 : ℕ) = 2 ∧ (i - 1 = 0 ∨ (U (i - 1) = 0 ∧ V (i - 1) = 0) ∨
      (U (i - 1) + V (i - 1) = 1 ∧ excess m x y (i - 1) = 1)) := by
    rcases hg with hg | hg | hg | hg
    exacts [absurd hg (by omega), hg, absurd hg.1 (by omega), absurd hg.1 (by omega)]
  have hsd := countFrom_sdiff hw (t := i - 1) (by omega)
  have a1 := h1.min_le (i - 1)
  have a2 := h2.min_le (i - 1)
  simp only [Function.update_of_ne (show i - 1 ≠ i by omega)] at a1 a2
  have hz0 : i - 1 = 0 → countFrom w (i - 1) = countFrom y (i - 1) ∧
      countFrom x (i - 1) = countFrom (Finset.range (m + 1) \ w) (i - 1) := by
    intro hz
    have hag0 := hag 0 (by omega)
    rw [countFrom_zero, countFrom_zero] at hag0
    have := F.card_compl
    have := F.card_eq
    have hsd' := countFrom_sdiff hw (t := 0) (by omega)
    rw [hz, countFrom_zero, countFrom_zero, countFrom_zero, countFrom_zero] at *
    omega
  refine (h1.raise_or_raise (V' := Function.update V i 2) (W' := Function.update U i 2) h2.symm hi
    ?_ (sub_eq_zero.1 g1) (sub_eq_zero.1 g2).symm (fun t ht => by simp [ht])
    (fun t ht => by simp [ht]) (by simp) (by simp) ?_ ?_).imp
    (fun h => ⟨w, hw, hag, h, h2⟩) fun h => ⟨w, hw, hag, h1, h.symm⟩
  · exact ind_sdiff (by omega)
  · rcases hz with hz | hz | hz
    · exact Or.inl hz
    all_goals
      refine Or.inr ?_
      simp only [Function.update_of_ne (show i - 1 ≠ i by omega)]
      omega
  · rcases hz with hz | hz | ⟨hz, he⟩
    · obtain ⟨e1, e2⟩ := hz0 hz
      simp [e1, e2]
    all_goals
      unfold excess at *
      rw [abs_le] at a1 a2
      refine ⟨by omega, ?_⟩
      rcases abs_cases (countFrom w (i - 1) - countFrom y (i - 1)) with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
        rcases abs_cases (countFrom x (i - 1) - countFrom (Finset.range (m + 1) \ w) (i - 1)) with
          ⟨f, f'⟩ | ⟨f, f'⟩ <;> omega

/-- Two rows of cells with arrows between neighbours: what makes their complex exact. -/
structure IsLadder (A Q : ℕ → Prop) : Prop where
  two_le : ∀ β, Q β → 2 ≤ β
  lower : ∀ β, A β → 2 ≤ β → Q β
  raise : ∀ β, Q β → 3 ≤ β → A β
  start : A 0 ↔ A 1 ∨ (Q 2 ∧ ¬ A 2)
  excl : A 1 → Q 2 → A 2

/-- The slots of one total weight form a ladder. -/
theorem Frame.isLadder_slot (F : Frame m i w₀ y x) {Z : ℕ} (hg : IsGood m i y x U V Z) :
    IsLadder (fun β => β ≤ Z ∧ Slot m i w₀ y x U V β (Z - β))
      (fun β => 2 ≤ β ∧ β ≤ Z ∧ Slot m i w₀ y x U V (β - 2) (Z - β)) := by
  have hZ : 1 ≤ Z := by rcases hg with h | h | h | h <;> omega
  have swap : ∀ {β γ : ℕ}, Slot m i (Finset.range (m + 1) \ w₀) x y V U γ β ↔
      Slot m i w₀ y x U V β γ := F.slot_swap_iff
  refine ⟨fun β h => h.1, fun β h hβ => ⟨hβ, h.1, h.2.lower hβ⟩, fun β h hβ => ⟨h.2.1, ?_⟩, ?_,
    fun h1 h2 => ⟨h2.2.1, ?_⟩⟩
  · have := h.2.2.raise (by omega)
    rwa [Nat.sub_add_cancel h.1] at this
  · simp only [Nat.zero_le, true_and, Nat.sub_zero, le_refl, Nat.sub_self]
    refine ⟨fun h => ?_, ?_⟩
    · rcases Nat.lt_or_ge Z 2 with hZ2 | hZ2
      · obtain rfl : Z = 1 := by omega
        exact Or.inl ⟨le_rfl, h.across F hg⟩
      by_cases h2 : Slot m i w₀ y x U V 2 (Z - 2)
      · refine Or.inl ⟨hZ, ?_⟩
        have := ((h2.combine F h (by decide)).flip F (by omega) hZ).1
        simpa using this
      · exact Or.inr ⟨⟨hZ2, swap.1 ((h.swap F).lower hZ2)⟩, fun h' => h2 h'.2⟩
    · rintro (⟨-, h⟩ | ⟨⟨hZ2, h⟩, hno⟩)
      · rcases Nat.lt_or_ge Z 2 with hZ2 | hZ2
        · obtain rfl : Z = 1 := by omega
          exact swap.1 ((h.swap F).across F.swap hg.swap)
        · have := (h.flip F le_rfl (by omega)).2
          rwa [Nat.sub_self, Nat.sub_add_cancel hZ] at this
      · rcases Nat.lt_or_ge Z 3 with hZ3 | hZ3
        · obtain rfl : Z = 2 := by omega
          exact (h.raise_or_raise F hg).resolve_left fun h' => hno ⟨le_rfl, h'⟩
        · have := swap.1 ((h.swap F).raise (by omega))
          rwa [Nat.sub_add_cancel hZ2] at this
  · have h2' := h2.2.1
    have := ((h1.2.swap F).flip F.swap (by omega) le_rfl).2
    have := swap.1 this
    rwa [show Z - 1 - 1 = Z - 2 by omega] at this

open Classical in
/-- A cycle on a ladder with the arrows upward has a primitive. -/
theorem IsLadder.exists_primitive {A Q : ℕ → Prop} (L : IsLadder A Q) {a q : ℕ → ZMod 2}
    (ha : ∀ β, a β ≠ 0 → A β) (hq : ∀ β, q β ≠ 0 → Q β)
    (hA : ∀ β, A (β + 1) → q (β + 1) + a β = 0)
    (hQ : ∀ β, Q (β + 2) → q (β + 1) + a β = 0) :
    ∃ a' q' : ℕ → ZMod 2, (∀ β, a' β ≠ 0 → A β) ∧ (∀ β, q' β ≠ 0 → Q β) ∧ a 0 = 0 ∧
      (∀ β, A (β + 1) → q' (β + 1) + a' β = a (β + 1)) ∧
      ∀ β, Q (β + 2) → q' (β + 1) + a' β = q (β + 2) := by
  refine ⟨fun β => if β = 0 then a 1 + (if A 2 then 0 else q 2) else 0,
    fun β => if 2 ≤ β then a β else 0, fun β h => ?_, fun β h => ?_, ?_, fun β hβ => ?_,
    fun β hβ => ?_⟩
  · dsimp only at h
    split_ifs at h with h0 h2
    · subst h0
      exact L.start.2 (Or.inl (ha 1 (by simpa using h)))
    · subst h0
      by_cases h1 : a 1 = 0
      · exact L.start.2 (Or.inr ⟨hq 2 (by simpa [h1] using h), h2⟩)
      · exact L.start.2 (Or.inl (ha 1 h1))
    · simp at h
  · dsimp only at h
    split_ifs at h with h2
    · exact L.lower β (ha β h) h2
    · simp at h
  · by_contra h0
    rcases L.start.1 (ha 0 h0) with h1 | ⟨h2, -⟩
    · have hq1 : q 1 = 0 := by_contra fun h => by have := L.two_le 1 (hq 1 h); omega
      exact h0 (by simpa [hq1] using hA 0 h1)
    · have hq1 : q 1 = 0 := by_contra fun h => by have := L.two_le 1 (hq 1 h); omega
      exact h0 (by simpa [hq1] using hQ 0 h2)
  · rcases β with _ | β
    · have h2 : (if A 2 then (0 : ZMod 2) else q 2) = 0 := by
        split_ifs with h2
        · rfl
        · exact by_contra fun h => h2 (L.excl hβ (hq 2 h))
      simp [h2]
    · simp
  · rcases β with _ | β
    · by_cases h2 : A 2
      · have := hA 1 h2
        simp only [if_pos h2, add_zero,
          if_neg (show ¬ 2 ≤ 1 by omega), zero_add]
        exact (CharTwo.add_eq_zero.1 this).symm
      · have h1 : a 1 = 0 := by_contra fun h => h2 (L.excl (ha 1 h) hβ)
        simp [h2, h1]
    · have h := hA (β + 2) (L.raise _ hβ (by omega))
      simpa using (CharTwo.add_eq_zero.1 h).symm

open Classical in
/-- A cycle on a ladder with the arrows downward has a primitive. -/
theorem IsLadder.exists_primitive' {A Q : ℕ → Prop} (L : IsLadder A Q) {a q : ℕ → ZMod 2}
    (ha : ∀ β, a β ≠ 0 → A β) (hq : ∀ β, q β ≠ 0 → Q β)
    (hA : ∀ β, A β → a (β + 1) + q (β + 2) = 0)
    (hQ : ∀ β, Q β → a β + q (β + 1) = 0) :
    ∃ a' q' : ℕ → ZMod 2, (∀ β, a' β ≠ 0 → A β) ∧ (∀ β, q' β ≠ 0 → Q β) ∧
      (∀ β, A β → a' (β + 1) + q' (β + 2) = a β) ∧
      ∀ β, Q β → a' β + q' (β + 1) = q β := by
  refine ⟨fun β => if A β then (if β = 1 then a 0 else if 2 ≤ β then q β else 0) else 0,
    fun β => if β = 2 ∧ Q 2 ∧ ¬ A 2 then a 0 else 0, fun β h => ?_, fun β h => ?_, fun β hβ => ?_,
    fun β hβ => ?_⟩
  · exact by_contra fun h' => h (if_neg h')
  · dsimp only at h
    split_ifs at h with h'
    · exact h'.1 ▸ h'.2.1
    · simp at h
  · rcases β with _ | _ | β
    · rcases L.start.1 hβ with h1 | h2
      · simp only [Nat.zero_add, h1, if_true]
        rw [if_neg fun h => h.2.2 (L.excl h1 h.2.1), add_zero]
      · have h1 : ¬ A 1 := fun h => h2.2 (L.excl h h2.1)
        simp [h1, h2.1, h2.2]
    · have hq2 : (if A 2 then q 2 else 0) = q 2 := by
        split_ifs with h2
        · rfl
        · exact (by_contra fun h => h2 (L.excl hβ (hq 2 (Ne.symm h))))
      have := hA 0 (L.start.2 (Or.inl hβ))
      simp only [Nat.zero_add, Nat.reduceAdd, if_neg (show ¬ (2 = 1) by omega), le_refl, if_true,
        if_neg (show ¬ (3 = 2 ∧ Q 2 ∧ ¬ A 2) by omega), add_zero, hq2]
      exact (CharTwo.add_eq_zero.1 this).symm
    · have hQ' := hQ (β + 2) (L.lower _ hβ (by omega))
      have hq3 : (if A (β + 3) then q (β + 3) else 0) = q (β + 3) := by
        split_ifs with h2
        · rfl
        · exact (by_contra fun h => h2 (L.raise _ (hq _ (Ne.symm h)) (by omega)))
      simp only [show β + 1 + 1 + 1 = β + 3 by omega, if_neg (show ¬ β + 3 = 1 by omega),
        if_pos (show 2 ≤ β + 3 by omega), hq3]
      rw [if_neg (show ¬ (β + 1 + 1 + 2 = 2 ∧ Q 2 ∧ ¬ A 2) by omega), add_zero]
      exact (CharTwo.add_eq_zero.1 hQ').symm
  · have hβ2 := L.two_le β hβ
    rcases Nat.lt_or_ge β 3 with h3 | h3
    · obtain rfl : β = 2 := by omega
      by_cases h2 : A 2
      · simp [h2]
      · have h1 : a 1 = 0 := by_contra fun h => h2 (L.excl (ha 1 h) hβ)
        have := hA 0 (L.start.2 (Or.inr ⟨hβ, h2⟩))
        simp [h1] at this
        simp [h2, this]
    · simp [L.raise β hβ h3, show ¬ β = 1 by omega, show 2 ≤ β by omega,
        show ¬ β + 1 = 2 by omega]

end BorderedKnot.Duality
