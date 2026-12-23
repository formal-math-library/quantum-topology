/-
The states above and below a leftmost minimum of a bordered knot diagram.
-/
import Canon.Lemmas.BorderedKnot.MinimumStates

/-!
# Passing a leftmost minimum

A state below a leftmost minimum is lifted above it by moving its intervals two places to the
right and adding the interval `1`.  A preferred state above is lowered by dropping one neighbour
of the cup and moving the others back.  Whether a weight between a lifted and a preferred state
vanishes is decided below the minimum.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MinimumLowering.vanishes_lower`: vanishing is the same on the two sides.
-/

namespace BorderedKnot.MinimumLowering

open SliceState SlicePure

/-- The lift of a state below the minimum. -/
def liftState (x : Finset ℕ) : Finset ℕ :=
  insert 1 (x.image (· + 2))

/-- A state above a leftmost minimum that is preferred. -/
def Preferred (y : Finset ℕ) : Prop :=
  1 ∉ y ∧ (0 ∈ y ∨ 2 ∈ y)

/-- The state below that a preferred state above determines, by its members. -/
def IsLowering (y y' : Finset ℕ) : Prop :=
  (∀ a, 1 ≤ a → (a ∈ y' ↔ a + 2 ∈ y)) ∧ (0 ∈ y' ↔ 0 ∈ y ∧ 2 ∈ y) ∧ y'.card + 1 = y.card

variable {x y y' : Finset ℕ}

/-- The members of a lift. -/
theorem mem_liftState {a : ℕ} : a ∈ liftState x ↔ a = 1 ∨ (2 ≤ a ∧ a - 2 ∈ x) := by
  simp only [liftState, Finset.mem_insert, Finset.mem_image]
  refine or_congr_right ⟨?_, fun h => ⟨a - 2, h.2, by omega⟩⟩
  rintro ⟨b, hb, rfl⟩
  exact ⟨by omega, by simpa using hb⟩

/-- The counts of a lift from the third interval on. -/
theorem countFrom_liftState (x : Finset ℕ) (t : ℕ) :
    countFrom (liftState x) (t + 2) = countFrom x t := by
  unfold countFrom
  rw [show (liftState x).filter (t + 2 ≤ ·) = (x.filter (t ≤ ·)).image (· + 2) by
    ext a
    simp only [Finset.mem_filter, mem_liftState, Finset.mem_image]
    constructor
    · rintro ⟨rfl | ⟨h2, h⟩, ht⟩
      · omega
      · exact ⟨a - 2, ⟨h, by omega⟩, by omega⟩
    · rintro ⟨b, ⟨hb, hbt⟩, rfl⟩
      exact ⟨Or.inr ⟨by omega, by simpa using hb⟩, by omega⟩]
  rw [Finset.card_image_of_injective _ (add_left_injective 2)]

/-- A lift has one interval more. -/
theorem card_liftState (x : Finset ℕ) : (liftState x).card = x.card + 1 := by
  rw [liftState, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
    (add_left_injective 2)]

/-- Lifts are lifted. -/
theorem zero_notMem_liftState : 0 ∉ liftState x ∧ 1 ∈ liftState x := by
  simp [mem_liftState]

/-- The counts of a lowering away from its first interval. -/
theorem IsLowering.countFrom_eq (h : IsLowering y y') {t : ℕ} (ht : 1 ≤ t) :
    countFrom y' t = countFrom y (t + 2) := by
  unfold countFrom
  rw [Nat.cast_inj]
  refine Finset.card_bij' (fun a _ => a + 2) (fun a _ => a - 2) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨(h.1 a (by omega)).1 ha.1, by omega⟩
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨(h.1 (a - 2) (by omega)).2 (by rw [show a - 2 + 2 = a by omega]; exact ha.1), by omega⟩
  · intro a _; omega
  · intro a ha
    simp only [Finset.mem_filter] at ha
    omega

/-- The counts of a preferred state at the first three intervals. -/
theorem Preferred.countFrom_low (hy : Preferred y) :
    countFrom y 1 = y.card - ind y 0 ∧ countFrom y 2 = countFrom y 1 ∧
      countFrom y 3 = countFrom y 2 - ind y 2 ∧ 1 ≤ ind y 0 + ind y 2 := by
  have h0 := countFrom_eq_succ_add_ind y 0
  have h1 := countFrom_eq_succ_add_ind y 1
  have h2 := countFrom_eq_succ_add_ind y 2
  rw [countFrom_zero] at h0
  rw [show ind y 1 = 0 from if_neg hy.1] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · unfold ind
    rcases hy.2 with h | h <;> simp only [h, if_true] <;> split <;> omega

/-- The counts of a lift at the first three intervals. -/
theorem countFrom_liftState_low (x : Finset ℕ) :
    countFrom (liftState x) 1 = x.card + 1 ∧ countFrom (liftState x) 2 = x.card ∧
      countFrom (liftState x) 3 = x.card - ind x 0 := by
  have e0 := countFrom_eq_succ_add_ind (liftState x) 0
  have e1 := countFrom_liftState x 1
  have e2 := countFrom_liftState x 0
  have e3 := countFrom_eq_succ_add_ind x 0
  rw [countFrom_zero, card_liftState, show ind (liftState x) 0 = 0 from
    if_neg zero_notMem_liftState.1] at e0
  rw [countFrom_zero] at e2 e3
  refine ⟨?_, ?_, ?_⟩ <;> push_cast at e0 ⊢ <;> linarith

/-- Closeness is the same on the two sides. -/
theorem close_lower (hy : Preferred y) (hlow : IsLowering y y')
    (hcard : (liftState x).card = y.card) : Close (liftState x) y ↔ Close x y' := by
  obtain ⟨p1, p2, p3, p4⟩ := hy.countFrom_low
  obtain ⟨l1, l2, l3⟩ := countFrom_liftState_low x
  have hc : y.card = x.card + 1 := by rw [← hcard, card_liftState]
  have hc' : y'.card = x.card := by have := hlow.2.2; omega
  have hx0 : 0 ≤ ind x 0 ∧ ind x 0 ≤ 1 := by unfold ind; split <;> norm_num
  have hy0 : 0 ≤ ind y 0 ∧ ind y 0 ≤ 1 := by unfold ind; split <;> norm_num
  have hy2 : 0 ≤ ind y 2 ∧ ind y 2 ≤ 1 := by unfold ind; split <;> norm_num
  constructor
  · intro h a
    rcases a with _ | a
    · rw [countFrom_zero, countFrom_zero, hc', hlow.countFrom_eq le_rfl,
        ← countFrom_liftState x (0 + 1)]
      simp only [zero_add, show 1 + 2 = 3 from rfl, l3, p3, p2, p1, hc]
      push_cast
      constructor <;> linarith
    · rw [← countFrom_liftState x (a + 1 + 1), ← countFrom_liftState x (a + 1),
        hlow.countFrom_eq (by omega), hlow.countFrom_eq (by omega)]
      have := h (a + 1 + 2)
      rwa [show a + 1 + 2 + 1 = a + 1 + 1 + 2 by omega] at this
  · intro h a
    rcases a with _ | _ | _ | a
    · simp only [zero_add, l1, p1, countFrom_zero, hc, card_liftState]
      push_cast
      constructor <;> linarith
    · simp only [zero_add, show 1 + 1 = 2 from rfl, l1, l2, p2, p1, hc]
      push_cast
      constructor <;> linarith
    · simp only [zero_add, show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, l2, l3, p3, p2, p1,
        hc]
      push_cast
      constructor <;> linarith
    · have := h (a + 1)
      rw [← countFrom_liftState x (a + 1 + 1), ← countFrom_liftState x (a + 1),
        hlow.countFrom_eq (by omega), hlow.countFrom_eq (by omega)] at this
      rwa [show a + 1 + 1 + 2 = a + 1 + 1 + 1 + 1 by omega,
        show a + 1 + 2 = a + 1 + 1 + 1 by omega] at this

/-- The intervals in both states correspond from the fourth on, and the third to the first. -/
theorem mem_inter_lower (hlow : IsLowering y y') {a : ℕ} :
    (1 ≤ a → (a + 2 ∈ liftState x ∩ y ↔ a ∈ x ∩ y')) ∧
      (0 ∈ x ∩ y' → 2 ∈ liftState x ∩ y) ∧
      (2 ∈ liftState x ∩ y → 0 ∈ x ∩ y' ∨ 0 ∉ y) := by
  refine ⟨fun ha => ?_, ?_, ?_⟩
  · simp [Finset.mem_inter, mem_liftState, hlow.1 a ha]
  · intro h
    simp only [Finset.mem_inter, hlow.2.1] at h
    simp [Finset.mem_inter, mem_liftState, h.1, h.2.2]
  · intro h
    simp only [Finset.mem_inter, mem_liftState] at h
    by_cases h0 : 0 ∈ y
    · exact Or.inl (by simp [Finset.mem_inter, hlow.2.1, h0, h.2, show 0 ∈ x by simpa using h.1])
    · exact Or.inr h0

/-- Vanishing is the same above and below a minimum. -/
theorem vanishes_lower {n : ℕ} (hn : 2 ≤ n) (hy : Preferred y) (hlow : IsLowering y y')
    {W : ℕ → ℕ} {J : Finset ℕ} (hp : IsPure n ⟨liftState x, y, W, J⟩)
    (h0 : W 1 = 0 ∨ W 2 = 0) {W' : ℕ → ℕ} (hW : ∀ t, 1 ≤ t → W' t = W (t + 2)) :
    Vanishes n (liftState x) y W ↔ Vanishes (n - 2) x y' W' := by
  have hcl := close_lower hy hlow hp.card_eq
  have hagree : ∀ t, 1 ≤ t → ((countFrom x t = countFrom y' t ∧ 2 ≤ W' t) ↔
      (countFrom (liftState x) (t + 2) = countFrom y (t + 2) ∧ 2 ≤ W (t + 2))) := fun t ht => by
    rw [countFrom_liftState, hlow.countFrom_eq ht, hW t ht]
  constructor
  · rintro (hc | ⟨i, j, hij, hjn, hi, hj, h⟩)
    · exact Or.inl fun hh => hc (hcl.2 hh)
    have h2 := LeftLifted.two_le_of_run (p := ⟨liftState x, y, W, J⟩) zero_notMem_liftState hp h0
      hij hi hj h
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    refine Or.inr ⟨i, j, by omega, by omega, ?_, fun hm => hj ?_, fun t ht ht' =>
      (hagree t (by omega)).2 (h (t + 2) (by omega) (by omega))⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi'
      · exact fun hm => hi ((mem_inter_lower hlow (a := 0)).2.1 hm)
      · exact fun hm => hi (((mem_inter_lower hlow).1 hi').2 hm)
    · exact ((mem_inter_lower hlow).1 (by omega)).2 hm
  · rintro (hc | ⟨i, j, hij, hjn, hi, hj, h⟩)
    · exact Or.inl fun hh => hc (hcl.1 hh)
    refine Or.inr ⟨i + 2, j + 2, by omega, by omega, ?_, fun hm => hj ?_, fun t ht ht' => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi'
      · intro hm
        rcases (mem_inter_lower hlow (a := 0)).2.2 hm with h' | h'
        · exact hi h'
        · obtain ⟨p1, p2, p3, p4⟩ := hy.countFrom_low
          obtain ⟨l1, l2, l3⟩ := countFrom_liftState_low x
          have e := ((hagree 1 le_rfl).1 (h 1 (by omega) (by omega))).1
          simp only [Finset.mem_inter, mem_liftState] at hm
          have hx : 0 ∈ x := by simpa using hm.1
          have hc : (y.card : ℤ) = x.card + 1 := by
            rw [show y.card = x.card + 1 from hp.card_eq.symm.trans (card_liftState x)]; push_cast
            rfl
          rw [show 1 + 2 = 3 from rfl, l3, p3, p2, p1, show ind y 0 = 0 from if_neg h',
            show ind y 2 = 1 from if_pos hm.2, show ind x 0 = 1 from if_pos hx] at e
          omega
      · exact fun hm => hi (((mem_inter_lower hlow).1 hi').1 hm)
    · exact ((mem_inter_lower hlow).1 (by omega)).1 hm
    · have := (hagree (t - 2) (by omega)).1 (h (t - 2) (by omega) (by omega))
      rwa [show t - 2 + 2 = t by omega] at this

/-- A state close to a lift and without the interval `1` is preferred. -/
theorem preferred_of_close (h : Close (liftState x) y) (hc : (liftState x).card = y.card)
    (h1 : 1 ∉ y) : Preferred y := by
  refine ⟨h1, ?_⟩
  by_contra hh
  rw [not_or] at hh
  have e0 := countFrom_eq_succ_add_ind y 0
  have e1 := countFrom_eq_succ_add_ind y 1
  have e2 := countFrom_eq_succ_add_ind y 2
  obtain ⟨l1, l2, l3⟩ := countFrom_liftState_low x
  have := (h 2).2
  rw [countFrom_zero, ← hc, card_liftState, show ind y 0 = 0 from if_neg hh.1] at e0
  rw [show ind y 1 = 0 from if_neg h1] at e1
  rw [show ind y 2 = 0 from if_neg hh.2] at e2
  simp only [zero_add, show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl] at *
  push_cast at e0
  omega

end BorderedKnot.MinimumLowering
