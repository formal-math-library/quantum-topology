/-
Pure elements for two strands with a given type.
-/
import Canon.Lemmas.BorderedKnot.SourceCrossing.Types

/-!
# Pure elements for two strands with a given type
-/

namespace BorderedKnot.SourceCrossing

open SliceState DAOperations

variable {m k i : ℕ} {S : Finset ℕ}

/-- The two weights of an elementary element as a weight vector. -/
def Elementary.weight (e : Elementary) (t : ℕ) : ℕ :=
  if t = 1 then e.weight₁ else if t = 2 then e.weight₂ else 0

/-- A pure element for two strands with given states and type. -/
theorem exists_pure {x y : IdemState 2 k} {e : Elementary} {J : Finset ℕ}
    (hJ : J ⊆ S ∩ Finset.Icc 1 2) (h₁ : e.shifts.left = countFrom x.1 1 - countFrom y.1 1)
    (h₂ : e.shifts.right = countFrom x.1 2 - countFrom y.1 2)
    (hv : ¬ Vanishes 2 x.1 y.1 e.weight) :
    ∃ a : PureElement 2 k S, a.left = x ∧ a.right = y ∧ typeAt 1 a = (e, J) := by
  have hc : ∀ t, t ≠ 1 → t ≠ 2 → countFrom x.1 t - countFrom y.1 t = 0 := fun t h h' => by
    obtain rfl | ht : t = 0 ∨ 2 < t := by omega
    · rw [countFrom_zero, countFrom_zero, x.card, y.card, sub_self]
    · rw [countFrom_of_bound x.le ht, countFrom_of_bound y.le ht, sub_self]
  refine ⟨⟨x, y, e.weight, J, fun t => ?_, fun t => ?_, fun t ht => ?_, hJ, hv⟩, rfl, rfl,
    typeAt_eq h₁ h₂ rfl rfl ?_⟩
  · by_cases h1 : t = 1
    · rw [h1, ← h₁, Elementary.weight, if_pos rfl, Elementary.weight₁, Int.abs_eq_natAbs]; omega
    by_cases h2 : t = 2
    · rw [h2, ← h₂, Elementary.weight, if_neg (by omega), if_pos rfl, Elementary.weight₂,
        Int.abs_eq_natAbs]
      omega
    · simp [hc t h1 h2]
  · by_cases h1 : t = 1
    · rw [h1, ← h₁, Elementary.weight, if_pos rfl, Elementary.weight₁, Int.even_iff]; omega
    by_cases h2 : t = 2
    · rw [h2, ← h₂, Elementary.weight, if_neg (by omega), if_pos rfl, Elementary.weight₂,
        Int.even_iff]
      omega
    · simp [hc t h1 h2, Elementary.weight, h1, h2]
  · rw [Elementary.weight, if_neg (by omega), if_neg (by omega)]
  · ext j
    have h : j ∈ J → j = 1 ∨ j = 2 := fun h => by
      have := (Finset.mem_inter.1 (hJ h)).2
      rw [Finset.mem_Icc] at this
      omega
    simp only [pairPoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Nat.add_sub_cancel_left]
    tauto

/-- For two strands it suffices to compare three pairs of counts. -/
theorem close_of {x y : IdemState 2 k} (h : ∀ a < 3, countFrom x.1 (a + 1) ≤ countFrom y.1 a ∧
    countFrom y.1 (a + 1) ≤ countFrom x.1 a) : Close x.1 y.1 := fun a => by
  by_cases ha : a < 3
  · exact h a ha
  · have hx := fun t (ht : 2 < t) => countFrom_of_bound x.le ht
    have hy := fun t (ht : 2 < t) => countFrom_of_bound y.le ht
    rw [hx _ (by omega), hx _ (by omega), hy _ (by omega), hy _ (by omega)]
    exact ⟨le_rfl, le_rfl⟩

/-- In the algebra of two strands and two intervals nothing vanishes. -/
theorem not_vanishes_two (x y : IdemState 2 2) (W : ℕ → ℕ) : ¬ Vanishes 2 x.1 y.1 W := by
  have key : ∀ x ∈ (Finset.range 3).powersetCard 2, ∀ y ∈ (Finset.range 3).powersetCard 2,
      (∀ a < 3, countFrom x (a + 1) ≤ countFrom y a ∧ countFrom y (a + 1) ≤ countFrom x a) ∧
        ∀ i ∈ Finset.range 3, ∀ j ∈ Finset.range 3, i < j → i ∉ x ∩ y → j ∉ x ∩ y →
          ∃ t < 3, i < t ∧ t ≤ j ∧ countFrom x t ≠ countFrom y t := by
    decide
  obtain ⟨h₁, h₂⟩ := key x.1 x.2 y.1 y.2
  rintro (h | ⟨i, j, h, hj, hi, hj', hW⟩)
  · exact h (close_of h₁)
  · obtain ⟨t, -, h1, h2, h3⟩ := h₂ i (Finset.mem_range.2 (by omega)) j
      (Finset.mem_range.2 (by omega)) h hi hj'
    exact h3 (hW t h1 h2).1

/-- Between neighbouring single intervals nothing vanishes that has no full turn elsewhere. -/
theorem not_vanishes_single {a : ℕ} {W : ℕ → ℕ} (hW : ∀ t, t ≠ a + 1 → W t < 2) :
    ¬ Vanishes 2 {a} {a + 1} W := by
  have hc : ∀ a t, countFrom {a} t = if t ≤ a then 1 else 0 := fun a t => by
    rw [countFrom, Finset.filter_singleton]
    split_ifs <;> rfl
  rintro (h | ⟨i, j, h, -, -, -, hW'⟩)
  · exact h fun t => by simp only [hc]; split_ifs <;> omega
  · obtain ⟨h₁, h₂⟩ := hW' j h le_rfl
    by_cases hj : j = a + 1
    · simp [hc, hj] at h₁
    · exact absurd h₂ (hW j hj).not_ge

/-- Two states of two strands realise a product of shifts between two corners. -/
theorem exists_chain_one {s : Shifts} {q q' : Corner} (h : s.Joins (q = .north) (q' = .north)) :
    ∃ x ∈ (Finset.range 3).powersetCard 2, ∃ y ∈ (Finset.range 3).powersetCard 2,
      (1 ∈ x ↔ q = .north) ∧ (1 ∈ y ↔ q' = .north) ∧ s.left = countFrom x 1 - countFrom y 1 ∧
        s.right = countFrom x 2 - countFrom y 2 := by
  cases s <;> cases q <;> cases q' <;> simp [Shifts.Joins] at h <;> decide

/-- Three states of two strands realise two products of shifts from the corner south, unless these
are `R₁` and `R₂` or `L₂` and `L₁`. -/
theorem exists_chain_two {s s' : Shifts} {u : Prop} {q : Corner} (h : s.Joins False u)
    (h' : s'.Joins u (q = .north))
    (h3 : s.left + s'.left - liftLeft q ≤ 1 ∧ -1 ≤ s.left + s'.left - liftLeft q)
    (h4 : s.right + s'.right - liftRight q ≤ 1 ∧ -1 ≤ s.right + s'.right - liftRight q)
    (h5 : ¬ (s = .R₁ ∧ s' = .R₂)) (h6 : ¬ (s = .L₂ ∧ s' = .L₁)) :
    ∃ x ∈ (Finset.range 3).powersetCard 2, ∃ y ∈ (Finset.range 3).powersetCard 2,
      ∃ z ∈ (Finset.range 3).powersetCard 2, 1 ∉ x ∧ (1 ∈ z ↔ q = .north) ∧
        (s.left = countFrom x 1 - countFrom y 1 ∧ s.right = countFrom x 2 - countFrom y 2) ∧
        s'.left = countFrom y 1 - countFrom z 1 ∧ s'.right = countFrom y 2 - countFrom z 2 := by
  by_cases hu : u <;> cases s <;> cases s' <;> cases q <;>
    simp [Shifts.Joins, hu, Shifts.left, Shifts.right, liftLeft, liftRight] at h h' h3 h4 h5 h6 <;>
    decide

/-- The only terms with the shifts `R₁` and `R₂` whose output has no power of `U₂`. -/
theorem Two.eq_east {a a' b Y} (h : Two a a' b Y) (ha : a.shifts = .R₁) (ha' : a'.shifts = .R₂)
    (hb : b.weight₂ < 2) :
    ∃ t, a = ⟨.R₁, 0, 0⟩ ∧ a' = ⟨.R₂, 0, t⟩ ∧ b = ⟨.R₁, t, 0⟩ ∧ Y = .east := by
  cases h with
  | east t => exact ⟨t, rfl, rfl, rfl, rfl⟩
  | first h | second h => rw [Elementary.weight₂_mul] at hb; omega
  | west | north_zero | north_zero' => simp at ha ha'
  | east_lt _ h | east_le _ h | west_lt _ h | west_le _ h | north_lt _ h | north_le _ h
  | north_lt' _ h | north_le' _ h =>
    rcases h with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> simp at ha ha'

/-- The only terms with the shifts `L₂` and `L₁` whose output has no power of `U₁`. -/
theorem Two.eq_west {a a' b Y} (h : Two a a' b Y) (ha : a.shifts = .L₂) (ha' : a'.shifts = .L₁)
    (hb : b.weight₁ < 2) :
    ∃ n, a = ⟨.L₂, 0, 0⟩ ∧ a' = ⟨.L₁, n, 0⟩ ∧ b = ⟨.L₂, 0, n⟩ ∧ Y = .west := by
  cases h with
  | west n => exact ⟨n, rfl, rfl, rfl, rfl⟩
  | first h | second h => rw [Elementary.weight₁_mul] at hb; omega
  | east | north_zero | north_zero' => simp at ha ha'
  | east_lt _ h | east_le _ h | west_lt _ h | west_le _ h | north_lt _ h | north_le _ h
  | north_lt' _ h | north_le' _ h =>
    rcases h with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> simp at ha ha'

/-- The state with a single interval. -/
def single (a : ℕ) (ha : a < 3) : IdemState 2 1 :=
  ⟨{a}, Finset.mem_powersetCard.2 ⟨by simpa using ha, rfl⟩⟩

/-- Single intervals realise `R₁` and `R₂` from the corner south to the corner east. -/
theorem exists_chain_east {J J' : Finset ℕ} (hJ : J ⊆ S ∩ Finset.Icc 1 2)
    (hJ' : J' ⊆ S ∩ Finset.Icc 1 2) (t : ℕ) :
    ∃ (X Y : CrossingState 2 1 1) (a a' : PureElement 2 1 S), X.corner = .south ∧
      Y.corner = .east ∧ typeAt 1 a = (⟨.R₁, 0, 0⟩, J) ∧ typeAt 1 a' = (⟨.R₂, 0, t⟩, J') ∧
        Composable X.upper [a, a'] Y.upper ∧
          ¬ Vanishes 2 X.lower.1 Y.lower.1 (Elementary.weight ⟨.R₁, t, 0⟩) := by
  have h₁ : ∀ t, ¬ Vanishes 2 (single 0 (by omega)).1 (single 1 (by omega)).1
      (Elementary.weight ⟨.R₁, t, 0⟩) := fun t => not_vanishes_single fun s hs => by
    rw [Elementary.weight, if_neg hs]
    split_ifs <;> simp [Elementary.weight₂, Shifts.right]
  have h₂ : ¬ Vanishes 2 (single 1 (by omega)).1 (single 2 (by omega)).1
      (Elementary.weight ⟨.R₂, 0, t⟩) := not_vanishes_single fun s hs => by
    rw [Elementary.weight, if_neg (c := s = 2) hs]
    split_ifs <;> simp [Elementary.weight₁, Shifts.left]
  obtain ⟨a, a₁, a₂, a₃⟩ := exists_pure hJ (by decide) (by decide) (h₁ 0)
  obtain ⟨a', a₁', a₂', a₃'⟩ := exists_pure (e := ⟨.R₂, 0, t⟩) hJ' rfl rfl h₂
  exact ⟨⟨(.south, single 0 (by omega)), ⟨le_rfl, le_rfl⟩, show 1 ∉ ({0} : Finset ℕ) by decide⟩,
    ⟨(.east, single 2 (by omega)), ⟨le_rfl, le_rfl⟩,
      show 1 ∉ ({2} : Finset ℕ) ∧ 1 + 1 ∈ ({2} : Finset ℕ) by decide⟩,
    a, a', rfl, rfl, a₃, a₃', ⟨a₁, a₁'.trans a₂.symm, a₂'⟩, h₁ t⟩

/-- Single intervals realise `L₂` and `L₁` from the corner south to the corner west. -/
theorem exists_chain_west {J J' : Finset ℕ} (hJ : J ⊆ S ∩ Finset.Icc 1 2)
    (hJ' : J' ⊆ S ∩ Finset.Icc 1 2) (n : ℕ) :
    ∃ (X Y : CrossingState 2 1 1) (a a' : PureElement 2 1 S), X.corner = .south ∧
      Y.corner = .west ∧ typeAt 1 a = (⟨.L₂, 0, 0⟩, J) ∧ typeAt 1 a' = (⟨.L₁, n, 0⟩, J') ∧
        Composable X.upper [a, a'] Y.upper ∧
          ¬ Vanishes 2 X.lower.1 Y.lower.1 (Elementary.weight ⟨.L₂, 0, n⟩) := by
  have h₁ : ∀ n, ¬ Vanishes 2 (single 2 (by omega)).1 (single 1 (by omega)).1
      (Elementary.weight ⟨.L₂, 0, n⟩) := fun t => mt Vanishes.symm <| not_vanishes_single
    fun s hs => by
      rw [Elementary.weight, if_neg (c := s = 2) hs]
      split_ifs <;> simp [Elementary.weight₁, Shifts.left]
  have h₂ : ¬ Vanishes 2 (single 1 (by omega)).1 (single 0 (by omega)).1
      (Elementary.weight ⟨.L₁, n, 0⟩) := mt Vanishes.symm <| not_vanishes_single fun s hs => by
    rw [Elementary.weight, if_neg hs]
    split_ifs <;> simp [Elementary.weight₂, Shifts.right]
  obtain ⟨a, a₁, a₂, a₃⟩ := exists_pure hJ (by decide) (by decide) (h₁ 0)
  obtain ⟨a', a₁', a₂', a₃'⟩ := exists_pure (e := ⟨.L₁, n, 0⟩) hJ' rfl rfl h₂
  exact ⟨⟨(.south, single 2 (by omega)), ⟨le_rfl, le_rfl⟩, show 1 ∉ ({2} : Finset ℕ) by decide⟩,
    ⟨(.west, single 0 (by omega)), ⟨le_rfl, le_rfl⟩,
      show 1 ∉ ({0} : Finset ℕ) ∧ 1 - 1 ∈ ({0} : Finset ℕ) by decide⟩,
    a, a', rfl, rfl, a₃, a₃', ⟨a₁, a₁'.trans a₂.symm, a₂'⟩, h₁ n⟩

/-- The counts along a composable list telescope. -/
theorem sum_shifts {x y : IdemState m k} {as : List (PureElement m k S)} (h : Composable x as y) :
    ((as.map (typeAt i)).map fun e => e.1.shifts.left).sum = countFrom x.1 i - countFrom y.1 i ∧
      ((as.map (typeAt i)).map fun e => e.1.shifts.right).sum =
        countFrom x.1 (i + 1) - countFrom y.1 (i + 1) := by
  induction as generalizing x with
  | nil =>
    obtain rfl : x = y := h
    simp
  | cons a as ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h₁, h₂, -⟩ := typeAt_spec i a
    obtain ⟨h₃, h₄⟩ := ih h
    simp only [List.map_cons, List.sum_cons, h₁, h₂, h₃, h₄]
    constructor <;> ring

end BorderedKnot.SourceCrossing
