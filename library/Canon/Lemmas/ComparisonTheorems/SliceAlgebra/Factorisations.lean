/-
Factorisations between the idempotent states of a slice of a bordered knot diagram.
-/
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators

/-!
# States through which elements of the algebra of a slice factor

The number of elements of a state from each position on determines the state, and every function
that starts at the size of the state, ends at zero and drops by at most one at each position is the
count of a state.  So between two states one finds others with prescribed counts, and the minimal
relative weights add up along them.

* If two states are far, then some element moves two steps in one direction on the way from the one
  to the other.
* If two states have a generating interval `i + 1, …, j`, then on the way from the one to the other,
  with a full turn at each of these positions, there is a state that holds neither of the intervals
  beside the position `j`.

## Main results

* `ComparisonTheorems.SliceAlgebra.exists_double_shift`: two steps of one element between far states.
* `ComparisonTheorems.SliceAlgebra.exists_state_missing`: a state that misses both sides of `j`.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot BorderedKnot.SliceState

variable {m k : ℕ}

/-- A state with given numbers of elements from each position on. -/
theorem exists_idemState (v : ℕ → ℤ) (h0 : v 0 = k) (hm : ∀ t, m < t → v t = 0)
    (hs : ∀ t, v (t + 1) ≤ v t ∧ v t ≤ v (t + 1) + 1) :
    ∃ w : IdemState m k, ∀ t, countFrom w.1 t = v t := by
  let s : Finset ℕ := (Finset.range (m + 1)).filter fun t => v (t + 1) < v t
  have hsm : ∀ a ∈ s, a ≤ m := fun a ha => by
    have := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    omega
  have hcount : ∀ n t, m + 1 ≤ t + n → countFrom s t = v t := fun n => by
    induction n with
    | zero =>
      intro t ht
      rw [countFrom_of_bound hsm (by omega), hm t (by omega)]
    | succ n ih =>
      intro t ht
      rw [countFrom_eq_succ_add_ind, ih (t + 1) (by omega)]
      have h1 := hs t
      unfold ind
      by_cases h : t ∈ s
      · have := (Finset.mem_filter.1 h).2
        rw [if_pos h]
        omega
      · rw [if_neg h]
        have h2 : ¬ (t ≤ m ∧ v (t + 1) < v t) := fun h' =>
          h (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h'.2⟩)
        by_cases htm : t ≤ m
        · have : ¬ v (t + 1) < v t := fun h' => h2 ⟨htm, h'⟩
          omega
        · rw [hm t (by omega), hm (t + 1) (by omega)]
          omega
  refine ⟨⟨s, Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, ?_⟩⟩,
    fun t => hcount (m + 1) t (by omega)⟩
  have := hcount (m + 1) 0 (by omega)
  rw [countFrom_zero, h0] at this
  exact_mod_cast this

/-- The numbers of elements of a state from consecutive positions on. -/
theorem countFrom_step (x : Finset ℕ) (t : ℕ) :
    countFrom x (t + 1) ≤ countFrom x t ∧ countFrom x t ≤ countFrom x (t + 1) + 1 := by
  have := countFrom_eq_succ_add_ind x t
  unfold ind at this
  split at this <;> omega

/-- An interval lies in a state exactly when the counts drop there. -/
theorem mem_iff_countFrom (x : Finset ℕ) (t : ℕ) :
    t ∈ x ↔ countFrom x t = countFrom x (t + 1) + 1 := by
  have := countFrom_eq_succ_add_ind x t
  unfold ind at this
  split at this <;> simp_all

/-- A state between two states whose counts are, as far as the two states permit it, given
numbers. -/
theorem exists_between (x y : IdemState m k) (r : ℕ → ℤ)
    (hr : ∀ t, r (t + 1) ≤ r t ∧ r t ≤ r (t + 1) + 1) :
    ∃ w : IdemState m k, ∀ t, countFrom w.1 t =
      max (min (countFrom x.1 t) (countFrom y.1 t))
        (min (max (countFrom x.1 t) (countFrom y.1 t)) (r t)) := by
  refine exists_idemState _ ?_ (fun t ht => ?_) fun t => ?_
  · rw [countFrom_zero, countFrom_zero, x.card, y.card]
    omega
  · rw [countFrom_of_bound x.le ht, countFrom_of_bound y.le ht]
    omega
  · have h1 := countFrom_step x.1 t
    have h2 := countFrom_step y.1 t
    have h3 := hr t
    omega

/-- The right shift across the position `j` changes the counts at `j` alone. -/
theorem eq_move_of_countFrom {x y : Finset ℕ} {j : ℕ} (h : ∀ t, countFrom y t =
      countFrom x t + if t = j + 1 then 1 else 0) (hj : j ∈ x) (hj' : j + 1 ∉ x) :
    y = insert (j + 1) (x.erase j) := by
  refine eq_of_countFrom_eq fun t => ?_
  rw [h, countFrom_move hj hj']
  split_ifs <;> omega

/-- Suppose that `x` has more elements from `a + 1` on than `y` has from `a` on.  Then on the way
from `x` to `y` there are three states, each the right shift of the next, across the position
`a + 1` and then across the position `a`, and the minimal relative weights add up along them. -/
theorem exists_double_shift_of_lt (x y : IdemState m k) {a : ℕ}
    (h : countFrom y.1 a < countFrom x.1 (a + 1)) :
    ∃ u v w : IdemState m k, 1 ≤ a ∧ a + 1 ≤ m ∧
      (a - 1 ∈ w.1 ∧ a ∉ w.1 ∧ v.1 = insert a (w.1.erase (a - 1))) ∧
      (a ∈ v.1 ∧ a + 1 ∉ v.1 ∧ u.1 = insert (a + 1) (v.1.erase a)) ∧
      ∀ t, |countFrom x.1 t - countFrom u.1 t| + |countFrom w.1 t - countFrom y.1 t| +
        (if t = a ∨ t = a + 1 then 1 else 0) = |countFrom x.1 t - countFrom y.1 t| := by
  have ha1 : 1 ≤ a := by
    by_contra h0
    obtain rfl : a = 0 := by omega
    have := countFrom_step x.1 0
    rw [countFrom_zero, x.card] at this
    rw [countFrom_zero, y.card] at h
    omega
  have ha2 : a + 1 ≤ m := by
    by_contra h0
    rw [countFrom_of_bound x.le (by omega)] at h
    have : (0 : ℤ) ≤ countFrom y.1 a := by simp [countFrom]
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, countFrom y.1 (b + 1) = c := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := exists_between x y (fun t => if t ≤ b + 1 + 1 then c + 1 else c)
    fun t => by split_ifs <;> omega
  obtain ⟨v, hv⟩ := exists_between x y (fun t => if t ≤ b + 1 then c + 1 else c)
    fun t => by split_ifs <;> omega
  obtain ⟨w, hw⟩ := exists_between x y (fun t => if t ≤ b then c + 1 else c)
    fun t => by split_ifs <;> omega
  have hx := countFrom_step x.1 (b + 1)
  have hy := countFrom_step y.1 (b + 1)
  have hvw : ∀ t, countFrom v.1 t = countFrom w.1 t + if t = b + 1 then 1 else 0 := fun t => by
    rw [hv, hw]
    by_cases ht : t = b + 1
    · subst ht
      simp only [le_refl, show ¬ b + 1 ≤ b by omega, if_true, if_false]
      omega
    · rw [if_neg ht, add_zero, if_congr (show t ≤ b + 1 ↔ t ≤ b by omega) rfl rfl]
  have huv : ∀ t, countFrom u.1 t = countFrom v.1 t + if t = b + 1 + 1 then 1 else 0 := fun t => by
    rw [hu, hv]
    by_cases ht : t = b + 1 + 1
    · subst ht
      simp only [le_refl, show ¬ b + 1 + 1 ≤ b + 1 by omega, if_true, if_false]
      omega
    · rw [if_neg ht, add_zero, if_congr (show t ≤ b + 1 + 1 ↔ t ≤ b + 1 by omega) rfl rfl]
  have hbw : b ∈ w.1 := by
    have h1 := hw b
    have h2 := hw (b + 1)
    have h3 := countFrom_step x.1 b
    have h4 := countFrom_step y.1 b
    rw [if_pos le_rfl] at h1
    rw [if_neg (by omega)] at h2
    rw [mem_iff_countFrom]
    omega
  have hbw' : b + 1 ∉ w.1 := by
    have h1 := hw (b + 1)
    have h2 := hw (b + 1 + 1)
    rw [if_neg (by omega)] at h1 h2
    rw [mem_iff_countFrom]
    omega
  have hbv : b + 1 ∈ v.1 := by
    have h1 := hv (b + 1)
    have h2 := hv (b + 1 + 1)
    rw [if_pos le_rfl] at h1
    rw [if_neg (by omega)] at h2
    rw [mem_iff_countFrom]
    omega
  have hbv' : b + 1 + 1 ∉ v.1 := by
    have h1 := hv (b + 1 + 1)
    have h2 := hv (b + 1 + 1 + 1)
    have h3 := countFrom_step x.1 (b + 1 + 1)
    have h4 := countFrom_step y.1 (b + 1 + 1)
    rw [if_neg (by omega)] at h1 h2
    rw [mem_iff_countFrom]
    omega
  refine ⟨u, v, w, ha1, ha2, ⟨hbw, hbw', eq_move_of_countFrom hvw hbw hbw'⟩,
    ⟨hbv, hbv', eq_move_of_countFrom huv hbv hbv'⟩, fun t => ?_⟩
  have h1 := huv t
  have h2 := hvw t
  have h3 := hw t
  simp only [abs_eq_max_neg]
  by_cases ht : t = b + 1
  · subst ht
    rw [if_neg (by omega)] at h1 h3
    rw [if_pos rfl] at h2
    rw [if_pos (Or.inl rfl)]
    omega
  by_cases ht' : t = b + 1 + 1
  · subst ht'
    rw [if_neg (by omega)] at h2 h3
    rw [if_pos rfl] at h1
    rw [if_pos (Or.inr rfl)]
    omega
  · rw [if_neg (by omega)] at h1 h2
    rw [if_neg (by omega)]
    omega

/-- Between two states that are far there are three states, each the right shift of the next or
each the left shift of the next, so that one element moves by two steps, and the minimal relative
weights add up along them. -/
theorem exists_double_shift (x y : IdemState m k) (h : ¬ Close x.1 y.1) :
    ∃ (a : ℕ) (u v w : IdemState m k), 1 ≤ a ∧ a + 1 ≤ m ∧
      (a - 1 ∈ w.1 ∧ a ∉ w.1 ∧ v.1 = insert a (w.1.erase (a - 1))) ∧
      (a ∈ v.1 ∧ a + 1 ∉ v.1 ∧ u.1 = insert (a + 1) (v.1.erase a)) ∧
      ((∀ t, |countFrom x.1 t - countFrom u.1 t| + |countFrom w.1 t - countFrom y.1 t| +
          (if t = a ∨ t = a + 1 then 1 else 0) = |countFrom x.1 t - countFrom y.1 t|) ∨
        ∀ t, |countFrom x.1 t - countFrom w.1 t| + |countFrom u.1 t - countFrom y.1 t| +
          (if t = a ∨ t = a + 1 then 1 else 0) = |countFrom x.1 t - countFrom y.1 t|) := by
  obtain ⟨a, ha⟩ := not_forall.1 h
  by_cases hxy : countFrom y.1 a < countFrom x.1 (a + 1)
  · obtain ⟨u, v, w, h1, h2, h3, h4, h5⟩ := exists_double_shift_of_lt x y hxy
    exact ⟨a, u, v, w, h1, h2, h3, h4, Or.inl h5⟩
  · have hyx : countFrom x.1 a < countFrom y.1 (a + 1) := by
      by_contra h'
      exact ha ⟨not_lt.1 hxy, not_lt.1 h'⟩
    obtain ⟨u, v, w, h1, h2, h3, h4, h5⟩ := exists_double_shift_of_lt y x hyx
    refine ⟨a, u, v, w, h1, h2, h3, h4, Or.inr fun t => ?_⟩
    rw [abs_sub_comm (countFrom x.1 t) (countFrom y.1 t), ← h5 t,
      abs_sub_comm (countFrom x.1 t), abs_sub_comm (countFrom u.1 t),
      add_comm |countFrom w.1 t - countFrom x.1 t|]

/-- Suppose that `i + 1, …, j` is a generating interval of two states.  Then there is a state that
holds neither `j - 1` nor `j`, and the way through it, with a full turn at `j`, has the same weights
as the direct way with a full turn at each of the positions `i + 1, …, j`. -/
theorem exists_state_missing (x y : IdemState m k) {i j : ℕ} (hij : i < j) (hjm : j ≤ m)
    (hi : i ∉ x.1 ∩ y.1) (hj : j ∉ x.1 ∩ y.1) (hin : ∀ t, i < t → t < j → t ∈ x.1 ∩ y.1)
    (heq : ∀ t, i < t → t ≤ j → countFrom x.1 t = countFrom y.1 t) :
    ∃ w : IdemState m k, j - 1 ∉ w.1 ∧ j ∉ w.1 ∧
      ∀ t, |countFrom x.1 t - countFrom w.1 t| + |countFrom w.1 t - countFrom y.1 t| +
        (if t = j then 2 else 0) = |countFrom x.1 t - countFrom y.1 t| +
          if i < t ∧ t ≤ j then 2 else 0 := by
  have hdrop : ∀ t, i < t → t < j → countFrom x.1 t = countFrom x.1 (t + 1) + 1 := fun t h1 h2 =>
    (mem_iff_countFrom _ _).1 (Finset.mem_inter.1 (hin t h1 h2)).1
  have hi' : ¬ (countFrom x.1 i = countFrom x.1 (i + 1) + 1 ∧
      countFrom y.1 i = countFrom y.1 (i + 1) + 1) := fun h =>
    hi (Finset.mem_inter.2 ⟨(mem_iff_countFrom _ _).2 h.1, (mem_iff_countFrom _ _).2 h.2⟩)
  have hj' : ¬ (countFrom x.1 j = countFrom x.1 (j + 1) + 1 ∧
      countFrom y.1 j = countFrom y.1 (j + 1) + 1) := fun h =>
    hj (Finset.mem_inter.2 ⟨(mem_iff_countFrom _ _).2 h.1, (mem_iff_countFrom _ _).2 h.2⟩)
  have xi := countFrom_step x.1 i
  have yi := countFrom_step y.1 i
  have xj := countFrom_step x.1 j
  have yj := countFrom_step y.1 j
  have ei := heq (i + 1) (by omega) (by omega)
  have ej := heq j hij le_rfl
  let v : ℕ → ℤ := fun t => if i < t ∧ t < j then countFrom x.1 t - 1 else
    max (min (countFrom x.1 t) (countFrom y.1 t)) (min (max (countFrom x.1 t) (countFrom y.1 t))
      (if t ≤ i then countFrom x.1 (i + 1) else countFrom x.1 j))
  have v1 : ∀ t, t ≤ i → v t = max (min (countFrom x.1 t) (countFrom y.1 t))
      (min (max (countFrom x.1 t) (countFrom y.1 t)) (countFrom x.1 (i + 1))) := fun t ht => by
    simp only [v]
    rw [if_neg (by omega), if_pos ht]
  have v2 : ∀ t, i < t → t < j → v t = countFrom x.1 t - 1 := fun t ht ht' => if_pos ⟨ht, ht'⟩
  have v3 : ∀ t, j ≤ t → v t = max (min (countFrom x.1 t) (countFrom y.1 t))
      (min (max (countFrom x.1 t) (countFrom y.1 t)) (countFrom x.1 j)) := fun t ht => by
    simp only [v]
    rw [if_neg (by omega), if_neg (by omega)]
  have vi : v i = countFrom x.1 (i + 1) := by
    rw [v1 i le_rfl]
    omega
  have vj : v j = countFrom x.1 j := by
    rw [v3 j le_rfl]
    omega
  have vj' : v (j + 1) = countFrom x.1 j := by
    rw [v3 (j + 1) (by omega)]
    omega
  have vpred : v (j - 1) = countFrom x.1 j := by
    by_cases h : i < j - 1
    · have := hdrop (j - 1) h (by omega)
      rw [v2 _ h (by omega), this, show j - 1 + 1 = j by omega]
      omega
    · obtain rfl : j = i + 1 := by omega
      exact vi
  obtain ⟨w, hw⟩ := exists_idemState (m := m) (k := k) v
    (by
      rw [v1 0 (Nat.zero_le i), countFrom_zero, countFrom_zero, x.card, y.card]
      omega)
    (fun t ht => by
      rw [v3 t (by omega), countFrom_of_bound x.le ht, countFrom_of_bound y.le ht]
      omega)
    fun t => by
      have hx := countFrom_step x.1 t
      have hy := countFrom_step y.1 t
      rcases lt_trichotomy t i with h | rfl | h
      · rw [v1 t h.le, v1 (t + 1) h]
        omega
      · rw [vi]
        by_cases h : t + 1 < j
        · rw [v2 _ (by omega) h]
          omega
        · obtain rfl : j = t + 1 := by omega
          rw [vj]
          omega
      · by_cases h' : t < j
        · have := hdrop t h h'
          rw [v2 t h h']
          by_cases h'' : t + 1 < j
          · rw [v2 _ (by omega) h'']
            omega
          · obtain rfl : j = t + 1 := by omega
            rw [vj]
            omega
        · rw [v3 t (by omega), v3 (t + 1) (by omega)]
          omega
  refine ⟨w, ?_, ?_, fun t => ?_⟩
  · rw [mem_iff_countFrom, show j - 1 + 1 = j by omega, hw, hw, vpred, vj]
    omega
  · rw [mem_iff_countFrom, hw, hw, vj, vj']
    omega
  · rw [hw]
    simp only [abs_eq_max_neg]
    rcases le_or_gt t i with h | h
    · rw [v1 t h, if_neg (by omega), if_neg (by omega)]
      omega
    rcases lt_trichotomy t j with h' | rfl | h'
    · have := heq t h h'.le
      rw [v2 t h h', if_neg (by omega), if_pos ⟨h, h'.le⟩]
      omega
    · rw [vj, if_pos rfl, if_pos ⟨h, le_rfl⟩]
      omega
    · rw [v3 t h'.le, if_neg (by omega), if_neg (by omega)]
      omega

end ComparisonTheorems.SliceAlgebra
