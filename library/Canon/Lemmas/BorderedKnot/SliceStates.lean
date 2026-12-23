/-
Combinatorics of the idempotent states of a slice of a bordered knot diagram.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Linarith

/-!
# Idempotent states of a slice

A state of a slice with `m` points is a set `x` of the `m + 1` intervals `0, …, m` between and
beside the points.  For a position `t` the count of the chosen intervals from `t` on determines
the set, two sets are close when these counts interlace, and a weight vector between two close
sets vanishes when it is at least one full turn all along a run of positions that is bounded on
both sides by intervals outside the common part.  The main lemma says that vanishing weight
vectors stay vanishing after a further weight vector is added, so the vanishing ones span an
ideal of the algebra of the slice.

Weights are doubled throughout, so that they are natural numbers.

## Main results

* `BorderedKnot.SliceState.vanishes_iff_generating`: the runs may be taken with all inner
  intervals in the common part.
* `BorderedKnot.SliceState.not_vanishes_zero`: the weight `0` from a state to itself survives.
* `BorderedKnot.SliceState.Vanishes.add_right`, `BorderedKnot.SliceState.Vanishes.add_left`:
  vanishing is inherited by sums.
-/

namespace BorderedKnot.SliceState

/-- The number of elements of `x` that are at least `t`. -/
def countFrom (x : Finset ℕ) (t : ℕ) : ℤ :=
  (x.filter (t ≤ ·)).card

/-- The indicator of `a ∈ x` as an integer. -/
def ind (x : Finset ℕ) (a : ℕ) : ℤ :=
  if a ∈ x then 1 else 0

/-- The counts of `x` and `y` interlace: no element of either has to move by more than one step
to the element of the same rank of the other. -/
def Close (x y : Finset ℕ) : Prop :=
  ∀ a, countFrom x (a + 1) ≤ countFrom y a ∧ countFrom y (a + 1) ≤ countFrom x a

/-- The doubled weight `W` from `x` to `y` vanishes: the states are not close, or `W` is at
least two on all positions of a run `i + 1, …, j` along which the counts of `x` and `y` agree and
whose two bounding intervals `i`, `j` lie outside `x ∩ y`. -/
def Vanishes (m : ℕ) (x y : Finset ℕ) (W : ℕ → ℕ) : Prop :=
  ¬ Close x y ∨ ∃ i j, i < j ∧ j ≤ m ∧ i ∉ x ∩ y ∧ j ∉ x ∩ y ∧
    ∀ t, i < t → t ≤ j → countFrom x t = countFrom y t ∧ 2 ≤ W t

/-- The counts drop by one exactly at the elements of the set. -/
theorem countFrom_eq_succ_add_ind (x : Finset ℕ) (a : ℕ) :
    countFrom x a = countFrom x (a + 1) + ind x a := by
  unfold countFrom ind
  by_cases h : a ∈ x
  · have hs : x.filter (a ≤ ·) = insert a (x.filter (a + 1 ≤ ·)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨ht, hat⟩
        rcases eq_or_lt_of_le hat with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨ht, hlt⟩
      · rintro (rfl | ⟨ht, hat⟩)
        · exact ⟨h, le_rfl⟩
        · exact ⟨ht, by omega⟩
    rw [hs, Finset.card_insert_of_notMem (by simp)]
    simp [h]
  · have hs : x.filter (a ≤ ·) = x.filter (a + 1 ≤ ·) := by
      refine Finset.filter_congr fun t ht => ?_
      have : a ≠ t := fun e => h (e ▸ ht)
      omega
    simp [h, hs]

/-- All elements are counted from `0`. -/
theorem countFrom_zero (x : Finset ℕ) : countFrom x 0 = x.card := by
  simp [countFrom]

/-- Nothing is counted beyond a bound of the set. -/
theorem countFrom_of_bound {x : Finset ℕ} {m t : ℕ} (hx : ∀ a ∈ x, a ≤ m) (ht : m < t) :
    countFrom x t = 0 := by
  have : x.filter (t ≤ ·) = ∅ := by
    ext a; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro ha; have := hx a ha; omega
  simp [countFrom, this]

/-- Closeness is symmetric. -/
theorem Close.symm {x y : Finset ℕ} (h : Close x y) : Close y x :=
  fun a => ⟨(h a).2, (h a).1⟩

/-- A state is close to itself. -/
theorem Close.refl (x : Finset ℕ) : Close x x := fun a => by
  have := countFrom_eq_succ_add_ind x a
  have hi : 0 ≤ ind x a := by unfold ind; split <;> norm_num
  constructor <;> linarith

/-- Vanishing is symmetric in the two states. -/
theorem Vanishes.symm {m : ℕ} {x y : Finset ℕ} {W : ℕ → ℕ} (h : Vanishes m x y W) :
    Vanishes m y x W := by
  rcases h with h | ⟨i, j, hij, hjm, hi, hj, hW⟩
  · exact Or.inl fun hc => h hc.symm
  · exact Or.inr ⟨i, j, hij, hjm, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm],
      fun t ht ht' => ⟨(hW t ht ht').1.symm, (hW t ht ht').2⟩⟩

/-- A state with the weight `0` to itself does not vanish. -/
theorem not_vanishes_zero (m : ℕ) (x : Finset ℕ) : ¬ Vanishes m x x fun _ => 0 := by
  rintro (h | ⟨i, j, hij, -, -, -, h⟩)
  · exact h (Close.refl x)
  · exact absurd (h j hij le_rfl).2 (by norm_num)

/-- Vanishing between close states is witnessed by a run whose inner intervals all lie in both
states. -/
theorem vanishes_iff_generating {m : ℕ} {x y : Finset ℕ} {W : ℕ → ℕ} :
    Vanishes m x y W ↔ ¬ Close x y ∨ ∃ i j, i < j ∧ j ≤ m ∧ i ∉ x ∩ y ∧ j ∉ x ∩ y ∧
      (∀ t, i < t → t < j → t ∈ x ∩ y) ∧
      ∀ t, i < t → t ≤ j → countFrom x t = countFrom y t ∧ 2 ≤ W t := by
  classical
  refine ⟨fun h => h.imp_right ?_, fun h => h.imp_right ?_⟩
  · rintro ⟨i, j, hij, hjm, hi, hj, hW⟩
    have hex : ∃ n, i < n ∧ n ∉ x ∩ y := ⟨j, hij, hj⟩
    obtain ⟨hn, hn'⟩ := Nat.find_spec hex
    have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hij, hj⟩
    exact ⟨i, Nat.find hex, hn, hle.trans hjm, hi, hn', fun t ht ht' =>
      by_contra fun h => Nat.find_min hex ht' ⟨ht, h⟩, fun t ht ht' => hW t ht (ht'.trans hle)⟩
  · rintro ⟨i, j, hij, hjm, hi, hj, -, hW⟩
    exact ⟨i, j, hij, hjm, hi, hj, hW⟩

section AddRight

variable {m : ℕ} {x y z : Finset ℕ} {i j : ℕ}

/-- The difference of the counts of two states at `t`. -/
def gap (x y : Finset ℕ) (t : ℕ) : ℤ :=
  countFrom x t - countFrom y t

/-- The region swept from the run `i + 1, …, j`: the run itself, the positions right of it where
`x` has fewer elements to the right than `y`, and those left of it where it has more. -/
def Swept (x y : Finset ℕ) (i j t : ℕ) : Prop :=
  (i < t ∧ t ≤ j) ∨ (j < t ∧ gap x y t ≤ -1) ∨ (t ≤ i ∧ 1 ≤ gap x y t)

private theorem gap_step (x y : Finset ℕ) (a : ℕ) :
    gap x y a = gap x y (a + 1) + ind x a - ind y a := by
  unfold gap
  linarith [countFrom_eq_succ_add_ind x a, countFrom_eq_succ_add_ind y a]

private theorem ind_mem {x : Finset ℕ} {a : ℕ} (h : a ∈ x) : ind x a = 1 := by simp [ind, h]

private theorem ind_not_mem {x : Finset ℕ} {a : ℕ} (h : a ∉ x) : ind x a = 0 := by simp [ind, h]

private theorem ind_bounds (x : Finset ℕ) (a : ℕ) : 0 ≤ ind x a ∧ ind x a ≤ 1 := by
  unfold ind; split <;> norm_num

private theorem not_swept_zero (hcard : x.card = y.card) :
    ¬ Swept x y i j 0 := by
  have h0 : gap x y 0 = 0 := by simp [gap, countFrom_zero, hcard]
  unfold Swept; omega

private theorem le_of_swept (hx : ∀ a ∈ x, a ≤ m) (hy : ∀ a ∈ y, a ≤ m)
    (hjm : j ≤ m) {t : ℕ} (h : Swept x y i j t) : t ≤ m := by
  by_contra ht
  have h0 : gap x y t = 0 := by
    simp [gap, countFrom_of_bound hx (not_le.1 ht), countFrom_of_bound hy (not_le.1 ht)]
  unfold Swept at h; omega

private theorem swept_succ (hj : j ∉ x ∩ y) (hrun : ∀ t, i < t → t ≤ j → gap x y t = 0)
    {t : ℕ} (hit : i < t) (hx : t ∈ x) (h : Swept x y i j t) : Swept x y i j (t + 1) := by
  by_cases htj : t < j
  · exact Or.inl ⟨by omega, htj⟩
  refine Or.inr (Or.inl ⟨by omega, ?_⟩)
  have hs := gap_step x y t
  rw [ind_mem hx] at hs
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · obtain rfl : t = j := by omega
    have hy : t ∉ y := fun hy => hj (Finset.mem_inter.2 ⟨hx, hy⟩)
    rw [ind_not_mem hy, hrun t hit le_rfl] at hs
    omega
  · have := ind_bounds y t; omega
  · omega

private theorem swept_pred (hi : i ∉ x ∩ y) (hrun : ∀ t, i < t → t ≤ j → gap x y t = 0)
    {t : ℕ} (htj : t + 1 ≤ j) (hx : t ∈ x) (h : Swept x y i j (t + 1)) : Swept x y i j t := by
  by_cases hit : i < t
  · exact Or.inl ⟨hit, by omega⟩
  refine Or.inr (Or.inr ⟨by omega, ?_⟩)
  have hs := gap_step x y t
  rw [ind_mem hx] at hs
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
  · obtain rfl : t = i := by omega
    have hy : t ∉ y := fun hy => hi (Finset.mem_inter.2 ⟨hx, hy⟩)
    rw [ind_not_mem hy, hrun (t + 1) (by omega) htj] at hs
    omega
  · omega
  · have := ind_bounds y t; omega

private theorem right_end (hx : ∀ a ∈ x, a ≤ m) (hy : ∀ a ∈ y, a ≤ m)
    (hjm : j ≤ m) (hj : j ∉ x ∩ y) (hrun : ∀ t, i < t → t ≤ j → gap x y t = 0) (n : ℕ) :
    ∀ t, m - t = n → i < t → Swept x y i j t → gap x z t = 0 →
      ∃ j', t ≤ j' ∧ j' ≤ m ∧ j' ∉ x ∩ z ∧
        ∀ u, t ≤ u → u ≤ j' → Swept x y i j u ∧ gap x z u = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t hn hit hsw hz
    have htm := le_of_swept hx hy hjm hsw
    by_cases hmem : t ∈ x ∩ z
    · obtain ⟨htx, htz⟩ := Finset.mem_inter.1 hmem
      have hsw' := swept_succ hj hrun hit htx hsw
      have hz' : gap x z (t + 1) = 0 := by
        have := gap_step x z t; rw [ind_mem htx, ind_mem htz] at this; omega
      have htm' := le_of_swept hx hy hjm hsw'
      obtain ⟨j', h1, h2, h3, h4⟩ := ih (m - (t + 1)) (by omega) (t + 1) rfl (by omega) hsw' hz'
      refine ⟨j', by omega, h2, h3, fun u hu hu' => ?_⟩
      rcases eq_or_lt_of_le hu with rfl | hu
      · exact ⟨hsw, hz⟩
      · exact h4 u hu hu'
    · exact ⟨t, le_rfl, htm, hmem, fun u hu hu' => le_antisymm hu hu' ▸ ⟨hsw, hz⟩⟩

private theorem left_end (hcard : x.card = y.card) (hi : i ∉ x ∩ y)
    (hrun : ∀ t, i < t → t ≤ j → gap x y t = 0) :
    ∀ t, t ≤ j → Swept x y i j t → gap x z t = 0 →
      ∃ i', i' < t ∧ i' ∉ x ∩ z ∧ ∀ u, i' < u → u ≤ t → Swept x y i j u ∧ gap x z u = 0 := by
  intro t
  induction t with
  | zero => exact fun _ h _ => absurd h (not_swept_zero hcard)
  | succ t ih =>
    intro htj hsw hz
    by_cases hmem : t ∈ x ∩ z
    · obtain ⟨htx, htz⟩ := Finset.mem_inter.1 hmem
      have hsw' := swept_pred hi hrun htj htx hsw
      have hz' : gap x z t = 0 := by
        have := gap_step x z t; rw [ind_mem htx, ind_mem htz] at this; omega
      obtain ⟨i', h1, h2, h3⟩ := ih (by omega) hsw' hz'
      refine ⟨i', by omega, h2, fun u hu hu' => ?_⟩
      rcases eq_or_lt_of_le hu' with rfl | hu'
      · exact ⟨hsw, hz⟩
      · exact h3 u hu (by omega)
    · exact ⟨t, by omega, hmem, fun u hu hu' =>
        (show u = t + 1 by omega) ▸ ⟨hsw, hz⟩⟩

private theorem close_gap_pos {t : ℕ} (hc : Close x z) (h : 1 ≤ gap x z t) :
    t ∈ x ∧ gap x z t = 1 := by
  have h1 := (hc t).1
  have hs := countFrom_eq_succ_add_ind x t
  have hb := ind_bounds x t
  unfold gap at h ⊢
  refine ⟨?_, by omega⟩
  by_contra hn
  rw [ind_not_mem hn] at hs
  omega

private theorem close_gap_neg {t : ℕ} (hc : Close x z) (h : gap x z (t + 1) ≤ -1) :
    t ∈ x ∧ gap x z (t + 1) = -1 := by
  have h1 := (hc t).2
  have hs := countFrom_eq_succ_add_ind x t
  have hb := ind_bounds x t
  unfold gap at h ⊢
  refine ⟨?_, by omega⟩
  by_contra hn
  rw [ind_not_mem hn] at hs
  omega

private theorem right_jump (hx : ∀ a ∈ x, a ≤ m) (hy : ∀ a ∈ y, a ≤ m)
    (hjm : j ≤ m) (hj : j ∉ x ∩ y) (hrun : ∀ t, i < t → t ≤ j → gap x y t = 0)
    (hc : Close x z) (n : ℕ) :
    ∀ t, m - t = n → i < t → Swept x y i j t → 1 ≤ gap x z t →
      ∃ i' j', i' < j' ∧ j' ≤ m ∧ i' ∉ x ∩ z ∧ j' ∉ x ∩ z ∧
        ∀ u, i' < u → u ≤ j' → Swept x y i j u ∧ gap x z u = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t hn hit hsw hz
    obtain ⟨htx, hz1⟩ := close_gap_pos hc hz
    have hsw' := swept_succ hj hrun hit htx hsw
    have htm := le_of_swept hx hy hjm hsw'
    have hs := gap_step x z t
    rw [ind_mem htx, hz1] at hs
    by_cases htz : t ∈ z
    · rw [ind_mem htz] at hs
      exact ih (m - (t + 1)) (by omega) (t + 1) rfl (by omega) hsw' (by omega)
    · rw [ind_not_mem htz] at hs
      obtain ⟨j', h1, h2, h3, h4⟩ :=
        right_end (z := z) hx hy hjm hj hrun _ (t + 1) rfl (by omega) hsw' (by omega)
      exact ⟨t, j', by omega, h2, fun h => htz (Finset.mem_inter.1 h).2, h3,
        fun u hu hu' => h4 u (by omega) hu'⟩

private theorem left_jump (hcard : x.card = y.card) (hjm : j ≤ m) (hi : i ∉ x ∩ y)
    (hrun : ∀ t, i < t → t ≤ j → gap x y t = 0) (hc : Close x z) :
    ∀ t, t ≤ j → Swept x y i j t → gap x z t ≤ -1 →
      ∃ i' j', i' < j' ∧ j' ≤ m ∧ i' ∉ x ∩ z ∧ j' ∉ x ∩ z ∧
        ∀ u, i' < u → u ≤ j' → Swept x y i j u ∧ gap x z u = 0 := by
  intro t
  induction t with
  | zero => exact fun _ h _ => absurd h (not_swept_zero hcard)
  | succ t ih =>
    intro htj hsw hz
    obtain ⟨htx, hz1⟩ := close_gap_neg hc hz
    have hsw' := swept_pred hi hrun htj htx hsw
    have hs := gap_step x z t
    rw [ind_mem htx, hz1] at hs
    by_cases htz : t ∈ z
    · rw [ind_mem htz] at hs
      exact ih (by omega) hsw' (by omega)
    · rw [ind_not_mem htz] at hs
      obtain ⟨i', h1, h2, h3⟩ :=
        left_end (z := z) hcard hi hrun t (by omega) hsw' (by omega)
      exact ⟨i', t, h1, by omega, h2, fun h => htz (Finset.mem_inter.1 h).2, h3⟩

private theorem vanishes_of_runs {W W' : ℕ → ℕ}
    (hW : ∀ t, |countFrom x t - countFrom y t| ≤ W t)
    (hW' : ∀ t, |countFrom y t - countFrom z t| ≤ W' t)
    (hV : ∀ t, i < t → t ≤ j → 2 ≤ W t)
    {i' j' : ℕ} (h1 : i' < j') (h2 : j' ≤ m) (h3 : i' ∉ x ∩ z) (h4 : j' ∉ x ∩ z)
    (h5 : ∀ u, i' < u → u ≤ j' → Swept x y i j u ∧ gap x z u = 0) :
    Vanishes m x z fun t => W t + W' t := by
  refine Or.inr ⟨i', j', h1, h2, h3, h4, fun u hu hu' => ?_⟩
  obtain ⟨hsw, hz⟩ := h5 u hu hu'
  have e1 := abs_le.1 (hW u)
  have e2 := abs_le.1 (hW' u)
  unfold gap at hz
  refine ⟨by omega, ?_⟩
  change 2 ≤ W u + W' u
  rcases hsw with ⟨hs, hs'⟩ | ⟨_, hs⟩ | ⟨_, hs⟩
  · have := hV u hs hs'; omega
  all_goals (unfold gap at hs; omega)

/-- If the count of `x` from `a + 1` exceeds that of `y` from `a` for some `a`, then the sum of a
weight vector from `x` to `y` and one from `y` to any third state vanishes. -/
private theorem vanishes_of_far {W W' : ℕ → ℕ} (hx : ∀ a ∈ x, a ≤ m) (hy : ∀ a ∈ y, a ≤ m)
    (hcard : x.card = y.card) (hW : ∀ t, |countFrom x t - countFrom y t| ≤ W t)
    (hW' : ∀ t, |countFrom y t - countFrom z t| ≤ W' t)
    (hfar : ∃ a, countFrom y a < countFrom x (a + 1)) :
    Vanishes m x z fun t => W t + W' t := by
  classical
  by_cases hc : Close x z
  swap
  · exact Or.inl hc
  obtain ⟨a, ha, hmin⟩ : ∃ a, countFrom y a < countFrom x (a + 1) ∧
      ∀ b < a, ¬ countFrom y b < countFrom x (b + 1) :=
    ⟨Nat.find hfar, Nat.find_spec hfar, fun b hb => Nat.find_min hfar hb⟩
  have sx := countFrom_eq_succ_add_ind x a
  have bx := ind_bounds x a
  have hs : Swept x y a a a := Or.inr (Or.inr ⟨le_rfl, by unfold gap; omega⟩)
  have ham : a ≤ m := by
    by_contra h
    have hx0 := countFrom_of_bound hx (show m < a + 1 by omega)
    have hy0 := countFrom_of_bound hy (show m < a by omega)
    omega
  have hax : a ∉ x := by
    intro hax
    rcases a with _ | b
    · rw [ind_mem hax] at sx
      simp only [countFrom_zero] at sx ha
      omega
    · have sy := countFrom_eq_succ_add_ind y b
      have byb := ind_bounds y b
      rw [ind_mem hax] at sx
      exact hmin b (Nat.lt_succ_self b) (by omega)
  have hax2 : ∀ s : Finset ℕ, a ∉ x ∩ s := fun s h => hax (Finset.mem_inter.1 h).1
  have hle : gap x z a ≤ 0 := by
    by_contra h
    exact hax (close_gap_pos hc (t := a) (by omega)).1
  have hrun : ∀ t, a < t → t ≤ a → gap x y t = 0 := fun t h h' => absurd h' (not_le.2 h)
  have hV : ∀ t, a < t → t ≤ a → 2 ≤ W t := fun t h h' => absurd h' (not_le.2 h)
  rcases lt_or_eq_of_le hle with hneg | hzero
  · obtain ⟨i', j', h1, h2, h3, h4, h5⟩ :=
      left_jump hcard ham (hax2 y) hrun hc a le_rfl hs (by omega)
    exact vanishes_of_runs hW hW' hV h1 h2 h3 h4 h5
  · obtain ⟨i', h1, h2, h3⟩ := left_end (z := z) hcard (hax2 y) hrun a le_rfl hs hzero
    exact vanishes_of_runs hW hW' hV h1 ham h2 (hax2 z) h3

/-- If the count of `y` from `a + 1` exceeds that of `x` from `a` for some `a`, then the sum of a
weight vector from `x` to `y` and one from `y` to any third state vanishes. -/
private theorem vanishes_of_far' {W W' : ℕ → ℕ} (hx : ∀ a ∈ x, a ≤ m) (hy : ∀ a ∈ y, a ≤ m)
    (hW : ∀ t, |countFrom x t - countFrom y t| ≤ W t)
    (hW' : ∀ t, |countFrom y t - countFrom z t| ≤ W' t)
    (hc : Close x z) (hfar : ∃ a, countFrom x a < countFrom y (a + 1)) :
    Vanishes m x z fun t => W t + W' t := by
  classical
  have hbound : ∀ a, countFrom x a < countFrom y (a + 1) → a < m := by
    intro a h
    by_contra h'
    have := countFrom_of_bound hy (show m < a + 1 by omega)
    have : (0 : ℤ) ≤ countFrom x a := by simp [countFrom]
    omega
  obtain ⟨a, ha, hmax⟩ : ∃ a, countFrom x a < countFrom y (a + 1) ∧
      ¬ countFrom x (a + 1) < countFrom y (a + 1 + 1) := by
    by_contra h
    push Not at h
    obtain ⟨b, hb⟩ := hfar
    have hall : ∀ n, countFrom x (b + n) < countFrom y (b + n + 1) := fun n => by
      induction n with
      | zero => exact hb
      | succ n ih => exact h _ ih
    have := hbound _ (hall m)
    omega
  have ham := hbound a ha
  have sx := countFrom_eq_succ_add_ind x a
  have bx := ind_bounds x a
  have hs : Swept x y a a (a + 1) :=
    Or.inr (Or.inl ⟨Nat.lt_succ_self a, by unfold gap; omega⟩)
  have hax : a ∉ x := by
    intro hax
    have sy := countFrom_eq_succ_add_ind y (a + 1)
    have byb := ind_bounds y (a + 1)
    rw [ind_mem hax] at sx
    omega
  have hax2 : ∀ s : Finset ℕ, a ∉ x ∩ s := fun s h => hax (Finset.mem_inter.1 h).1
  have hge : 0 ≤ gap x z (a + 1) := by
    by_contra h
    exact hax (close_gap_neg hc (t := a) (by omega)).1
  have hrun : ∀ t, a < t → t ≤ a → gap x y t = 0 := fun t h h' => absurd h' (not_le.2 h)
  have hV : ∀ t, a < t → t ≤ a → 2 ≤ W t := fun t h h' => absurd h' (not_le.2 h)
  rcases lt_or_eq_of_le hge with hpos | hzero
  · obtain ⟨i', j', h1, h2, h3, h4, h5⟩ :=
      right_jump hx hy ham.le (hax2 y) hrun hc _ (a + 1) rfl (Nat.lt_succ_self a) hs (by omega)
    exact vanishes_of_runs hW hW' hV h1 h2 h3 h4 h5
  · obtain ⟨j', h1, h2, h3, h4⟩ :=
      right_end (z := z) hx hy ham.le (hax2 y) hrun _ (a + 1) rfl (Nat.lt_succ_self a) hs
        hzero.symm
    exact vanishes_of_runs hW hW' hV h1 h2 (hax2 z) h3 h4

/-- A vanishing weight vector stays vanishing after adding a weight vector from its target to a
third state. -/
theorem Vanishes.add_right {W W' : ℕ → ℕ} (hx : ∀ a ∈ x, a ≤ m) (hy : ∀ a ∈ y, a ≤ m)
    (hxy : x.card = y.card) (hW : ∀ t, |countFrom x t - countFrom y t| ≤ W t)
    (hW' : ∀ t, |countFrom y t - countFrom z t| ≤ W' t) (h : Vanishes m x y W) :
    Vanishes m x z fun t => W t + W' t := by
  rcases h with hfar | ⟨i, j, hij, hjm, hi, hj, hV⟩
  · obtain ⟨a, ha⟩ := not_forall.1 hfar
    by_cases hxa : countFrom x (a + 1) ≤ countFrom y a
    · have hya : countFrom x a < countFrom y (a + 1) := not_le.1 fun h => ha ⟨hxa, h⟩
      by_cases hc : Close x z
      swap
      · exact Or.inl hc
      exact vanishes_of_far' hx hy hW hW' hc ⟨a, hya⟩
    · exact vanishes_of_far hx hy hxy hW hW' ⟨a, not_le.1 hxa⟩
  by_cases hc : Close x z
  swap
  · exact Or.inl hc
  have hrun : ∀ t, i < t → t ≤ j → gap x y t = 0 := fun t ht ht' => by
    simp [gap, (hV t ht ht').1]
  have hV' : ∀ t, i < t → t ≤ j → 2 ≤ W t := fun t ht ht' => (hV t ht ht').2
  have hstart : Swept x y i j (i + 1) := Or.inl ⟨by omega, hij⟩
  rcases lt_trichotomy (gap x z (i + 1)) 0 with hneg | hzero | hpos
  · obtain ⟨i', j', h1, h2, h3, h4, h5⟩ :=
      left_jump hxy hjm hi hrun hc (i + 1) hij hstart (by omega)
    exact vanishes_of_runs hW hW' hV' h1 h2 h3 h4 h5
  · obtain ⟨i', h1, h2, h3⟩ := left_end (z := z) hxy hi hrun (i + 1) hij hstart hzero
    obtain ⟨j', h4, h5, h6, h7⟩ :=
      right_end (z := z) hx hy hjm hj hrun _ (i + 1) rfl (by omega) hstart hzero
    refine vanishes_of_runs hW hW' hV' (by omega) h5 h2 h6 fun u hu hu' => ?_
    by_cases hu'' : u ≤ i + 1
    · exact h3 u hu hu''
    · exact h7 u (by omega) hu'
  · obtain ⟨i', j', h1, h2, h3, h4, h5⟩ :=
      right_jump hx hy hjm hj hrun hc _ (i + 1) rfl (by omega) hstart (by omega)
    exact vanishes_of_runs hW hW' hV' h1 h2 h3 h4 h5

/-- A vanishing weight vector stays vanishing after adding a weight vector into its source. -/
theorem Vanishes.add_left {W W' : ℕ → ℕ} (hy : ∀ a ∈ y, a ≤ m) (hz : ∀ a ∈ z, a ≤ m)
    (hyz : y.card = z.card)
    (hW : ∀ t, |countFrom x t - countFrom y t| ≤ W t)
    (hW' : ∀ t, |countFrom y t - countFrom z t| ≤ W' t) (h : Vanishes m y z W') :
    Vanishes m x z fun t => W t + W' t := by
  have := h.symm.add_right (W' := W) hz hy hyz.symm
    (fun t => abs_sub_comm (countFrom y t) (countFrom z t) ▸ hW' t)
    (fun t => abs_sub_comm (countFrom x t) (countFrom y t) ▸ hW t)
  simpa only [add_comm] using this.symm

end AddRight

end BorderedKnot.SliceState
