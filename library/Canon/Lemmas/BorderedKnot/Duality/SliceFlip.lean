/-
Moving one count of a slice state.
-/
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Moving one count of a slice state

Two states of a slice whose counts agree except at one position `i` differ by moving an occupied
interval across the point `i`.  A weight vector from one of them to a third state can often be
carried over to the other by changing its value at `i`; here are the cases needed for the
acyclicity of the Koszul complex of two slice algebras with complementary states.

## Main results

* `BorderedKnot.SliceState.Admits.down`: one unit less at `i`.
* `BorderedKnot.SliceState.Admits.up`: from one unit to two.
* `BorderedKnot.SliceState.Admits.move`: small weights on both sides of the moved interval.
* `BorderedKnot.SliceState.Admits.raise_or_raise`: of two complementary sides one can be raised.
-/

namespace BorderedKnot.SliceState

variable {m i : ℕ} {u u' x y : Finset ℕ} {W W' : ℕ → ℕ}

/-- The doubled weight `W` from `u` to `y` is the weight of a pure element of the slice. -/
structure Admits (m : ℕ) (u y : Finset ℕ) (W : ℕ → ℕ) : Prop where
  min_le : ∀ t, |countFrom u t - countFrom y t| ≤ W t
  parity : ∀ t, Even ((W t : ℤ) - (countFrom u t - countFrom y t))
  not_vanishes : ¬ Vanishes m u y W

/-- The states of a weight that survives are close. -/
theorem Admits.close (h : Admits m u y W) : Close u y :=
  not_not.1 fun hc => h.not_vanishes (Or.inl hc)

/-- A surviving weight is symmetric in the two states. -/
theorem Admits.symm (h : Admits m u y W) : Admits m y u W where
  min_le t := by rw [abs_sub_comm]; exact h.min_le t
  parity t := by
    have e := h.parity t
    rw [Int.even_iff] at e ⊢
    omega
  not_vanishes hv := h.not_vanishes hv.symm

/-- An indicator is zero or one. -/
theorem ind_le_one (x : Finset ℕ) (a : ℕ) : 0 ≤ ind x a ∧ ind x a ≤ 1 := by
  unfold ind; split <;> norm_num

/-- Membership read from the indicator. -/
theorem ind_eq_one {x : Finset ℕ} {a : ℕ} : ind x a = 1 ↔ a ∈ x := by
  unfold ind; split <;> simp_all

/-- The count from the predecessor of a positive position. -/
theorem countFrom_pred (x : Finset ℕ) (hi : 1 ≤ i) :
    countFrom x (i - 1) = countFrom x i + ind x (i - 1) := by
  conv_lhs => rw [countFrom_eq_succ_add_ind, Nat.sub_add_cancel hi]

/-- Membership in an intersection read from the indicators. -/
theorem mem_inter_iff_ind {a : ℕ} : a ∈ u ∩ y ↔ ind u a = 1 ∧ ind y a = 1 := by
  rw [Finset.mem_inter, ind_eq_one, ind_eq_one]

/-- The indicators away from the two intervals at `i` agree when the counts away from `i` do. -/
theorem ind_congr_of_agree (hag : ∀ t, t ≠ i → countFrom u' t = countFrom u t) {a : ℕ}
    (ha : a ≠ i) (ha' : a + 1 ≠ i) : ind u' a = ind u a := by
  have h1 := countFrom_eq_succ_add_ind u a
  have h2 := countFrom_eq_succ_add_ind u' a
  rw [hag a ha, hag (a + 1) ha'] at h2
  omega

/-- Changing the count at `i` changes it by at most one. -/
theorem abs_countFrom_sub_le_of_agree (hag : ∀ t, t ≠ i → countFrom u' t = countFrom u t)
    (t : ℕ) : |countFrom u t - countFrom u' t| ≤ (Pi.single i 1 : ℕ → ℕ) t := by
  rcases eq_or_ne t i with rfl | ht
  · have h1 := countFrom_eq_succ_add_ind u t
    have h2 := countFrom_eq_succ_add_ind u' t
    have := ind_le_one u t
    have := ind_le_one u' t
    rw [hag (t + 1) (by omega)] at h2
    simp only [Pi.single_eq_same, Nat.cast_one, abs_le]
    omega
  · simp [hag t ht, Pi.single_eq_of_ne ht]

/-- A count one above that of a close state has an occupied interval on either side. -/
theorem Close.ind_of_gap_eq_one (hc : Close u y) (hi : 1 ≤ i)
    (h : countFrom u i = countFrom y i + 1) : ind u i = 1 ∧ ind y (i - 1) = 1 := by
  have h1 := countFrom_eq_succ_add_ind u i
  have h2 := (hc i).1
  have h3 := (hc (i - 1)).1
  have h4 := countFrom_pred y hi
  rw [Nat.sub_add_cancel hi] at h3
  have := ind_le_one u i
  have := ind_le_one y (i - 1)
  omega

/-- The gap of two close states is at most one. -/
theorem Close.abs_gap_le (hc : Close u y) (t : ℕ) : |countFrom u t - countFrom y t| ≤ 1 := by
  have h1 := countFrom_eq_succ_add_ind u t
  have h2 := countFrom_eq_succ_add_ind y t
  have := ind_le_one u t
  have := ind_le_one y t
  have := (hc t).1
  have := (hc t).2
  rw [abs_le]
  omega

/-- A state with the count at `i` moved onto that of a close state is close to it. -/
theorem Close.move (hc : Close u y) (hag : ∀ t, t ≠ i → countFrom u' t = countFrom u t)
    (h0 : countFrom u' i = countFrom y i) : Close u' y := by
  intro a
  have h2 := countFrom_eq_succ_add_ind y a
  have h2' := countFrom_eq_succ_add_ind u' a
  have := ind_le_one y a
  have := ind_le_one u' a
  rcases eq_or_ne a i with rfl | ha
  · omega
  rcases eq_or_ne (a + 1) i with rfl | ha'
  · omega
  rw [hag a ha, hag (a + 1) ha']
  exact hc a

/-- With both intervals at `i` free the count at `i` is that of every close state. -/
theorem Close.gap_eq_zero_of_free (hc : Close u y) (hi : 1 ≤ i) (h1 : ind u i = 0)
    (h2 : ind u (i - 1) = 0) : countFrom u i = countFrom y i := by
  have h := abs_le.1 (hc.abs_gap_le i)
  rcases lt_trichotomy (countFrom u i) (countFrom y i) with hl | he | hg
  · have := (hc.symm.ind_of_gap_eq_one hi (by omega)).2
    omega
  · exact he
  · have := (hc.ind_of_gap_eq_one hi (by omega)).1
    omega

/-- A weight two or more at `i` needs an occupied interval next to `i`. -/
theorem Admits.lt_two_of_free (h : Admits m u y W) (hi : 1 ≤ i) (him : i ≤ m)
    (h1 : ind u i = 0) (h2 : ind u (i - 1) = 0) : W i < 2 := by
  by_contra hW
  have hgap := h.close.gap_eq_zero_of_free hi h1 h2
  refine h.not_vanishes (Or.inr ⟨i - 1, i, by omega, him, ?_, ?_, fun t ht ht' => ?_⟩)
  · rw [mem_inter_iff_ind]; omega
  · rw [mem_inter_iff_ind]; omega
  · obtain rfl : t = i := by omega
    exact ⟨hgap, by omega⟩

/-- A weight that is already two or more at `i`, or sits over a gap, may be changed there. -/
theorem Admits.change (h : Admits m u y W) (hoff : ∀ t, t ≠ i → W' t = W t)
    (hmin : |countFrom u i - countFrom y i| ≤ W' i)
    (hpar : Even ((W' i : ℤ) - (countFrom u i - countFrom y i)))
    (hsat : countFrom u i ≠ countFrom y i ∨ (2 ≤ W' i → 2 ≤ W i)) : Admits m u y W' := by
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · rcases eq_or_ne t i with rfl | ht
    · exact hmin
    · rw [hoff t ht]; exact h.min_le t
  · rcases eq_or_ne t i with rfl | ht
    · exact hpar
    · rw [hoff t ht]; exact h.parity t
  · rintro (hc | ⟨l, j, hlj, hjm, hl, hj, hrun⟩)
    · exact hc h.close
    refine h.not_vanishes (Or.inr ⟨l, j, hlj, hjm, hl, hj, fun t ht ht' => ?_⟩)
    obtain ⟨hg, hw⟩ := hrun t ht ht'
    refine ⟨hg, ?_⟩
    rcases eq_or_ne t i with rfl | hti
    · exact hsat.resolve_left (fun h => h hg) hw
    · rwa [← hoff t hti]

/-- One unit less at `i`, with the count there moved. -/
theorem Admits.down (h : Admits m u y W) (hag : ∀ t, t ≠ i → countFrom u' t = countFrom u t)
    (hu : ∀ a ∈ u', a ≤ m) (hy : ∀ a ∈ y, a ≤ m) (hcard : u'.card = y.card)
    (hoff : ∀ t, t ≠ i → W' t = W t) (hWi : W' i + 1 = W i)
    (hmin : |countFrom u' i - countFrom y i| ≤ W' i)
    (hpar : Even ((W' i : ℤ) - (countFrom u' i - countFrom y i))) : Admits m u' y W' := by
  have hmin' : ∀ t, |countFrom u' t - countFrom y t| ≤ W' t := fun t => by
    rcases eq_or_ne t i with rfl | ht
    · exact hmin
    · rw [hag t ht, hoff t ht]; exact h.min_le t
  refine ⟨hmin', fun t => ?_, fun hv => h.not_vanishes ?_⟩
  · rcases eq_or_ne t i with rfl | ht
    · exact hpar
    · rw [hag t ht, hoff t ht]; exact h.parity t
  · have := hv.add_left (x := u) hu hy hcard (abs_countFrom_sub_le_of_agree hag) hmin'
    rwa [show (fun t => (Pi.single i 1 : ℕ → ℕ) t + W' t) = W from funext fun t => by
      rcases eq_or_ne t i with rfl | ht
      · simp [← hWi, add_comm]
      · simp [hoff t ht, ht]] at this

/-- Where the count is moved onto that of `y`, the weight one becomes two. -/
theorem Admits.up (h : Admits m u y W) (hi : 1 ≤ i) (hag : ∀ t, t ≠ i → countFrom u' t = countFrom u t)
    (h0 : countFrom u' i = countFrom y i) (hne : countFrom u i ≠ countFrom y i)
    (hoff : ∀ t, t ≠ i → W' t = W t) (hW' : W' i = 2) : Admits m u' y W' := by
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · rcases eq_or_ne t i with rfl | ht
    · simp [h0, hW']
    · rw [hag t ht, hoff t ht]; exact h.min_le t
  · rcases eq_or_ne t i with rfl | ht
    · simp [h0, hW']
    · rw [hag t ht, hoff t ht]; exact h.parity t
  rintro (hc | ⟨l, j, hlj, hjm, hl, hj, hrun⟩)
  · exact hc (h.close.move hag h0)
  have hold : ∀ t, l < t → t ≤ j → t ≠ i → countFrom u t = countFrom y t ∧ 2 ≤ W t :=
    fun t ht ht' hti => by
      obtain ⟨a, b⟩ := hrun t ht ht'
      exact ⟨hag t hti ▸ a, hoff t hti ▸ b⟩
  -- an interval next to `i` that bounds a run lies outside `u ∩ y`
  have hpred : countFrom u (i - 1) = countFrom y (i - 1) → i - 1 ∉ u ∩ y := fun e hm => by
    rw [mem_inter_iff_ind] at hm
    rw [countFrom_pred u hi, countFrom_pred y hi] at e
    omega
  have hsucc : countFrom u (i + 1) = countFrom y (i + 1) → i ∉ u ∩ y := fun e hm => by
    rw [mem_inter_iff_ind] at hm
    have := countFrom_eq_succ_add_ind u i
    have := countFrom_eq_succ_add_ind y i
    omega
  have hoth : ∀ {a}, a ∉ u' ∩ y → a ≠ i → a + 1 ≠ i → a ∉ u ∩ y := fun ha ha1 ha2 => by
    rw [mem_inter_iff_ind] at ha ⊢
    rwa [← ind_congr_of_agree hag ha1 ha2]
  rcases lt_or_ge (l + 1) i with hl' | hl'
  · rcases lt_or_ge j i with hj' | hj'
    · -- left of `i`
      refine h.not_vanishes (Or.inr ⟨l, j, hlj, hjm, hoth hl (by omega) (by omega), ?_,
        fun t ht ht' => hold t ht ht' (by omega)⟩)
      rcases eq_or_ne (j + 1) i with rfl | hj''
      · exact hpred (by simpa using (hold j hlj le_rfl (by omega)).1)
      · exact hoth hj (by omega) hj''
    · -- a run over `i` is cut before it
      exact h.not_vanishes (Or.inr ⟨l, i - 1, by omega, by omega, hoth hl (by omega) (by omega),
        hpred (hold (i - 1) (by omega) (by omega) (by omega)).1,
        fun t ht ht' => hold t ht (by omega) (by omega)⟩)
  rcases lt_or_ge i j with hj' | hj'
  · -- right of `i`, or cut after it
    refine h.not_vanishes (Or.inr ⟨max l i, j, by omega, hjm, ?_, hoth hj (by omega) (by omega),
      fun t ht ht' => hold t (by omega) ht' (by omega)⟩)
    rcases le_or_gt l i with hli | hli
    · rw [max_eq_right hli]
      exact hsucc (hold (i + 1) (by omega) (by omega) (by omega)).1
    · rw [max_eq_left hli.le]
      exact hoth hl (by omega) (by omega)
  -- the single position `i`
  obtain rfl : j = i := by omega
  obtain rfl : l = j - 1 := by omega
  have hg := abs_le.1 (h.close.abs_gap_le j)
  rw [mem_inter_iff_ind] at hl hj
  have h1 := countFrom_eq_succ_add_ind u' j
  have h2 := countFrom_eq_succ_add_ind u j
  have h3 := countFrom_pred u' hi
  have h4 := countFrom_pred u hi
  rw [hag (j + 1) (by omega)] at h1
  rw [hag (j - 1) (by omega)] at h3
  have := ind_le_one u (j - 1)
  have := ind_le_one u' (j - 1)
  have := ind_le_one u j
  have := ind_le_one u' j
  rcases lt_trichotomy (countFrom u j) (countFrom y j) with hlt | he | hgt
  · have := (h.close.symm.ind_of_gap_eq_one hi (by omega)).1
    omega
  · exact hne he
  · have := (h.close.ind_of_gap_eq_one hi (by omega)).2
    omega

/-- Weights below two at `i`: the moved count keeps a surviving weight when no run can start at
the moved interval. -/
theorem Admits.move (h : Admits m u y W) (hag : ∀ t, t ≠ i → countFrom u' t = countFrom u t)
    (hc : Close u' y) (hoff : ∀ t, t ≠ i → W' t = W t) (hW' : W' i < 2)
    (hmin : |countFrom u' i - countFrom y i| ≤ W' i)
    (hpar : Even ((W' i : ℤ) - (countFrom u' i - countFrom y i)))
    (hl : i - 1 = 0 ∨ W (i - 1) < 2 ∨ countFrom u (i - 1) ≠ countFrom y (i - 1) ∨
      (i - 1 ∈ u ∩ y → i - 1 ∈ u' ∩ y))
    (hr : m ≤ i ∨ W (i + 1) < 2 ∨ countFrom u (i + 1) ≠ countFrom y (i + 1) ∨
      (i ∈ u ∩ y → i ∈ u' ∩ y)) : Admits m u' y W' := by
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · rcases eq_or_ne t i with rfl | ht
    · exact hmin
    · rw [hag t ht, hoff t ht]; exact h.min_le t
  · rcases eq_or_ne t i with rfl | ht
    · exact hpar
    · rw [hag t ht, hoff t ht]; exact h.parity t
  rintro (hc' | ⟨l, j, hlj, hjm, hl', hj', hrun⟩)
  · exact hc' hc
  have hout : ∀ t, l < t → t ≤ j → t ≠ i := fun t ht ht' e => by
    subst e
    exact absurd (hrun t ht ht').2 (by omega)
  have hold : ∀ t, l < t → t ≤ j → countFrom u t = countFrom y t ∧ 2 ≤ W t := fun t ht ht' =>
    ⟨hag t (hout t ht ht') ▸ (hrun t ht ht').1, hoff t (hout t ht ht') ▸ (hrun t ht ht').2⟩
  have hoth : ∀ {a}, a ∉ u' ∩ y → a ≠ i → a + 1 ≠ i → a ∉ u ∩ y := fun ha ha1 ha2 => by
    rw [mem_inter_iff_ind] at ha ⊢
    rwa [← ind_congr_of_agree hag ha1 ha2]
  refine h.not_vanishes (Or.inr ⟨l, j, hlj, hjm, ?_, ?_, hold⟩)
  · rcases eq_or_ne l i with rfl | hli
    · obtain ⟨hg, hw⟩ := hold (l + 1) (by omega) hlj
      intro hm
      rcases hr with hr | hr | hr | hr
      exacts [by omega, by omega, hr hg, hl' (hr hm)]
    · exact hoth hl' hli fun e => hout (l + 1) (by omega) hlj e
  · rcases eq_or_ne (j + 1) i with rfl | hji
    · obtain ⟨hg, hw⟩ := hold j hlj le_rfl
      intro hm
      rw [Nat.add_sub_cancel] at hl
      rcases hl with hl | hl | hl | hl
      exacts [by omega, by omega, hl hg, hj' (hl hm)]
    · exact hoth hj' (hout j hlj le_rfl) hji

/-- Of the sides of two complementary states one survives raising a weight zero at `i` to two,
if to the left of `i` the weights are small and the gaps are ordered. -/
theorem Admits.raise_or_raise {V V' : ℕ → ℕ} {v : Finset ℕ} (h : Admits m u y W)
    (h' : Admits m x v V) (hi : 1 ≤ i) (hind : ind v (i - 1) + ind u (i - 1) = 1)
    (hgu : countFrom u i = countFrom y i) (hgv : countFrom x i = countFrom v i)
    (hoff : ∀ t, t ≠ i → W' t = W t) (hoff' : ∀ t, t ≠ i → V' t = V t) (hW' : W' i = 2)
    (hV' : V' i = 2)
    (hleft : i - 1 = 0 ∨ (W (i - 1) < 2 ∧ V (i - 1) < 2))
    (hgaps : countFrom u (i - 1) - countFrom y (i - 1) ≤
        countFrom x (i - 1) - countFrom v (i - 1) ∧
      |countFrom u (i - 1) - countFrom y (i - 1)| +
        |countFrom x (i - 1) - countFrom v (i - 1)| ≤ 1) :
    Admits m u y W' ∨ Admits m x v V' := by
  by_contra hno
  rw [not_or] at hno
  have key : ∀ {u y : Finset ℕ} {W W' : ℕ → ℕ}, Admits m u y W →
      countFrom u i = countFrom y i → (∀ t, t ≠ i → W' t = W t) → W' i = 2 →
      (i - 1 = 0 ∨ W (i - 1) < 2) → ¬ Admits m u y W' → i - 1 ∉ u ∩ y := by
    intro u y W W' h hg hoff hW' hleft hno hm
    refine hno ⟨fun t => ?_, fun t => ?_, ?_⟩
    · rcases eq_or_ne t i with rfl | ht
      · simp [hg, hW']
      · rw [hoff t ht]; exact h.min_le t
    · rcases eq_or_ne t i with rfl | ht
      · simp [hg, hW']
      · rw [hoff t ht]; exact h.parity t
    rintro (hc | ⟨l, j, hlj, hjm, hl, hj, hrun⟩)
    · exact hc h.close
    have hli : l ≠ i - 1 := fun e => hl (e ▸ hm)
    by_cases hcov : l < i ∧ i ≤ j
    · rcases hleft with hz | hw
      · omega
      · obtain ⟨-, hw'⟩ := hrun (i - 1) (by omega) (by omega)
        rw [hoff (i - 1) (by omega)] at hw'
        omega
    · refine h.not_vanishes (Or.inr ⟨l, j, hlj, hjm, hl, hj, fun t ht ht' => ?_⟩)
      exact ⟨(hrun t ht ht').1, hoff t (fun e => hcov ⟨e ▸ ht, e ▸ ht'⟩) ▸ (hrun t ht ht').2⟩
  have ha := key h hgu hoff hW' (hleft.imp_right (·.1)) hno.1
  have hb := key h' hgv hoff' hV' (hleft.imp_right (·.2)) hno.2
  rw [mem_inter_iff_ind] at ha hb
  rw [countFrom_pred u hi, countFrom_pred y hi, countFrom_pred x hi, countFrom_pred v hi] at hgaps
  have := ind_le_one u (i - 1)
  have := ind_le_one y (i - 1)
  have := ind_le_one x (i - 1)
  have := ind_le_one v (i - 1)
  obtain ⟨hle, habs⟩ := hgaps
  rcases abs_cases (countFrom u i + ind u (i - 1) - (countFrom y i + ind y (i - 1))) with
    ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases abs_cases (countFrom x i + ind x (i - 1) - (countFrom v i + ind v (i - 1))) with
      ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega

/-- The complement has the complementary counts. -/
theorem countFrom_sdiff (hu : ∀ a ∈ u, a ≤ m) {t : ℕ} (ht : t ≤ m + 1) :
    countFrom (Finset.range (m + 1) \ u) t + countFrom u t = m + 1 - t := by
  have hsub : u ⊆ Finset.range (m + 1) := fun a ha => Finset.mem_range.2 (by
    have := hu a ha; omega)
  unfold countFrom
  rw [← Nat.cast_add, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter Finset.sdiff_disjoint), ← Finset.filter_union,
    Finset.sdiff_union_of_subset hsub,
    show (Finset.range (m + 1)).filter (t ≤ ·) = Finset.Ico t (m + 1) by
      ext a; simp [and_comm], Nat.card_Ico]
  omega

/-- The indicators of a complement. -/
theorem ind_sdiff {a : ℕ} (ha : a ≤ m) :
    ind (Finset.range (m + 1) \ u) a + ind u a = 1 := by
  unfold ind
  by_cases h : a ∈ u <;> simp [h, Nat.lt_succ_iff.2 ha]

/-- A count may be moved across an occupied interval with a free one beside it. -/
theorem exists_moved (hi : 1 ≤ i) (him : i ≤ m) (hu : ∀ a ∈ u, a ≤ m)
    (h : ind u (i - 1) + ind u i = 1) :
    ∃ u' : Finset ℕ, (∀ a ∈ u', a ≤ m) ∧ u'.card = u.card ∧
      (∀ t, t ≠ i → countFrom u' t = countFrom u t) ∧
      countFrom u' i = countFrom u i + 1 - 2 * ind u i := by
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, a ∈ u ∧ b ∉ u ∧
      ((a = i - 1 ∧ b = i ∧ ind u i = 0) ∨ (a = i ∧ b = i - 1 ∧ ind u i = 1)) := by
    by_cases hiu : i ∈ u
    · refine ⟨i, i - 1, hiu, fun h' => ?_, Or.inr ⟨rfl, rfl, ind_eq_one.2 hiu⟩⟩
      rw [ind_eq_one.2 hiu, ind_eq_one.2 h'] at h
      omega
    · have h0 : ind u i = 0 := by simp [ind, hiu]
      exact ⟨i - 1, i, ind_eq_one.1 (by omega), hiu, Or.inl ⟨rfl, rfl, h0⟩⟩
  refine ⟨insert b (u.erase a), fun c hc => ?_, ?_, fun t ht => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hc with rfl | hc
    · omega
    · exact hu c (Finset.mem_of_mem_erase hc)
  · rw [Finset.card_insert_of_notMem (by simp [hb]), Finset.card_erase_of_mem ha]
    have := Finset.card_pos.2 ⟨a, ha⟩
    omega
  · rw [countFrom_move ha hb]
    split_ifs <;> omega
  · rw [countFrom_move ha hb]
    rcases hab with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;> rw [e] <;> split_ifs <;> omega

end BorderedKnot.SliceState
