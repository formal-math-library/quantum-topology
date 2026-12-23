/-
The three intervals around a crossing in the algebra of a slice of a bordered knot diagram.
-/
import Canon.Lemmas.BorderedKnot.SliceStates

/-!
# Windows at a crossing

Whether a weight between two states vanishes can often be decided from the three intervals
`i - 1`, `i`, `i + 1` around a crossing, the weights at `i` and `i + 1`, and the knowledge that
a run of full weights arrives from the left or from the right.  This file records that criterion.

## Main results

* `BorderedKnot.SliceState.vanishes_of_killed`: the criterion.
* `BorderedKnot.SliceState.leftCover_of_gap`, `BorderedKnot.SliceState.rightCover_of_gap`: a
  state passed through on the way, shifted across the border of the window, gives such a run.
-/

namespace BorderedKnot.SliceState

/-- The part of a state seen at a crossing: membership of the three intervals there, as `0` or
`1`, and the number of elements from the right one on. -/
structure Window where
  /-- Membership of the left interval. -/
  west : ℤ
  /-- Membership of the middle interval. -/
  mid : ℤ
  /-- Membership of the right interval. -/
  east : ℤ
  /-- The number of elements from the right interval on. -/
  above : ℤ

namespace Window

/-- The count from the left interval on. -/
def atWest (w : Window) : ℤ := w.above + w.mid + w.west

/-- The count from the middle interval on. -/
def atMid (w : Window) : ℤ := w.above + w.mid

/-- The count beyond the right interval. -/
def beyond (w : Window) : ℤ := w.above - w.east

/-- Two windows show that their states are not close. -/
def Far (P Q : Window) : Prop :=
  Q.atWest < P.atMid ∨ P.atWest < Q.atMid ∨ Q.atMid < P.above ∨ P.atMid < Q.above ∨
    Q.above < P.beyond ∨ P.above < Q.beyond

/-- The window, the weights `Wi`, `Wj` at the crossing and runs arriving from the left (`L`) or
from the right (`R`) show that the weight vanishes. -/
def Killed (P Q : Window) (Wi Wj : ℤ) (L R : Prop) : Prop :=
  Far P Q ∨
  ((L ∧ P.atWest = Q.atWest) ∧
    ((P.west = 0 ∨ Q.west = 0) ∨
      ((P.atMid = Q.atMid ∧ 2 ≤ Wi) ∧
        ((P.mid = 0 ∨ Q.mid = 0) ∨
          ((P.above = Q.above ∧ 2 ≤ Wj) ∧
            ((P.east = 0 ∨ Q.east = 0) ∨ (R ∧ P.beyond = Q.beyond))))))) ∨
  ((P.west = 0 ∨ Q.west = 0) ∧ (P.atMid = Q.atMid ∧ 2 ≤ Wi) ∧
    ((P.mid = 0 ∨ Q.mid = 0) ∨
      ((P.above = Q.above ∧ 2 ≤ Wj) ∧
        ((P.east = 0 ∨ Q.east = 0) ∨ (R ∧ P.beyond = Q.beyond))))) ∨
  ((P.mid = 0 ∨ Q.mid = 0) ∧ (P.above = Q.above ∧ 2 ≤ Wj) ∧
    ((P.east = 0 ∨ Q.east = 0) ∨ (R ∧ P.beyond = Q.beyond))) ∨
  ((P.east = 0 ∨ Q.east = 0) ∧ R ∧ P.beyond = Q.beyond)

end Window

/-- The window of a state at the crossing between the positions `i` and `i + 1`. -/
def windowAt (i : ℕ) (x : Finset ℕ) : Window :=
  ⟨ind x (i - 1), ind x i, ind x (i + 1), countFrom x (i + 1)⟩

private theorem ind_eq_zero_iff {x : Finset ℕ} {a : ℕ} : ind x a = 0 ↔ a ∉ x := by
  unfold ind; split <;> simp_all

/-- A bounding interval lies outside the common part exactly when one membership is `0`. -/
theorem notMem_inter_of_ind {x y : Finset ℕ} {a : ℕ} (h : ind x a = 0 ∨ ind y a = 0) :
    a ∉ x ∩ y := by
  simp only [ind_eq_zero_iff] at h
  exact fun hm => h.elim (fun h => h (Finset.mem_inter.1 hm).1)
    fun h => h (Finset.mem_inter.1 hm).2

/-- The counts at the left interval. -/
theorem atWest_windowAt {i : ℕ} (hi : 1 ≤ i) (x : Finset ℕ) :
    (windowAt i x).atWest = countFrom x (i - 1) := by
  have h1 := countFrom_eq_succ_add_ind x i
  have h2 := countFrom_eq_succ_add_ind x (i - 1)
  rw [Nat.sub_add_cancel hi] at h2
  simp only [windowAt, Window.atWest]; omega

/-- The counts at the middle interval. -/
theorem atMid_windowAt (i : ℕ) (x : Finset ℕ) : (windowAt i x).atMid = countFrom x i := by
  simp only [windowAt, Window.atMid, countFrom_eq_succ_add_ind x i]

/-- The counts beyond the right interval. -/
theorem beyond_windowAt (i : ℕ) (x : Finset ℕ) :
    (windowAt i x).beyond = countFrom x (i + 2) := by
  have h := countFrom_eq_succ_add_ind x (i + 1)
  rw [show i + 1 + 1 = i + 2 from rfl] at h
  simp only [windowAt, Window.beyond]; omega

/-- A run of full weights arrives at the left border of the window. -/
def LeftCover (i : ℕ) (P Q : Finset ℕ) (W : ℕ → ℕ) : Prop :=
  countFrom P (i - 1) = countFrom Q (i - 1) → ∃ a, a < i - 1 ∧ a ∉ P ∩ Q ∧
    ∀ t, a < t → t ≤ i - 1 → countFrom P t = countFrom Q t ∧ 2 ≤ W t

/-- A run of full weights arrives at the right border of the window. -/
def RightCover (m i : ℕ) (P Q : Finset ℕ) (W : ℕ → ℕ) : Prop :=
  countFrom P (i + 2) = countFrom Q (i + 2) → ∃ b, i + 2 ≤ b ∧ b ≤ m ∧ b ∉ P ∩ Q ∧
    ∀ t, i + 2 ≤ t → t ≤ b → countFrom P t = countFrom Q t ∧ 2 ≤ W t

/-- The window criterion for vanishing. -/
theorem vanishes_of_killed {m i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) {P Q : Finset ℕ}
    {W : ℕ → ℕ} {L R : Prop} (hL : L → LeftCover i P Q W) (hR : R → RightCover m i P Q W)
    (h : (windowAt i P).Killed (windowAt i Q) (W i) (W (i + 1)) L R) : Vanishes m P Q W := by
  simp only [Window.Killed, Window.Far, atWest_windowAt hi, atMid_windowAt, beyond_windowAt]
    at h
  simp only [windowAt, Nat.ofNat_le_cast] at h
  have stepI : ∀ a : ℕ, (∀ t, a < t → t ≤ i - 1 → countFrom P t = countFrom Q t ∧ 2 ≤ W t) →
      (countFrom P i = countFrom Q i ∧ 2 ≤ W i) →
      ∀ t, a < t → t ≤ i → countFrom P t = countFrom Q t ∧ 2 ≤ W t := fun a h1 h2 t ht ht' => by
    rcases eq_or_lt_of_le ht' with rfl | hlt
    · exact h2
    · exact h1 t ht (by omega)
  have stepJ : ∀ a : ℕ, (∀ t, a < t → t ≤ i → countFrom P t = countFrom Q t ∧ 2 ≤ W t) →
      (countFrom P (i + 1) = countFrom Q (i + 1) ∧ 2 ≤ W (i + 1)) →
      ∀ t, a < t → t ≤ i + 1 → countFrom P t = countFrom Q t ∧ 2 ≤ W t :=
    fun a h1 h2 t ht ht' => by
      rcases eq_or_lt_of_le ht' with rfl | hlt
      · exact h2
      · exact h1 t ht (by omega)
  have fromJ : ∀ a : ℕ, a < i + 1 →
      (∀ t, a < t → t ≤ i + 1 → countFrom P t = countFrom Q t ∧ 2 ≤ W t) → a ∉ P ∩ Q →
      ((ind P (i + 1) = 0 ∨ ind Q (i + 1) = 0) ∨
        (R ∧ countFrom P (i + 2) = countFrom Q (i + 2))) → Vanishes m P Q W := by
    intro a ha hrun hend h
    rcases h with h | ⟨hr, he⟩
    · exact Or.inr ⟨a, i + 1, ha, him, hend, notMem_inter_of_ind h, hrun⟩
    · obtain ⟨b, hb, hbm, hb', hrun'⟩ := hR hr he
      refine Or.inr ⟨a, b, by omega, hbm, hend, hb', fun t ht ht' => ?_⟩
      by_cases htj : t ≤ i + 1
      · exact hrun t ht htj
      · exact hrun' t (by omega) ht'
  have fromI : ∀ a : ℕ, a < i →
      (∀ t, a < t → t ≤ i → countFrom P t = countFrom Q t ∧ 2 ≤ W t) → a ∉ P ∩ Q →
      ((ind P i = 0 ∨ ind Q i = 0) ∨
        ((countFrom P (i + 1) = countFrom Q (i + 1) ∧ 2 ≤ W (i + 1)) ∧
          ((ind P (i + 1) = 0 ∨ ind Q (i + 1) = 0) ∨
            (R ∧ countFrom P (i + 2) = countFrom Q (i + 2))))) → Vanishes m P Q W := by
    intro a ha hrun hend h
    rcases h with h | ⟨hj, h⟩
    · exact Or.inr ⟨a, i, ha, by omega, hend, notMem_inter_of_ind h, hrun⟩
    · exact fromJ a (by omega) (stepJ a hrun hj) hend h
  rcases h with hfar | ⟨⟨hl, hd⟩, h⟩ | ⟨he, hwi, h⟩ | ⟨he, hwj, h⟩ | ⟨he, hr, hd⟩
  · refine Or.inl fun hc => ?_
    have h1 := hc (i - 1)
    have h2 := hc i
    have h3 := hc (i + 1)
    rw [Nat.sub_add_cancel hi] at h1
    rw [show i + 1 + 1 = i + 2 from rfl] at h3
    omega
  · obtain ⟨a, ha, hend, hrun⟩ := hL hl hd
    rcases h with h | ⟨hwi, h⟩
    · exact Or.inr ⟨a, i - 1, ha, by omega, hend, notMem_inter_of_ind h, hrun⟩
    · exact fromI a (by omega) (stepI a hrun hwi) hend h
  · exact fromI (i - 1) (by omega)
      (stepI (i - 1) (fun t ht ht' => absurd ht' (not_le.2 ht)) hwi) (notMem_inter_of_ind he) h
  · exact fromJ i (by omega)
      (stepJ i (fun t ht ht' => absurd ht' (not_le.2 ht)) hwj) (notMem_inter_of_ind he) h
  · obtain ⟨b, hb, hbm, hb', hrun⟩ := hR hr hd
    exact Or.inr ⟨i + 1, b, by omega, hbm, notMem_inter_of_ind he, hb',
      fun t ht ht' => hrun t ht ht'⟩

private theorem same_ind {x P : Finset ℕ} {a : ℕ} (h : countFrom P a = countFrom x a)
    (h' : countFrom P (a + 1) = countFrom x (a + 1)) : ind P a = ind x a := by
  have h1 := countFrom_eq_succ_add_ind P a
  have h2 := countFrom_eq_succ_add_ind x a
  omega

/-- If, left of the window, the weight is at least the sum of the minimal weights through a
state `z` and, at the border, `z` has fewer elements to the right than one of the outer states,
then a run arrives from the left. -/
theorem leftCover_of_gap {i : ℕ} {P Q x y z : Finset ℕ} {W : ℕ → ℕ}
    (hxz : x.card = z.card)
    (hP : ∀ t ≤ i - 1, countFrom P t = countFrom x t)
    (hQ : ∀ t ≤ i - 1, countFrom Q t = countFrom y t)
    (hW : ∀ t ≤ i - 1, |countFrom x t - countFrom z t| + |countFrom y t - countFrom z t| ≤ W t)
    (hgap : countFrom z (i - 1) < countFrom x (i - 1) ∨
      countFrom z (i - 1) < countFrom y (i - 1)) : LeftCover i P Q W := by
  suffices H : ∀ t ≤ i - 1, countFrom x t = countFrom y t → countFrom z t < countFrom x t →
      ∃ a, a < t ∧ a ∉ P ∩ Q ∧
        ∀ u, a < u → u ≤ t → countFrom P u = countFrom Q u ∧ 2 ≤ W u by
    intro hd
    rw [hP _ le_rfl, hQ _ le_rfl] at hd
    exact H _ le_rfl hd (hgap.elim id fun h => hd ▸ h)
  intro t
  induction t with
  | zero => intro _ _ h; simp [countFrom_zero, hxz] at h
  | succ t ih =>
    intro ht hd hg
    have hpair : countFrom P (t + 1) = countFrom Q (t + 1) ∧ 2 ≤ W (t + 1) := by
      refine ⟨by rw [hP _ ht, hQ _ ht, hd], ?_⟩
      have := hW _ ht
      rw [← hd, abs_of_pos (by omega)] at this
      omega
    have hsingle : ∀ u, t < u → u ≤ t + 1 → countFrom P u = countFrom Q u ∧ 2 ≤ W u :=
      fun u hu hu' => (show u = t + 1 by omega) ▸ hpair
    by_cases hmem : t ∈ P ∩ Q
    · have ex := same_ind (hP t (by omega)) (hP (t + 1) ht)
      have ey := same_ind (hQ t (by omega)) (hQ (t + 1) ht)
      obtain ⟨hp, hq⟩ := Finset.mem_inter.1 hmem
      simp only [ind, hp, hq, if_true] at ex ey
      have sx := countFrom_eq_succ_add_ind x t
      have sy := countFrom_eq_succ_add_ind y t
      have sz := countFrom_eq_succ_add_ind z t
      have bz : ind z t ≤ 1 := by unfold ind; split <;> norm_num
      have exx : ind x t = 1 := ex.symm
      have eyy : ind y t = 1 := ey.symm
      obtain ⟨a, ha, hend, hrun⟩ := ih (by omega) (by omega) (by omega)
      refine ⟨a, by omega, hend, fun u hu hu' => ?_⟩
      by_cases hut : u ≤ t
      · exact hrun u hu hut
      · exact hsingle u (by omega) hu'
    · exact ⟨t, Nat.lt_succ_self t, hmem, hsingle⟩

/-- If, right of the window, the weight is at least the sum of the minimal weights through a
state `z` and, at the border, `z` has more elements to the right than one of the outer states,
then a run arrives from the right. -/
theorem rightCover_of_gap {m i : ℕ} {P Q x y z : Finset ℕ} {W : ℕ → ℕ}
    (hx : ∀ a ∈ x, a ≤ m) (hz : ∀ a ∈ z, a ≤ m)
    (hP : ∀ t, i + 2 ≤ t → countFrom P t = countFrom x t)
    (hQ : ∀ t, i + 2 ≤ t → countFrom Q t = countFrom y t)
    (hW : ∀ t, i + 2 ≤ t →
      |countFrom x t - countFrom z t| + |countFrom y t - countFrom z t| ≤ W t)
    (hgap : countFrom x (i + 2) < countFrom z (i + 2) ∨
      countFrom y (i + 2) < countFrom z (i + 2)) : RightCover m i P Q W := by
  suffices H : ∀ n t, m + 1 - t = n → i + 2 ≤ t → countFrom x t = countFrom y t →
      countFrom x t < countFrom z t → ∃ b, t ≤ b ∧ b ≤ m ∧ b ∉ P ∩ Q ∧
        ∀ u, t ≤ u → u ≤ b → countFrom P u = countFrom Q u ∧ 2 ≤ W u by
    intro hd
    rw [hP _ le_rfl, hQ _ le_rfl] at hd
    exact H _ _ rfl le_rfl hd (hgap.elim id fun h => hd ▸ h)
  intro n
  induction n with
  | zero =>
    intro t hn _ _ hg
    rw [countFrom_of_bound hx (by omega), countFrom_of_bound hz (by omega)] at hg
    omega
  | succ n ih =>
    intro t hn ht hd hg
    have hpair : countFrom P t = countFrom Q t ∧ 2 ≤ W t := by
      refine ⟨by rw [hP _ ht, hQ _ ht, hd], ?_⟩
      have := hW _ ht
      rw [← hd, abs_of_neg (by omega)] at this
      omega
    by_cases hmem : t ∈ P ∩ Q
    · have ex := same_ind (hP t ht) (hP (t + 1) (by omega))
      have ey := same_ind (hQ t ht) (hQ (t + 1) (by omega))
      obtain ⟨hp, hq⟩ := Finset.mem_inter.1 hmem
      simp only [ind, hp, hq, if_true] at ex ey
      have sx := countFrom_eq_succ_add_ind x t
      have sy := countFrom_eq_succ_add_ind y t
      have sz := countFrom_eq_succ_add_ind z t
      have bz : ind z t ≤ 1 := by unfold ind; split <;> norm_num
      have exx : ind x t = 1 := ex.symm
      have eyy : ind y t = 1 := ey.symm
      obtain ⟨b, hb, hbm, hend, hrun⟩ :=
        ih (t + 1) (by omega) (by omega) (by omega) (by omega)
      refine ⟨b, by omega, hbm, hend, fun u hu hu' => ?_⟩
      rcases eq_or_lt_of_le hu with rfl | hlt
      · exact hpair
      · exact hrun u hlt hu'
    · exact ⟨t, le_rfl, by omega, hmem, fun u hu hu' => le_antisymm hu hu' ▸ hpair⟩

/-- A run whose right end lies beyond the left border of the window arrives there. -/
theorem leftCover_of_run {i a : ℕ} {P Q : Finset ℕ} {W : ℕ → ℕ} (ha : a < i - 1)
    (hend : a ∉ P ∩ Q) (hrun : ∀ t, a < t → t ≤ i - 1 → countFrom P t = countFrom Q t ∧ 2 ≤ W t) :
    LeftCover i P Q W :=
  fun _ => ⟨a, ha, hend, hrun⟩

/-- A run whose left end lies before the right border of the window arrives there. -/
theorem rightCover_of_run {m i b : ℕ} {P Q : Finset ℕ} {W : ℕ → ℕ} (hb : i + 2 ≤ b) (hbm : b ≤ m)
    (hend : b ∉ P ∩ Q) (hrun : ∀ t, i + 2 ≤ t → t ≤ b → countFrom P t = countFrom Q t ∧ 2 ≤ W t) :
    RightCover m i P Q W :=
  fun _ => ⟨b, hb, hbm, hend, hrun⟩

end BorderedKnot.SliceState
