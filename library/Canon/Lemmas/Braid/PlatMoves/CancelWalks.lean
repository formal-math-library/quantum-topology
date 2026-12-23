import Canon.Lemmas.Braid.PlatMoves.CancelBasic

/-!
# A letter and its inverse in a braid word: the strands that leave the two crossings

Let `u ++ (i, b) :: (i, !b) :: v` be a braid word on `2n` strands in which a letter is followed by
its inverse. In the plat closure of the word, the strand that leaves the crossing of the first
letter upwards on the right, and the strand that leaves the crossing of the second letter
downwards on the left, are followed through the picture: each runs along a column as long as no
letter crosses it, turns at a cap or a cup, and runs along the partner column. This file finds
when these strands come back to the two crossings.

## Main statements

* `Braid.PlatModel.reach_down_iff`, `Braid.PlatModel.reach_up_iff`,
  `Braid.PlatModel.reach_cap_iff`, `Braid.PlatModel.reach_cup_iff`: a walk along a free piece of
  column, over a cap and under a cup.
* `Braid.PlatModel.reach_down_cases`, `Braid.PlatModel.reach_up_cases`: a walk along a column
  either runs through it or stops at the first letter that crosses the column.
* `Braid.PlatModel.Cancel.edge_upper_one_eq_upper_two_iff`,
  `Braid.PlatModel.Cancel.edge_upper_one_eq_lower_zero_iff`,
  `Braid.PlatModel.Cancel.edge_lower_three_eq_lower_zero_iff`,
  `Braid.PlatModel.Cancel.edge_lower_three_eq_upper_two_iff`: the four ways in which the two
  strands come back, each in terms of the letters of `u` and `v`.
-/

namespace Braid

namespace PlatModel

variable {n : ℕ} {w : List (Fin (2 * n - 1) × Bool)}

/-- A walk that starts at an end of a crossing stops there. -/
theorem Reach.iff_of_isDart {x : ℕ × ℕ × Bool} (hx : platIsDart w x = true)
    (y : ℕ × ℕ × Bool) : Reach w x y ↔ y = x :=
  ⟨fun h => h.unique (Reach.refl hx), fun h => by
    rw [h]
    exact Reach.refl hx⟩

/-- A walk that does not start at an end of a crossing is the walk from the next half-edge. -/
theorem Reach.step_iff {x : ℕ × ℕ × Bool} (hx : platIsDart w x = false) (y : ℕ × ℕ × Bool) :
    Reach w x y ↔ Reach w (platStep w x) y :=
  ⟨Reach.of_step hx, Reach.step hx⟩

/-- A walk downwards along a piece of column that no letter crosses. -/
theorem reach_down_iff {l l' p : ℕ} (hl : l ≤ l') (hl' : l' ≤ w.length)
    (h : ∀ t, l ≤ t → t < l' → platTouches w t p = false) (y : ℕ × ℕ × Bool) :
    Reach w (l, p, true) y ↔ Reach w (l', p, true) y := by
  induction l', hl using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hd : platIsDart w (m, p, true) = false := by
      rw [platIsDart_true]
      exact h m hm (by omega)
    rw [ih (by omega) fun t h1 h2 => h t h1 (by omega), Reach.step_iff hd, platStep_true,
      if_pos (by omega)]

/-- A walk upwards along a piece of column that no letter crosses. -/
theorem reach_up_iff {l l' p : ℕ} (hl : l' ≤ l)
    (h : ∀ t, l' ≤ t → t < l → platTouches w t p = false) (y : ℕ × ℕ × Bool) :
    Reach w (l, p, false) y ↔ Reach w (l', p, false) y := by
  induction l, hl using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hd : platIsDart w (m + 1, p, false) = false := by
      rw [platIsDart_false, Nat.add_sub_cancel, h m hm (by omega), Bool.and_false]
    rw [Reach.step_iff hd, platStep_false, if_pos (by omega), Nat.add_sub_cancel]
    exact ih fun t h1 h2 => h t h1 (by omega)

/-- A walk that arrives at the top of the picture goes over the cap. -/
theorem reach_cap_iff (p : ℕ) (y : ℕ × ℕ × Bool) :
    Reach w (0, p, false) y ↔ Reach w (0, platMate p, true) y := by
  have hd : platIsDart w (0, p, false) = false := by
    rw [platIsDart_false]
    rfl
  rw [Reach.step_iff hd, platStep_false, if_neg (lt_irrefl 0)]

/-- A walk that arrives at the bottom of the picture goes under the cup. -/
theorem reach_cup_iff (p : ℕ) (y : ℕ × ℕ × Bool) :
    Reach w (w.length, p, true) y ↔ Reach w (w.length, platMate p, false) y := by
  have hd : platIsDart w (w.length, p, true) = false := by
    rw [platIsDart_true]
    exact platTouches_of_le w le_rfl p
  rw [Reach.step_iff hd, platStep_true, if_neg (lt_irrefl _)]

/-- A walk downwards along a piece of column either runs through it, when no letter crosses the
column there, or stops at the first letter that crosses it. -/
theorem reach_down_cases {l l' : ℕ} (p : ℕ) (hl : l ≤ l') (hl' : l' ≤ w.length) :
    ((∀ t, l ≤ t → t < l' → platTouches w t p = false) ∧
        ∀ y, Reach w (l, p, true) y ↔ Reach w (l', p, true) y) ∨
      ∃ t, l ≤ t ∧ t < l' ∧ ∀ y, Reach w (l, p, true) y ↔ y = (t, p, true) := by
  induction l', hl using Nat.le_induction with
  | base => exact Or.inl ⟨fun t h1 h2 => absurd h2 (by omega), fun y => Iff.rfl⟩
  | succ m hm ih =>
    rcases ih (by omega) with ⟨hf, hr⟩ | ⟨t, h1, h2, hr⟩
    · cases hm' : platTouches w m p with
      | false =>
        refine Or.inl ⟨fun t h1 h2 => ?_, fun y => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | rfl
          · exact hf t h1 h3
          · exact hm'
        · have hd : platIsDart w (m, p, true) = false := by rw [platIsDart_true]; exact hm'
          rw [hr, Reach.step_iff hd, platStep_true, if_pos (by omega)]
      | true =>
        refine Or.inr ⟨m, hm, by omega, fun y => ?_⟩
        rw [hr]
        exact Reach.iff_of_isDart (by rw [platIsDart_true]; exact hm') y
    · exact Or.inr ⟨t, h1, by omega, hr⟩

/-- A walk upwards along a piece of column either runs through it, when no letter crosses the
column there, or stops at the first letter that crosses it. -/
theorem reach_up_cases {l l' : ℕ} (p : ℕ) (hl : l' ≤ l) :
    ((∀ t, l' ≤ t → t < l → platTouches w t p = false) ∧
        ∀ y, Reach w (l, p, false) y ↔ Reach w (l', p, false) y) ∨
      ∃ t, l' ≤ t ∧ t < l ∧ ∀ y, Reach w (l, p, false) y ↔ y = (t + 1, p, false) := by
  induction l, hl using Nat.le_induction with
  | base => exact Or.inl ⟨fun t h1 h2 => absurd h2 (by omega), fun y => Iff.rfl⟩
  | succ m hm ih =>
    cases hm' : platTouches w m p with
    | true =>
      refine Or.inr ⟨m, hm, by omega, fun y => ?_⟩
      exact Reach.iff_of_isDart (by
        rw [platIsDart_false, Nat.add_sub_cancel, hm']
        rfl) y
    | false =>
      have hd : platIsDart w (m + 1, p, false) = false := by
        rw [platIsDart_false, Nat.add_sub_cancel, hm', Bool.and_false]
      have hs : ∀ y, Reach w (m + 1, p, false) y ↔ Reach w (m, p, false) y := fun y => by
        rw [Reach.step_iff hd, platStep_false, if_pos (by omega), Nat.add_sub_cancel]
      rcases ih with ⟨hf, hr⟩ | ⟨t, h1, h2, hr⟩
      · refine Or.inl ⟨fun t h1 h2 => ?_, fun y => by rw [hs, hr]⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | rfl
        · exact hf t h1 h3
        · exact hm'
      · exact Or.inr ⟨t, h1, by omega, fun y => by rw [hs, hr]⟩

/-- The arc of the plat closure at the end `d` of a crossing ends at `d'` exactly if the walk
from the other side of `d` first meets an end of a crossing at `d'`. -/
theorem edge_eq_iff_reach (d d' : Fin w.length × ZMod 4) :
    (platClosure n w).edge d = d' ↔ Reach w (platFlip (platDart w d)) (platDart w d') :=
  ⟨fun h => h ▸ reach_edge w d, edge_eq_of_reach⟩

/-- No letter of a word crosses either of two neighbouring columns, in terms of the letters. -/
theorem all_bne_iff_platTouches (l : List (Fin (2 * n - 1) × Bool)) {p q : ℕ} (hq : q = p + 1) :
    l.all (fun x => x.1.val + 1 != p && x.1.val != p && x.1.val != q) = true ↔
      (∀ t, t < l.length → platTouches l t p = false) ∧
        ∀ t, t < l.length → platTouches l t q = false := by
  subst hq
  induction l with
  | nil => exact ⟨fun _ => ⟨fun t h => absurd h (Nat.not_lt_zero t),
      fun t h => absurd h (Nat.not_lt_zero t)⟩, fun _ => rfl⟩
  | cons x l ih =>
    rw [List.all_cons, Bool.and_eq_true, ih, List.length_cons, Nat.forall_lt_succ_left,
      Nat.forall_lt_succ_left]
    simp only [platTouches_cons_zero, platTouches_cons_succ]
    have e : (x.1.val + 1 != p && x.1.val != p && x.1.val != p + 1) = true ↔
        (p == x.1.val || p == x.1.val + 1) = false ∧
          (p + 1 == x.1.val || p + 1 == x.1.val + 1) = false := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      omega
    rw [e]
    tauto

namespace Cancel

variable (u v : List (Fin (2 * n - 1) × Bool)) (i : Fin (2 * n - 1)) (b : Bool)

/-- The length of the long word. -/
theorem length_add : (u ++ (i, b) :: (i, !b) :: v).length = u.length + v.length + 2 := by
  simp only [List.length_append, List.length_cons]
  omega

/-- The letters of `u` cross the same columns in the long word. -/
theorem forall_touches_lt_iff (q : ℕ) :
    (∀ t, 0 ≤ t → t < u.length → platTouches (u ++ (i, b) :: (i, !b) :: v) t q = false) ↔
      ∀ t, t < u.length → platTouches u t q = false := by
  constructor
  · intro h t ht
    rw [← h t (Nat.zero_le t) ht, platTouches_append, if_pos ht]
  · intro h t _ ht
    rw [platTouches_append, if_pos ht]
    exact h t ht

/-- The letters of `v` in the long word. -/
theorem touches_add (s q : ℕ) :
    platTouches (u ++ (i, b) :: (i, !b) :: v) (u.length + 2 + s) q = platTouches v s q := by
  have e : u.length + 2 + s - u.length = s + 1 + 1 := by omega
  rw [platTouches_append, if_neg (by omega), e, platTouches_cons_succ, platTouches_cons_succ]

/-- The letters of `v` cross the same columns in the long word. -/
theorem forall_touches_ge_iff (q : ℕ) :
    (∀ t, u.length + 2 ≤ t → t < (u ++ (i, b) :: (i, !b) :: v).length →
        platTouches (u ++ (i, b) :: (i, !b) :: v) t q = false) ↔
      ∀ t, t < v.length → platTouches v t q = false := by
  have hlen := length_add u v i b
  constructor
  · intro h t ht
    rw [← touches_add u v i b t q]
    exact h _ (by omega) (by omega)
  · intro h t h1 h2
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [touches_add]
    exact h s (by omega)

/-- A column that the two letters do not cross is free in the long word exactly if it is free
in `u` and in `v`. -/
theorem forall_touches_iff {q : ℕ} (h1 : q ≠ i.val) (h2 : q ≠ i.val + 1) :
    (∀ t, 0 ≤ t → t < (u ++ (i, b) :: (i, !b) :: v).length →
        platTouches (u ++ (i, b) :: (i, !b) :: v) t q = false) ↔
      (∀ t, t < u.length → platTouches u t q = false) ∧
        ∀ t, t < v.length → platTouches v t q = false := by
  have hlen := length_add u v i b
  have hq : (q == i.val || q == i.val + 1) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨h1, h2⟩
  constructor
  · intro h
    exact ⟨(forall_touches_lt_iff u v i b q).mp fun t h0 ht => h t h0 (by omega),
      (forall_touches_ge_iff u v i b q).mp fun t _ ht => h t (Nat.zero_le t) ht⟩
  · rintro ⟨hu, hv⟩ t - ht
    rcases Nat.lt_or_ge t u.length with h | h
    · exact (forall_touches_lt_iff u v i b q).mpr hu t (Nat.zero_le t) h
    · rcases Nat.lt_or_ge t (u.length + 2) with h' | h'
      · rcases Nat.eq_or_lt_of_le h with rfl | h''
        · rw [touches_upper, hq]
        · have e : t = u.length + 1 := by omega
          rw [e, touches_lower, hq]
      · exact (forall_touches_ge_iff u v i b q).mpr hv t h' ht

/-- The upper left end of the upper crossing is an end of a crossing. -/
theorem isDart_upper_two :
    platIsDart (u ++ (i, b) :: (i, !b) :: v) (u.length, i.val, true) = true := by
  rw [← (platDart_upper u v i b).2.2.1]
  exact (platDart_spec _ _).2.1

/-- The lower right end of the lower crossing is an end of a crossing. -/
theorem isDart_lower_zero :
    platIsDart (u ++ (i, b) :: (i, !b) :: v) (u.length + 2, i.val + 1, false) = true := by
  rw [← (platDart_lower u v i b).1]
  exact (platDart_spec _ _).2.1

/-- The strand that leaves the upper crossing upwards on the right comes back to it from above
on the left exactly if the letter is even and no letter of `u` crosses its two columns. -/
theorem edge_upper_one_eq_upper_two_iff :
    (platClosure n (u ++ (i, b) :: (i, !b) :: v)).edge (upper u v i b, 1) = (upper u v i b, 2) ↔
      i.val % 2 = 0 ∧ u.all (fun x =>
        x.1.val + 1 != i.val && x.1.val != i.val && x.1.val != i.val + 1) = true := by
  have hlen := length_add u v i b
  refine (edge_eq_iff_reach (upper u v i b, 1) (upper u v i b, 2)).trans ?_
  rw [(platDart_upper u v i b).2.1, (platDart_upper u v i b).2.2.1,
    all_bne_iff_platTouches u rfl]
  change Reach _ (u.length, i.val + 1, false) (u.length, i.val, true) ↔ _
  constructor
  · intro h
    rcases reach_up_cases (w := u ++ (i, b) :: (i, !b) :: v) (i.val + 1)
      (Nat.zero_le u.length) with ⟨hf1, hr1⟩ | ⟨t, -, ht, hr1⟩
    · rw [hr1, reach_cap_iff] at h
      rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
      · rw [platMate_of_odd (by omega), Nat.add_sub_cancel] at h
        rcases reach_down_cases (w := u ++ (i, b) :: (i, !b) :: v) i.val
          (Nat.zero_le u.length) (by omega) with ⟨hf2, hr2⟩ | ⟨t, -, ht, hr2⟩
        · exact ⟨he, (forall_touches_lt_iff u v i b _).mp hf2,
            (forall_touches_lt_iff u v i b _).mp hf1⟩
        · exact absurd ((hr2 _).mp h) (by simp; omega)
      · rw [platMate_of_even (by omega)] at h
        rcases reach_down_cases (w := u ++ (i, b) :: (i, !b) :: v) (i.val + 1 + 1)
          (Nat.zero_le _) le_rfl with ⟨-, hr2⟩ | ⟨t, -, ht, hr2⟩
        · rw [hr2, reach_cup_iff, platMate_of_odd (by omega), Nat.add_sub_cancel] at h
          rcases reach_up_cases (w := u ++ (i, b) :: (i, !b) :: v)
            (l := (u ++ (i, b) :: (i, !b) :: v).length) (l' := u.length + 2) (i.val + 1)
            (by omega) with ⟨-, hr3⟩ | ⟨t, -, ht, hr3⟩
          · rw [hr3, Reach.iff_of_isDart (isDart_lower_zero u v i b)] at h
            exact absurd h (by simp)
          · exact absurd ((hr3 _).mp h) (by simp)
        · exact absurd ((hr2 _).mp h) (by simp; omega)
    · exact absurd ((hr1 _).mp h) (by simp)
  · rintro ⟨he, hf2, hf1⟩
    rw [reach_up_iff (Nat.zero_le _) ((forall_touches_lt_iff u v i b _).mpr hf1), reach_cap_iff,
      platMate_of_odd (by omega), Nat.add_sub_cancel,
      reach_down_iff (Nat.zero_le _) (by omega) ((forall_touches_lt_iff u v i b _).mpr hf2)]
    exact Reach.refl (isDart_upper_two u v i b)

/-- The strand that leaves the upper crossing upwards on the right comes back to the lower
crossing from below on the right exactly if the letter is odd and no letter of `u` or of `v`
crosses the two columns on its right. -/
theorem edge_upper_one_eq_lower_zero_iff :
    (platClosure n (u ++ (i, b) :: (i, !b) :: v)).edge (upper u v i b, 1) = (lower u v i b, 0) ↔
      i.val % 2 = 1 ∧ (u ++ v).all (fun x =>
        x.1.val + 1 != i.val + 1 && x.1.val != i.val + 1 && x.1.val != i.val + 2) = true := by
  have hlen := length_add u v i b
  refine (edge_eq_iff_reach (upper u v i b, 1) (lower u v i b, 0)).trans ?_
  rw [(platDart_upper u v i b).2.1, (platDart_lower u v i b).1, List.all_append, Bool.and_eq_true,
    all_bne_iff_platTouches u rfl, all_bne_iff_platTouches v rfl]
  change Reach _ (u.length, i.val + 1, false) (u.length + 2, i.val + 1, false) ↔ _
  constructor
  · intro h
    rcases reach_up_cases (w := u ++ (i, b) :: (i, !b) :: v) (i.val + 1)
      (Nat.zero_le u.length) with ⟨hf1, hr1⟩ | ⟨t, -, ht, hr1⟩
    · rw [hr1, reach_cap_iff] at h
      rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
      · rw [platMate_of_odd (by omega), Nat.add_sub_cancel] at h
        rcases reach_down_cases (w := u ++ (i, b) :: (i, !b) :: v) i.val
          (Nat.zero_le u.length) (by omega) with ⟨-, hr2⟩ | ⟨t, -, ht, hr2⟩
        · rw [hr2, Reach.iff_of_isDart (isDart_upper_two u v i b)] at h
          exact absurd h (by simp)
        · exact absurd ((hr2 _).mp h) (by simp)
      · rw [platMate_of_even (by omega)] at h
        rcases reach_down_cases (w := u ++ (i, b) :: (i, !b) :: v) (i.val + 1 + 1)
          (Nat.zero_le _) le_rfl with ⟨hf2, hr2⟩ | ⟨t, -, ht, hr2⟩
        · rw [hr2, reach_cup_iff, platMate_of_odd (by omega), Nat.add_sub_cancel] at h
          rcases reach_up_cases (w := u ++ (i, b) :: (i, !b) :: v)
            (l := (u ++ (i, b) :: (i, !b) :: v).length) (l' := u.length + 2) (i.val + 1)
            (by omega) with ⟨hf3, hr3⟩ | ⟨t, h1, ht, hr3⟩
          · obtain ⟨hu2, hv2⟩ := (forall_touches_iff u v i b (by omega) (by omega)).mp hf2
            exact ⟨ho, ⟨(forall_touches_lt_iff u v i b _).mp hf1, hu2⟩,
              (forall_touches_ge_iff u v i b _).mp hf3, hv2⟩
          · exact absurd ((hr3 _).mp h) (by simp; omega)
        · exact absurd ((hr2 _).mp h) (by simp)
    · exact absurd ((hr1 _).mp h) (by simp; omega)
  · rintro ⟨ho, ⟨hu1, hu2⟩, hv1, hv2⟩
    rw [reach_up_iff (Nat.zero_le _) ((forall_touches_lt_iff u v i b _).mpr hu1), reach_cap_iff,
      platMate_of_even (by omega),
      reach_down_iff (p := i.val + 1 + 1) (Nat.zero_le _) le_rfl
        ((forall_touches_iff u v i b (by omega) (by omega)).mpr ⟨hu2, hv2⟩),
      reach_cup_iff, platMate_of_odd (by omega), Nat.add_sub_cancel,
      reach_up_iff (l' := u.length + 2) (by omega) ((forall_touches_ge_iff u v i b _).mpr hv1)]
    exact Reach.refl (isDart_lower_zero u v i b)

/-- The strand that leaves the lower crossing downwards on the left comes back to it from below
on the right exactly if the letter is even and no letter of `v` crosses its two columns. -/
theorem edge_lower_three_eq_lower_zero_iff :
    (platClosure n (u ++ (i, b) :: (i, !b) :: v)).edge (lower u v i b, 3) = (lower u v i b, 0) ↔
      i.val % 2 = 0 ∧ v.all (fun x =>
        x.1.val + 1 != i.val && x.1.val != i.val && x.1.val != i.val + 1) = true := by
  have hlen := length_add u v i b
  refine (edge_eq_iff_reach (lower u v i b, 3) (lower u v i b, 0)).trans ?_
  rw [(platDart_lower u v i b).2.2.2, (platDart_lower u v i b).1, all_bne_iff_platTouches v rfl]
  change Reach _ (u.length + 2, i.val, true) (u.length + 2, i.val + 1, false) ↔ _
  constructor
  · intro h
    rcases reach_down_cases (w := u ++ (i, b) :: (i, !b) :: v) (l := u.length + 2)
      (l' := (u ++ (i, b) :: (i, !b) :: v).length) i.val (by omega) le_rfl with
      ⟨hf1, hr1⟩ | ⟨t, -, ht, hr1⟩
    · rw [hr1, reach_cup_iff] at h
      rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
      · rw [platMate_of_even he] at h
        rcases reach_up_cases (w := u ++ (i, b) :: (i, !b) :: v)
          (l := (u ++ (i, b) :: (i, !b) :: v).length) (l' := u.length + 2) (i.val + 1)
          (by omega) with ⟨hf2, hr2⟩ | ⟨t, h1, ht, hr2⟩
        · exact ⟨he, (forall_touches_ge_iff u v i b _).mp hf1,
            (forall_touches_ge_iff u v i b _).mp hf2⟩
        · exact absurd ((hr2 _).mp h) (by simp; omega)
      · rw [platMate_of_odd ho] at h
        rcases reach_up_cases (w := u ++ (i, b) :: (i, !b) :: v)
          (l := (u ++ (i, b) :: (i, !b) :: v).length) (l' := 0) (i.val - 1)
          (Nat.zero_le _) with ⟨-, hr2⟩ | ⟨t, -, ht, hr2⟩
        · rw [hr2, reach_cap_iff, platMate_of_even (by omega), Nat.sub_add_cancel (by omega)] at h
          rcases reach_down_cases (w := u ++ (i, b) :: (i, !b) :: v) i.val
            (Nat.zero_le u.length) (by omega) with ⟨-, hr3⟩ | ⟨t, -, ht, hr3⟩
          · rw [hr3, Reach.iff_of_isDart (isDart_upper_two u v i b)] at h
            exact absurd h (by simp)
          · exact absurd ((hr3 _).mp h) (by simp)
        · exact absurd ((hr2 _).mp h) (by simp; omega)
    · exact absurd ((hr1 _).mp h) (by simp)
  · rintro ⟨he, hv0, hv1⟩
    rw [reach_down_iff (l' := (u ++ (i, b) :: (i, !b) :: v).length) (by omega) le_rfl
        ((forall_touches_ge_iff u v i b _).mpr hv0),
      reach_cup_iff, platMate_of_even he,
      reach_up_iff (l' := u.length + 2) (by omega) ((forall_touches_ge_iff u v i b _).mpr hv1)]
    exact Reach.refl (isDart_lower_zero u v i b)

/-- The strand that leaves the lower crossing downwards on the left comes back to the upper
crossing from above on the left exactly if the letter is odd and no letter of `u` or of `v`
crosses the two columns on its left. -/
theorem edge_lower_three_eq_upper_two_iff :
    (platClosure n (u ++ (i, b) :: (i, !b) :: v)).edge (lower u v i b, 3) = (upper u v i b, 2) ↔
      i.val % 2 = 1 ∧ (u ++ v).all (fun x =>
        x.1.val + 1 != i.val - 1 && x.1.val != i.val - 1 && x.1.val != i.val) = true := by
  have hlen := length_add u v i b
  refine (edge_eq_iff_reach (lower u v i b, 3) (upper u v i b, 2)).trans ?_
  rw [(platDart_lower u v i b).2.2.2, (platDart_upper u v i b).2.2.1]
  change Reach _ (u.length + 2, i.val, true) (u.length, i.val, true) ↔ _
  constructor
  · intro h
    rcases reach_down_cases (w := u ++ (i, b) :: (i, !b) :: v) (l := u.length + 2)
      (l' := (u ++ (i, b) :: (i, !b) :: v).length) i.val (by omega) le_rfl with
      ⟨hf1, hr1⟩ | ⟨t, h1, ht, hr1⟩
    · rw [hr1, reach_cup_iff] at h
      rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
      · rw [platMate_of_even he] at h
        rcases reach_up_cases (w := u ++ (i, b) :: (i, !b) :: v)
          (l := (u ++ (i, b) :: (i, !b) :: v).length) (l' := u.length + 2) (i.val + 1)
          (by omega) with ⟨-, hr2⟩ | ⟨t, -, ht, hr2⟩
        · rw [hr2, Reach.iff_of_isDart (isDart_lower_zero u v i b)] at h
          exact absurd h (by simp)
        · exact absurd ((hr2 _).mp h) (by simp)
      · rw [platMate_of_odd ho] at h
        have e : i.val = i.val - 1 + 1 := by omega
        rcases reach_up_cases (w := u ++ (i, b) :: (i, !b) :: v)
          (l := (u ++ (i, b) :: (i, !b) :: v).length) (l' := 0) (i.val - 1)
          (Nat.zero_le _) with ⟨hf2, hr2⟩ | ⟨t, -, ht, hr2⟩
        · rw [hr2, reach_cap_iff, platMate_of_even (by omega), Nat.sub_add_cancel (by omega)] at h
          rcases reach_down_cases (w := u ++ (i, b) :: (i, !b) :: v) i.val
            (Nat.zero_le u.length) (by omega) with ⟨hf3, hr3⟩ | ⟨t, -, ht, hr3⟩
          · obtain ⟨hu1, hv1⟩ :=
              (forall_touches_iff u v i b (q := i.val - 1) (by omega) (by omega)).mp hf2
            refine ⟨ho, ?_⟩
            rw [List.all_append, Bool.and_eq_true, all_bne_iff_platTouches u e,
              all_bne_iff_platTouches v e]
            exact ⟨⟨hu1, (forall_touches_lt_iff u v i b _).mp hf3⟩, hv1,
              (forall_touches_ge_iff u v i b _).mp hf1⟩
          · exact absurd ((hr3 _).mp h) (by simp; omega)
        · exact absurd ((hr2 _).mp h) (by simp)
    · exact absurd ((hr1 _).mp h) (by simp; omega)
  · rintro ⟨ho, hall⟩
    have e : i.val = i.val - 1 + 1 := by omega
    rw [List.all_append, Bool.and_eq_true, all_bne_iff_platTouches u e,
      all_bne_iff_platTouches v e] at hall
    obtain ⟨⟨hu1, hu0⟩, hv1, hv0⟩ := hall
    rw [reach_down_iff (l' := (u ++ (i, b) :: (i, !b) :: v).length) (by omega) le_rfl
        ((forall_touches_ge_iff u v i b _).mpr hv0),
      reach_cup_iff, platMate_of_odd ho,
      reach_up_iff (l' := 0) (Nat.zero_le _)
        ((forall_touches_iff u v i b (q := i.val - 1) (by omega) (by omega)).mpr ⟨hu1, hv1⟩),
      reach_cap_iff, platMate_of_even (by omega), Nat.sub_add_cancel (by omega),
      reach_down_iff (Nat.zero_le _) (by omega) ((forall_touches_lt_iff u v i b _).mpr hu0)]
    exact Reach.refl (isDart_upper_two u v i b)

end Cancel

end PlatModel

end Braid
