/-
The states at a maximum of a bordered knot diagram.
-/
import Canon.Lemmas.BorderedKnot.SliceStates

/-!
# States at a maximum

A maximum at `c` turns a slice with `m` points into one with `m + 2` points.  A state `x` below
it contains the interval `c` and at most one of `c - 1` and `c + 1`; it determines a state `x'`
above.  Two such states whose counts agree at `c` are connected by the weights of their images
spread out with zero at the two new positions, and this respects vanishing.  When the image of a
middle state cannot be reached, the composite weight vanishes.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.SliceState.MaxPair.vanishes`: spreading a vanishing weight keeps it vanishing.
* `BorderedKnot.SliceState.MaxPair.exists_unique`: the state below is fixed by the count at `c`.
* `BorderedKnot.SliceState.MaxPair.vanishes_detour`: a detour through an unreachable state
  vanishes.
-/

namespace BorderedKnot.SliceState

/-- The doubled weight with two new positions `c`, `c + 1` of weight zero. -/
def spreadAt (c : ℕ) (W : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t < c then W t else if t ≤ c + 1 then 0 else W (t - 2)

/-- The state `x` below a maximum at `c` and the state `x'` above it that it determines. -/
structure MaxPair (c : ℕ) (x x' : Finset ℕ) : Prop where
  mem : c ∈ x
  one : ¬ (c - 1 ∈ x ∧ c + 1 ∈ x)
  low : ∀ a, a + 1 < c → (a ∈ x' ↔ a ∈ x)
  mid : c - 1 ∈ x' ↔ c - 1 ∈ x ∨ c + 1 ∈ x
  high : ∀ a, c ≤ a → (a ∈ x' ↔ a + 2 ∈ x)

variable {c m : ℕ} {x x' y y' z z' : Finset ℕ}

/-- Counts above the maximum are shifted by two. -/
theorem MaxPair.countFrom_high (h : MaxPair c x x') {t : ℕ} (ht : c ≤ t) :
    countFrom x (t + 2) = countFrom x' t := by
  unfold countFrom
  norm_cast
  refine Finset.card_nbij' (fun a => a - 2) (fun a => a + 2) (fun a ha => ?_) (fun a ha => ?_)
    (fun a ha => ?_) fun a ha => ?_
  all_goals simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ⊢
  · exact ⟨(h.high _ (by omega)).2 (by rw [show a - 2 + 2 = a by omega]; exact ha.1), by omega⟩
  · exact ⟨(h.high a (by omega)).1 ha.1, by omega⟩
  · omega
  · omega

/-- The count at the new position `c`. -/
theorem MaxPair.countFrom_c (h : MaxPair c x x') :
    countFrom x c = countFrom x' c + 1 + ind x (c + 1) := by
  rw [countFrom_eq_succ_add_ind x c, countFrom_eq_succ_add_ind x (c + 1),
    h.countFrom_high le_rfl, show ind x c = 1 from if_pos h.mem]
  omega

/-- The count at the new position `c + 1`. -/
theorem MaxPair.countFrom_succ (h : MaxPair c x x') :
    countFrom x (c + 1) = countFrom x' c + ind x (c + 1) := by
  rw [countFrom_eq_succ_add_ind x (c + 1), h.countFrom_high le_rfl]

/-- Counts below the maximum are one more. -/
theorem MaxPair.countFrom_low (h : MaxPair c x x') {t : ℕ} (ht : t < c) :
    countFrom x t = countFrom x' t + 1 := by
  induction ht' : c - t generalizing t with
  | zero => omega
  | succ k ih =>
    rw [countFrom_eq_succ_add_ind x t, countFrom_eq_succ_add_ind x' t]
    rcases Nat.eq_or_lt_of_le (show t + 1 ≤ c from ht) with e | e
    · rw [e, h.countFrom_c]
      obtain rfl : t = c - 1 := by omega
      have h1 := h.one
      have h2 := h.mid
      by_cases a1 : c - 1 ∈ x <;> by_cases a2 : c + 1 ∈ x <;> simp_all [ind]
    · rw [ih e (by omega), show ind x t = ind x' t by simp [ind, h.low t e]]
      omega

/-- Equal counts at `c` give equal counts at `c + 1`. -/
theorem MaxPair.countFrom_succ_eq (h : MaxPair c x x') (k : MaxPair c y y')
    (e : countFrom x c = countFrom y c) : countFrom x (c + 1) = countFrom y (c + 1) := by
  rw [h.countFrom_c, k.countFrom_c] at e
  rw [h.countFrom_succ, k.countFrom_succ]
  linarith

/-- Close states below come from close states above. -/
theorem MaxPair.close (h : MaxPair c x x') (k : MaxPair c y y')
    (e : countFrom x c = countFrom y c) (hc : Close x y) : Close x' y' := by
  intro a
  rcases lt_trichotomy (a + 1) c with ha | ha | ha
  · have h1 := hc a
    rw [h.countFrom_low ha, k.countFrom_low ha, h.countFrom_low (show a < c by omega),
      k.countFrom_low (show a < c by omega)] at h1
    omega
  · rw [ha]
    have h1 := h.countFrom_c
    have h2 := k.countFrom_c
    have h3 := h.countFrom_low (show a < c by omega)
    have h4 := k.countFrom_low (show a < c by omega)
    have h5 := countFrom_eq_succ_add_ind x a
    have h6 := countFrom_eq_succ_add_ind y a
    rw [ha] at h5 h6
    have n1 : 0 ≤ ind x a ∧ 0 ≤ ind y a ∧ 0 ≤ ind x (c + 1) ∧ 0 ≤ ind y (c + 1) := by
      unfold ind; refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> norm_num
    omega
  · have h1 := hc (a + 2)
    rw [show a + 2 + 1 = a + 1 + 2 by omega, h.countFrom_high (show c ≤ a + 1 by omega),
      k.countFrom_high (show c ≤ a + 1 by omega), h.countFrom_high (show c ≤ a by omega),
      k.countFrom_high (show c ≤ a by omega)] at h1
    exact h1

/-- A run above the maximum gives one below it. -/
theorem MaxPair.highRun (h : MaxPair c x x') (k : MaxPair c y y') {W : ℕ → ℕ} {i j : ℕ}
    (hij : i < j) (hjm : j ≤ m) (hci : c ≤ i + 1) (hi : i + 2 ∉ x ∩ y) (hj : j ∉ x' ∩ y')
    (hW : ∀ t, i < t → t ≤ j → countFrom x' t = countFrom y' t ∧ 2 ≤ W t) :
    Vanishes (m + 2) x y (spreadAt c W) := by
  refine Or.inr ⟨i + 2, j + 2, by omega, by omega, hi, ?_, fun t h1 h2 => ?_⟩
  · simpa [Finset.mem_inter, h.high j (by omega), k.high j (by omega)] using hj
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    obtain ⟨e, w⟩ := hW s (by omega) (by omega)
    rw [h.countFrom_high (show c ≤ s by omega), k.countFrom_high (show c ≤ s by omega)]
    refine ⟨e, ?_⟩
    simp only [spreadAt, show ¬ s + 2 < c by omega, show ¬ s + 2 ≤ c + 1 by omega, if_false]
    simpa using w

/-- A run under the maximum gives one below it. -/
theorem MaxPair.lowRun (h : MaxPair c x x') (k : MaxPair c y y') {W : ℕ → ℕ} {i j : ℕ}
    (hij : i < j) (hjm : j ≤ m) (hjc : j < c) (hi : i ∉ x' ∩ y') (hj : j ∉ x ∩ y)
    (hW : ∀ t, i < t → t ≤ j → countFrom x' t = countFrom y' t ∧ 2 ≤ W t) :
    Vanishes (m + 2) x y (spreadAt c W) := by
  refine Or.inr ⟨i, j, hij, by omega, ?_, hj, fun t h1 h2 => ?_⟩
  · simpa [Finset.mem_inter, h.low i (by omega), k.low i (by omega)] using hi
  · obtain ⟨e, w⟩ := hW t h1 h2
    rw [h.countFrom_low (show t < c by omega), k.countFrom_low (show t < c by omega), e]
    exact ⟨rfl, by simpa [spreadAt, show t < c by omega] using w⟩

/-- Spreading a vanishing weight keeps it vanishing. -/
theorem MaxPair.vanishes (hc : 1 ≤ c) (hcm : c ≤ m + 1) (h : MaxPair c x x')
    (k : MaxPair c y y') (e : countFrom x c = countFrom y c) {W : ℕ → ℕ}
    (hv : Vanishes m x' y' W) : Vanishes (m + 2) x y (spreadAt c W) := by
  rw [vanishes_iff_generating] at hv
  rcases hv with hv | ⟨i, j, hij, hjm, hi, hj, hin, hW⟩
  · exact Or.inl fun hxy => hv (h.close k e hxy)
  rcases le_or_gt c (i + 1) with hci | hci
  · refine h.highRun k hij hjm hci ?_ hj hW
    rcases Nat.eq_or_lt_of_le hci with e' | e'
    · intro hmem
      rw [Finset.mem_inter, show i + 2 = c + 1 by omega] at hmem
      obtain rfl : i = c - 1 := by omega
      exact hi (Finset.mem_inter.2 ⟨h.mid.2 (Or.inr hmem.1), k.mid.2 (Or.inr hmem.2)⟩)
    · simpa [Finset.mem_inter, h.high i (by omega), k.high i (by omega)] using hi
  rcases lt_or_ge j c with hjc | hjc
  · refine h.lowRun k hij hjm hjc hi ?_ hW
    rcases Nat.eq_or_lt_of_le (show j + 1 ≤ c from hjc) with e' | e'
    · intro hmem
      obtain rfl : j = c - 1 := by omega
      rw [Finset.mem_inter] at hmem
      exact hj (Finset.mem_inter.2 ⟨h.mid.2 (Or.inl hmem.1), k.mid.2 (Or.inl hmem.2)⟩)
    · simpa [Finset.mem_inter, h.low j e', k.low j e'] using hj
  -- the interval `c - 1` is inside the run, so both states have the same type
  have hmid : c - 1 ∈ x' ∩ y' := hin _ (by omega) (by omega)
  have hsame : ind x (c + 1) = ind y (c + 1) := by
    have := (hW c (by omega) hjc).1
    rw [h.countFrom_c, k.countFrom_c] at e
    linarith
  by_cases hY : c + 1 ∈ x
  · refine h.lowRun k (i := i) (j := c - 1) (by omega) (by omega) (by omega) hi ?_
      fun t h1 h2 => hW t h1 (by omega)
    exact fun hmem => h.one ⟨(Finset.mem_inter.1 hmem).1, hY⟩
  · refine h.highRun k (i := c - 1) (j := j) (by omega) hjm (by omega) ?_ hj
      fun t h1 h2 => hW t (by omega) h2
    rw [show c - 1 + 2 = c + 1 by omega]
    exact fun hmem => hY (Finset.mem_inter.1 hmem).1

/-- The state below is fixed by the state above and the count at `c`. -/
theorem MaxPair.unique (hy : MaxPair c y y') (hz : MaxPair c z y')
    (e : countFrom y c = countFrom z c) : y = z := by
  have h1 : ind y (c + 1) = ind z (c + 1) := by
    rw [hy.countFrom_c, hz.countFrom_c] at e; linarith
  have hs : c + 1 ∈ y ↔ c + 1 ∈ z := by
    by_cases a : c + 1 ∈ y <;> by_cases b : c + 1 ∈ z <;> simp_all [ind]
  ext a
  rcases lt_trichotomy (a + 1) c with ha | ha | ha
  · rw [← hy.low a ha, hz.low a ha]
  · obtain rfl : a = c - 1 := by omega
    have := hy.mid.symm.trans hz.mid
    have := hy.one
    have := hz.one
    tauto
  · rcases Nat.eq_or_lt_of_le (show c ≤ a by omega) with rfl | hlt
    · exact iff_of_true hy.mem hz.mem
    rcases Nat.eq_or_lt_of_le (show c + 1 ≤ a from hlt) with rfl | hlt'
    · exact hs
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
      rw [← hy.high b (by omega), hz.high b (by omega)]

/-- A state below exists exactly for the counts between those above at `c` and `c - 1`. -/
theorem MaxPair.exists_of_count (hc : 1 ≤ c) (y' : Finset ℕ) {n : ℤ}
    (h1 : countFrom y' c + 1 ≤ n) (h2 : n ≤ countFrom y' (c - 1) + 1) :
    ∃ y, MaxPair c y y' ∧ countFrom y c = n := by
  set base := insert c ((y'.filter (· + 1 < c)) ∪ (y'.filter (c ≤ ·)).image (· + 2)) with hb
  have hmem : ∀ a, a ∈ base ↔
      a = c ∨ (a ∈ y' ∧ a + 1 < c) ∨ ∃ b, (b ∈ y' ∧ c ≤ b) ∧ b + 2 = a := by
    simp [hb]
  have hsum := countFrom_eq_succ_add_ind y' (c - 1)
  rw [show c - 1 + 1 = c by omega] at hsum
  by_cases hn : n = countFrom y' c + 1
  · refine ⟨if c - 1 ∈ y' then insert (c - 1) base else base, ?_⟩
    have hp : MaxPair c (if c - 1 ∈ y' then insert (c - 1) base else base) y' := by
      constructor <;> split_ifs with hd <;> simp [hmem, hd] <;> grind
    refine ⟨hp, ?_⟩
    rw [hp.countFrom_c, hn]
    split_ifs <;> simp [ind, hmem] <;> grind
  · have hd : c - 1 ∈ y' := by
      by_contra hd
      simp [ind, hd] at hsum
      omega
    have hp : MaxPair c (insert (c + 1) base) y' := by
      constructor <;> simp [hmem, hd] <;> grind
    refine ⟨insert (c + 1) base, hp, ?_⟩
    rw [hp.countFrom_c]
    simp [ind, hd] at hsum ⊢
    omega

/-- A detour through a state that cannot be reached vanishes. -/
theorem MaxPair.vanishes_detour (hc : 1 ≤ c) (hcm : c ≤ m + 1) (h : MaxPair c x x')
    (k : MaxPair c z z') (e : countFrom x c = countFrom z c) (hxy : Close x' y')
    (hyz : Close y' z') (hx : ∀ a ∈ x', a ≤ m) (hy : ∀ a ∈ y', a ≤ m)
    (hcard : x'.card = y'.card) {W W' : ℕ → ℕ}
    (hW : ∀ t, |countFrom x' t - countFrom y' t| ≤ W t)
    (hW' : ∀ t, |countFrom y' t - countFrom z' t| ≤ W' t)
    (hn : ¬ (countFrom y' c + 1 ≤ countFrom x c ∧ countFrom x c ≤ countFrom y' (c - 1) + 1)) :
    Vanishes (m + 2) x z (spreadAt c fun t => W t + W' t) := by
  classical
  have hxs := countFrom_eq_succ_add_ind x' (c - 1)
  have hzs := countFrom_eq_succ_add_ind z' (c - 1)
  have c1 := hxy (c - 1)
  have c2 := hyz (c - 1)
  rw [show c - 1 + 1 = c by omega] at hxs hzs c1 c2
  have hx1 := h.countFrom_c
  have hz1 := k.countFrom_c
  have hxl := h.countFrom_low (show c - 1 < c by omega)
  have hzl := k.countFrom_low (show c - 1 < c by omega)
  have hxm := countFrom_eq_succ_add_ind x (c - 1)
  have hzm := countFrom_eq_succ_add_ind z (c - 1)
  rw [show c - 1 + 1 = c by omega] at hxm hzm
  have hb : ∀ (s : Finset ℕ) (a : ℕ), 0 ≤ ind s a ∧ ind s a ≤ 1 := fun s a => by
    unfold ind; split <;> norm_num
  have := hb x (c - 1)
  have := hb x (c + 1)
  have := hb z (c - 1)
  have := hb z (c + 1)
  have := hb x' (c - 1)
  have := hb z' (c - 1)
  have habs : ∀ t, |countFrom x' t - countFrom y' t| + |countFrom y' t - countFrom z' t| ≤
      ((W t + W' t : ℕ) : ℤ) := fun t => by push_cast; exact add_le_add (hW t) (hW' t)
  rcases not_and_or.1 hn with hn | hn
  · -- the middle state lies too high: a run goes to the right of the maximum
    have hY : c + 1 ∉ x := fun hY => by simp [ind, hY] at hx1; omega
    have key : ∀ t, c ≤ t → (∀ a, c ≤ a → a < t → a ∈ x' ∩ z') →
        countFrom x' t = countFrom z' t ∧ countFrom x' t + 1 ≤ countFrom y' t := by
      intro t ht hin
      induction t, ht using Nat.le_induction with
      | base => constructor <;> omega
      | succ t ht ih =>
        obtain ⟨i1, i2⟩ := ih fun a ha hat => hin a ha (by omega)
        obtain ⟨a1, a2⟩ := Finset.mem_inter.1 (hin t ht (by omega))
        rw [countFrom_eq_succ_add_ind x' t, countFrom_eq_succ_add_ind z' t,
          countFrom_eq_succ_add_ind y' t] at *
        have := hb y' t
        simp only [ind, a1, a2, if_true] at *
        omega
    have hex : ∃ j, c ≤ j ∧ j ∉ x' ∩ z' ∧ j ≤ m := by
      by_contra hne
      push Not at hne
      obtain ⟨-, h2⟩ := key (m + 1) hcm fun a ha ham => by
        by_contra hmem
        exact absurd (hne a ha hmem) (by omega)
      rw [countFrom_of_bound hx (by omega), countFrom_of_bound hy (by omega)] at h2
      omega
    obtain ⟨hj1, hj2, hj3⟩ := Nat.find_spec hex
    refine h.highRun k (i := c - 1) (j := Nat.find hex) (by omega) hj3 (by omega) ?_ hj2 ?_
    · rw [show c - 1 + 2 = c + 1 by omega]
      exact fun hm => hY (Finset.mem_inter.1 hm).1
    · intro t h1 h2
      obtain ⟨k1, k2⟩ := key t (by omega) fun a ha hat => by
        by_contra hmem
        exact Nat.find_min hex (show a < Nat.find hex by omega) ⟨ha, hmem, by omega⟩
      refine ⟨k1, ?_⟩
      have h3 := habs t
      have a1 := neg_abs_le (countFrom x' t - countFrom y' t)
      have a2 := le_abs_self (countFrom y' t - countFrom z' t)
      show 2 ≤ W t + W' t
      omega
  · -- the middle state lies too low: a run goes to the left of the maximum
    have hX : c - 1 ∉ x := fun hX => by simp [ind, hX] at hxm; omega
    have key : ∀ d t, t + d + 1 = c → (∀ a, t ≤ a → a + 1 < c → a ∈ x' ∩ z') →
        countFrom x' t = countFrom z' t ∧ countFrom y' t + 1 ≤ countFrom x' t := by
      intro d
      induction d with
      | zero =>
        intro t ht _
        rw [show t = c - 1 by omega]
        constructor <;> omega
      | succ d ih =>
        intro t ht hin
        obtain ⟨i1, i2⟩ := ih (t + 1) (by omega) fun a ha hat => hin a (by omega) hat
        obtain ⟨a1, a2⟩ := Finset.mem_inter.1 (hin t le_rfl (by omega))
        rw [countFrom_eq_succ_add_ind x' t, countFrom_eq_succ_add_ind z' t,
          countFrom_eq_succ_add_ind y' t]
        have := hb y' t
        simp only [ind, a1, a2, if_true] at *
        omega
    have hex : ∃ d, d + 1 < c ∧ c - 2 - d ∉ x' ∩ z' := by
      by_contra hne
      push Not at hne
      obtain ⟨-, h2⟩ := key (c - 1) 0 (by omega) fun a ha hac => by
        have := hne (c - 2 - a) (by omega)
        rwa [show c - 2 - (c - 2 - a) = a by omega] at this
      rw [countFrom_zero, countFrom_zero, hcard] at h2
      omega
    obtain ⟨hd1, hd2⟩ := Nat.find_spec hex
    refine h.lowRun k (i := c - 2 - Nat.find hex) (j := c - 1) (by omega) (by omega) (by omega)
      hd2 ?_ ?_
    · exact fun hm => hX (Finset.mem_inter.1 hm).1
    · intro t h1 h2
      obtain ⟨k1, k2⟩ := key (c - 1 - t) t (by omega) fun a ha hat => by
        by_contra hmem
        refine Nat.find_min hex (show c - 2 - a < Nat.find hex by omega) ⟨by omega, ?_⟩
        rwa [show c - 2 - (c - 2 - a) = a by omega]
      refine ⟨k1, ?_⟩
      have h3 := habs t
      have a1 := le_abs_self (countFrom x' t - countFrom y' t)
      have a2 := neg_abs_le (countFrom y' t - countFrom z' t)
      show 2 ≤ W t + W' t
      omega

end BorderedKnot.SliceState
