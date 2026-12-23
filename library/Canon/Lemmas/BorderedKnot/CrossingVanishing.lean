/-
Terms of the bimodule of a positive crossing with vanishing inputs vanish.
-/
import Canon.Lemmas.BorderedKnot.CrossingOutput
import Canon.Lemmas.BorderedKnot.CrossingTransfer

/-!
# Vanishing of outputs at a crossing

The criterion in the window decides whether an output vanishes, and a term whose inputs vanish
puts out zero.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.CrossingLocal.leftCover_of_via`, `BorderedKnot.CrossingLocal.rightCover_of_via`:
  runs sent by a state passed on the way.
* `BorderedKnot.CrossingLocal.termOut_oneInput_eq_zero`,
  `BorderedKnot.CrossingLocal.termOut_removing_eq_zero`,
  `BorderedKnot.CrossingLocal.termOut_twoInput_eq_zero`: vanishing inputs.
-/

namespace BorderedKnot.CrossingLocal

open SliceState SliceAlgebra

/-- Weights at least two where the counts agree, from an interval outside the common part up to
the left border of the window. -/
def LeftRun (i : ℕ) (x y : Finset ℕ) (W : ℕ → ℕ) : Prop :=
  ∃ a, a < i - 1 ∧ a ∉ x ∩ y ∧
    ∀ t, a < t → t ≤ i - 1 → countFrom x t = countFrom y t ∧ 2 ≤ W t

/-- Weights at least two where the counts agree, from the right border of the window up to an
interval outside the common part. -/
def RightRun (m i : ℕ) (x y : Finset ℕ) (W : ℕ → ℕ) : Prop :=
  ∃ b, i + 2 ≤ b ∧ b ≤ m ∧ b ∉ x ∩ y ∧
    ∀ t, i + 2 ≤ t → t ≤ b → countFrom x t = countFrom y t ∧ 2 ≤ W t

private theorem ind_zero_or {x y : Finset ℕ} {a : ℕ} (h : a ∉ x ∩ y) :
    ind x a = 0 ∨ ind y a = 0 := by
  simp only [ind]
  by_cases hx : a ∈ x
  · by_cases hy : a ∈ y
    · exact absurd (Finset.mem_inter.2 ⟨hx, hy⟩) h
    · exact Or.inr (if_neg hy)
  · exact Or.inl (if_neg hx)

/-- A vanishing weight stays vanishing when counts and weights change only at a crossing and the
window criterion is kept. -/
theorem vanishes_transfer {m i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) {x y P Q : Finset ℕ}
    {W W' : ℕ → ℕ}
    (hout : ∀ t, t ≠ i → t ≠ i + 1 →
      countFrom P t = countFrom x t ∧ countFrom Q t = countFrom y t ∧ W t ≤ W' t)
    (hloc : ∀ L R : Prop,
      (windowAt i x).Killed (windowAt i y) (W i : ℤ) (W (i + 1) : ℤ) L R →
        (windowAt i P).Killed (windowAt i Q) (W' i : ℤ) (W' (i + 1) : ℤ) L R)
    (hv : Vanishes m x y W) : Vanishes m P Q W' := by
  have hmem : ∀ a, a + 1 < i ∨ i + 1 < a → a ∉ x ∩ y → a ∉ P ∩ Q := fun a ha h => by
    obtain ⟨h1, h2, -⟩ := hout a (by omega) (by omega)
    obtain ⟨h3, h4, -⟩ := hout (a + 1) (by omega) (by omega)
    have := countFrom_eq_succ_add_ind x a
    have := countFrom_eq_succ_add_ind y a
    have := countFrom_eq_succ_add_ind P a
    have := countFrom_eq_succ_add_ind Q a
    exact notMem_inter_of_ind ((ind_zero_or h).imp (by omega) (by omega))
  have hrun : ∀ t, t ≠ i → t ≠ i + 1 → (countFrom x t = countFrom y t ∧ 2 ≤ W t) →
      countFrom P t = countFrom Q t ∧ 2 ≤ W' t := fun t h h' ⟨e, e'⟩ => by
    obtain ⟨h1, h2, h3⟩ := hout t h h'
    exact ⟨by rw [h1, h2, e], by omega⟩
  have hleft : LeftRun i x y W → LeftRun i P Q W' := fun ⟨a, ha, he, h⟩ =>
    ⟨a, ha, hmem a (by omega) he, fun t ht ht' => hrun t (by omega) (by omega) (h t ht ht')⟩
  have hright : RightRun m i x y W → RightRun m i P Q W' := fun ⟨b, hb, hbm, he, h⟩ =>
    ⟨b, hb, hbm, hmem b (by omega) he, fun t ht ht' => hrun t (by omega) (by omega) (h t ht ht')⟩
  have hkill : (windowAt i x).Killed (windowAt i y) (W i : ℤ) (W (i + 1) : ℤ)
      (LeftRun i x y W) (RightRun m i x y W) → Vanishes m P Q W' := fun h =>
    vanishes_of_killed hi him
      (fun hL => let ⟨_, ha, he, h'⟩ := hleft hL; leftCover_of_run ha he h')
      (fun hR => let ⟨_, hb, hbm, he, h'⟩ := hright hR; rightCover_of_run hb hbm he h')
      (hloc _ _ h)
  rcases hv with hfar | ⟨a, b, hab, hbm, ha, hb, h⟩
  · obtain ⟨a, ha⟩ := not_forall.1 hfar
    by_cases hwin : a + 1 < i ∨ i + 1 < a
    · refine Or.inl fun hc => ha ?_
      obtain ⟨h1, h2, -⟩ := hout a (by omega) (by omega)
      obtain ⟨h3, h4, -⟩ := hout (a + 1) (by omega) (by omega)
      have := hc a
      omega
    · refine hkill (Or.inl ?_)
      simp only [Window.Far, atWest_windowAt hi, atMid_windowAt, beyond_windowAt,
        show ∀ z, (windowAt i z).above = countFrom z (i + 1) from fun _ => rfl]
      rcases (show a + 1 = i ∨ a = i ∨ a = i + 1 by omega) with rfl | rfl | rfl
      · simp only [Nat.add_sub_cancel]
        omega
      · omega
      · rw [show i + 2 = i + 1 + 1 from rfl]
        omega
  by_cases hout' : b + 1 < i ∨ i + 1 < a
  · exact Or.inr ⟨a, b, hab, hbm, hmem a (by omega) ha, hmem b (by omega) hb,
      fun t ht ht' => hrun t (by omega) (by omega) (h t ht ht')⟩
  refine hkill ?_
  have hL : a + 1 < i → LeftRun i x y W := fun ha' =>
    ⟨a, by omega, ha, fun t ht ht' => h t ht (by omega)⟩
  have hR : i + 1 < b → RightRun m i x y W := fun hb' =>
    ⟨b, by omega, hbm, hb, fun t ht ht' => h t (by omega) ht'⟩
  have e : ∀ c, c ∉ x ∩ y → ind x c = 0 ∨ ind y c = 0 := fun c => ind_zero_or
  simp only [Window.Killed, atWest_windowAt hi, atMid_windowAt, beyond_windowAt]
  simp only [windowAt, Nat.ofNat_le_cast]
  have hfromJ : a < i + 1 → i + 1 ≤ b →
      (countFrom x (i + 1) = countFrom y (i + 1) ∧ 2 ≤ W (i + 1)) ∧
        ((ind x (i + 1) = 0 ∨ ind y (i + 1) = 0) ∨
          (RightRun m i x y W ∧ countFrom x (i + 2) = countFrom y (i + 2))) := fun h1 h2 => by
    refine ⟨h _ h1 h2, ?_⟩
    rcases eq_or_lt_of_le h2 with h2 | h2
    · exact Or.inl (e _ (h2 ▸ hb))
    · exact Or.inr ⟨hR h2, (h _ (by omega) (by omega)).1⟩
  have hfromI : a < i → i ≤ b →
      (countFrom x i = countFrom y i ∧ 2 ≤ W i) ∧
        ((ind x i = 0 ∨ ind y i = 0) ∨
          ((countFrom x (i + 1) = countFrom y (i + 1) ∧ 2 ≤ W (i + 1)) ∧
            ((ind x (i + 1) = 0 ∨ ind y (i + 1) = 0) ∨
              (RightRun m i x y W ∧ countFrom x (i + 2) = countFrom y (i + 2))))) := fun h1 h2 => by
    refine ⟨h _ h1 h2, ?_⟩
    rcases eq_or_lt_of_le h2 with h2 | h2
    · exact Or.inl (e _ (h2 ▸ hb))
    · exact Or.inr (hfromJ (by omega) h2)
  rcases (show a + 1 < i ∨ a + 1 = i ∨ a = i ∨ a = i + 1 by omega) with ha' | ha' | ha' | ha'
  · refine Or.inr (Or.inl ⟨⟨hL ha', (h _ (by omega) (by omega)).1⟩, ?_⟩)
    rcases (show b + 1 = i ∨ i ≤ b by omega) with hb' | hb'
    · exact Or.inl (e _ (show i - 1 ∉ x ∩ y by rwa [show i - 1 = b by omega]))
    · exact Or.inr (hfromI (by omega) hb')
  · exact Or.inr (Or.inr (Or.inl ⟨e _ (show i - 1 ∉ x ∩ y by rwa [show i - 1 = a by omega]),
      hfromI (by omega) (by omega)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e _ (ha' ▸ ha), hfromJ (by omega) (by omega)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e _ (ha' ▸ ha), hR (by omega),
      (h _ (by omega) (by omega)).1⟩)))

variable {m k i : ℕ} {S E : Finset ℕ} {X Y : CrossingState m k i}

/-- The weight put out at the left position. -/
theorem outWeight_left {W : ℕ → ℕ} (h : OutOK X Y W) :
    (outWeight i X Y W i : ℤ) = outI X.corner Y.corner (W (i + 1)) := by
  have hI := h.2.1
  rw [outWeight, if_pos rfl, Int.toNat_of_nonneg]
  omega

/-- The weight put out at the right position. -/
theorem outWeight_right {W : ℕ → ℕ} (h : OutOK X Y W) :
    (outWeight i X Y W (i + 1) : ℤ) = outJ X.corner Y.corner (W i) := by
  have hJ := h.2.2
  rw [outWeight, if_neg (Nat.succ_ne_self i), if_pos rfl, Int.toNat_of_nonneg]
  omega

/-- A state passed on the way that dips at the left border sends a run to the output. -/
theorem leftCover_of_via {W : ℕ → ℕ} (z : IdemState m k)
    (hz : ∀ t, |countFrom X.upper.1 t - countFrom z.1 t| +
      |countFrom Y.upper.1 t - countFrom z.1 t| ≤ W t)
    (hd : DipsWest (windowAt i X.upper.1) (windowAt i z.1) (windowAt i Y.upper.1)) :
    LeftCover i X.lower.1 Y.lower.1 (outWeight i X Y W) := by
  have hi := X.2.1.1
  simp only [DipsWest, atWest_windowAt hi] at hd
  refine leftCover_of_gap (x := X.upper.1) (y := Y.upper.1) (z := z.1)
    (X.upper.card.trans z.card.symm) (fun t ht => OutOK.countFrom_lower X (by omega) (by omega))
    (fun t ht => OutOK.countFrom_lower Y (by omega) (by omega)) (fun t ht => ?_) hd
  rw [outWeight, if_neg (by omega), if_neg (by omega)]
  exact hz t

/-- A state passed on the way that dips at the right border sends a run to the output. -/
theorem rightCover_of_via {W : ℕ → ℕ} (z : IdemState m k)
    (hz : ∀ t, |countFrom X.upper.1 t - countFrom z.1 t| +
      |countFrom Y.upper.1 t - countFrom z.1 t| ≤ W t)
    (hd : DipsEast (windowAt i X.upper.1) (windowAt i z.1) (windowAt i Y.upper.1)) :
    RightCover m i X.lower.1 Y.lower.1 (outWeight i X Y W) := by
  simp only [DipsEast, beyond_windowAt] at hd
  refine rightCover_of_gap (x := X.upper.1) (y := Y.upper.1) (z := z.1) X.upper.le z.le
    (fun t ht => OutOK.countFrom_lower X (by omega) (by omega))
    (fun t ht => OutOK.countFrom_lower Y (by omega) (by omega)) (fun t ht => ?_) hd
  rw [outWeight, if_neg (by omega), if_neg (by omega)]
  exact hz t

/-- The corner of a generator fits the window above it. -/
theorem fitsWindow_upper (X : CrossingState m k i) :
    FitsWindow X.corner (windowAt i X.upper.1) :=
  fitsWindow_windowAt.2 X.2.2

/-- A term with one input has a possible output. -/
theorem outOK_oneInput {W : ℕ → ℕ} (hP : Possible m X.upper.1 Y.upper.1 W)
    (h1 : OneInput X.corner Y.corner (windowAt i X.upper.1) (windowAt i Y.upper.1) (W i)
      (W (i + 1))) : OutOK X Y W :=
  ⟨hP, balanced_oneInput (fitsWindow_upper X) (hP.balanced i) h1⟩

/-- A term without inputs has a possible output. -/
theorem outOK_noInput (hX : NoInput X.corner) (hY : Y.corner = .south) (he : X.upper = Y.upper) :
    OutOK X Y fun _ => 0 :=
  ⟨⟨fun t => by simp [he], fun t => by simp [he], fun _ _ => rfl⟩, by
    have := balanced_noInput (fitsWindow_upper X) hX
    rw [hY, ← he]
    simpa using this⟩

/-- The position of the exterior generator at a crossing: the left one for `true`. -/
def side (i : ℕ) (b : Bool) : ℕ := if b then i else i + 1

/-- Raising at a position of the crossing, seen in the window. -/
theorem raise_side (b : Bool) (W : ℕ → ℕ) :
    (SlicePure.raise (side i b) W i : ℤ) = W i + riseI b ∧
      (SlicePure.raise (side i b) W (i + 1) : ℤ) = W (i + 1) + riseJ b := by
  cases b <;> simp [SlicePure.raise, side, riseI, riseJ]

/-- The positions of a crossing lie in the slice. -/
theorem side_mem (X : CrossingState m k i) (b : Bool) : side i b ∈ Finset.Icc 1 m := by
  have := X.2.1
  cases b <;> simp [side] <;> omega

/-- A term removing an exterior generator has a possible output. -/
theorem outOK_removing {b : Bool} {W : ℕ → ℕ} (hX : X.corner = .south)
    (hP : Possible m X.upper.1 Y.upper.1 W)
    (h1 : Removing b Y.corner (windowAt i X.upper.1) (windowAt i Y.upper.1)
      (W i + riseI b) (W (i + 1) + riseJ b)) : OutOK X Y (SlicePure.raise (side i b) W) :=
  ⟨hP.raise (side_mem X b), by
    rw [hX, (raise_side b W).1, (raise_side b W).2]
    exact balanced_removing (hX ▸ fitsWindow_upper X) (hP.balanced i) h1⟩

/-- A term with two inputs has a possible output. -/
theorem outOK_twoInput {z : IdemState m k} {W W' : ℕ → ℕ}
    (hP : Possible m X.upper.1 z.1 W) (hP' : Possible m z.1 Y.upper.1 W')
    (h1 : TwoInput X.corner Y.corner (windowAt i X.upper.1) (windowAt i z.1)
      (windowAt i Y.upper.1) (W i) (W (i + 1)) (W' i) (W' (i + 1))) :
    OutOK X Y fun t => W t + W' t :=
  ⟨hP.add hP', by
    have hX : X.corner = .south := h1.1
    rw [hX] at h1 ⊢
    push_cast
    exact balanced_twoInput (hX ▸ fitsWindow_upper X) (hP.balanced i) (hP'.balanced i) h1⟩

/-- A term with one input puts out zero if the input vanishes. -/
theorem termOut_oneInput_eq_zero {W : ℕ → ℕ} (hP : Possible m X.upper.1 Y.upper.1 W)
    (h1 : OneInput X.corner Y.corner (windowAt i X.upper.1) (windowAt i Y.upper.1) (W i)
      (W (i + 1)))
    (hv : Vanishes m X.upper.1 Y.upper.1 W) : termOut S i X Y W E = 0 := by
  have h := outOK_oneInput hP h1
  refine termOut_eq_zero (vanishes_transfer X.2.1.1 X.2.1.2 (fun t ht ht' => ?_)
    (fun L R hk => ?_) hv)
  · exact ⟨OutOK.countFrom_lower X ht ht', OutOK.countFrom_lower Y ht ht', by
      simp [outWeight, ht, ht']⟩
  · rw [OutOK.window_lower, OutOK.window_lower, outWeight_left h, outWeight_right h]
    exact dead_oneInput (bits_windowAt _ _) (bits_windowAt _ _) (fitsWindow_upper X)
      (hP.balanced i) h1 hk

/-- A term removing an exterior generator puts out zero if the input vanishes. -/
theorem termOut_removing_eq_zero {b : Bool} {W : ℕ → ℕ} (hX : X.corner = .south)
    (hP : Possible m X.upper.1 Y.upper.1 W)
    (h1 : Removing b Y.corner (windowAt i X.upper.1) (windowAt i Y.upper.1)
      (W i + riseI b) (W (i + 1) + riseJ b))
    (hv : Vanishes m X.upper.1 Y.upper.1 W) :
    termOut S i X Y (SlicePure.raise (side i b) W) E = 0 := by
  have h := outOK_removing hX hP h1
  refine termOut_eq_zero (vanishes_transfer X.2.1.1 X.2.1.2 (fun t ht ht' => ?_)
    (fun L R hk => ?_) hv)
  · refine ⟨OutOK.countFrom_lower X ht ht', OutOK.countFrom_lower Y ht ht', ?_⟩
    cases b <;> simp [outWeight, SlicePure.raise, side, ht, ht']
  · rw [OutOK.window_lower, OutOK.window_lower, outWeight_left h, outWeight_right h, hX,
      (raise_side b W).1, (raise_side b W).2]
    exact dead_removing (bits_windowAt _ _) (bits_windowAt _ _) (hX ▸ fitsWindow_upper X)
      (hP.balanced i) h1 hk

/-- A term with two inputs puts out zero if one of them vanishes. -/
theorem termOut_twoInput_eq_zero {z : IdemState m k} {W W' : ℕ → ℕ}
    (hP : Possible m X.upper.1 z.1 W) (hP' : Possible m z.1 Y.upper.1 W')
    (h1 : TwoInput X.corner Y.corner (windowAt i X.upper.1) (windowAt i z.1)
      (windowAt i Y.upper.1) (W i) (W (i + 1)) (W' i) (W' (i + 1)))
    (hv : Vanishes m X.upper.1 z.1 W ∨ Vanishes m z.1 Y.upper.1 W') :
    termOut S i X Y (fun t => W t + W' t) E = 0 := by
  have h := outOK_twoInput hP hP' h1
  have hX : X.corner = .south := h1.1
  rw [hX] at h1
  have hxz : X.upper.1.card = z.1.card := X.upper.card.trans z.card.symm
  have hzy : z.1.card = Y.upper.1.card := z.card.trans Y.upper.card.symm
  by_cases hb : Borderline (gapI (windowAt i X.upper.1) (windowAt i z.1))
      (gapJ (windowAt i X.upper.1) (windowAt i z.1)) (W i) (W (i + 1))
      (gapI (windowAt i z.1) (windowAt i Y.upper.1))
      (gapJ (windowAt i z.1) (windowAt i Y.upper.1)) (W' i) (W' (i + 1)) Y.corner
  · have hlow : X.lower = X.upper := by
      refine Subtype.ext ?_
      show Corner.lowerState i X.upper.1 X.corner = _
      rw [hX]; rfl
    have hbal := balanced_borderline (hX ▸ fitsWindow_upper X) (fitsWindow_upper Y)
      (hP'.balanced i) hb
    have hoI := outWeight_left h
    have hoJ := outWeight_right h
    rw [hX] at hoI hoJ
    push_cast at hoI hoJ
    have ew : windowAt i Y.lower.1 = leftWindow Y.corner (windowAt i Y.upper.1) :=
      OutOK.window_lower Y
    rw [← ew] at hbal
    simp only [Balanced, gapI, gapJ, atMid_windowAt,
      show ∀ w, (windowAt i w).above = countFrom w (i + 1) from fun _ => rfl, ← hoI, ← hoJ] at hbal
    set V := fun t => outWeight i X Y (fun t => W t + W' t) t - W t with hV
    have hge : ∀ t, W t ≤ outWeight i X Y (fun t => W t + W' t) t := fun t => by
      by_cases ht : t = i
      · subst ht; omega
      by_cases ht' : t = i + 1
      · subst ht'; omega
      simp [outWeight, ht, ht']
    have hVle : ∀ t, |countFrom z.1 t - countFrom Y.lower.1 t| ≤ (V t : ℤ) := fun t => by
      rw [hV, Nat.cast_sub (hge t)]
      by_cases ht : t = i
      · subst ht; rw [abs_le]; omega
      by_cases ht' : t = i + 1
      · subst ht'; rw [abs_le]; omega
      rw [OutOK.countFrom_lower Y ht ht']
      simpa [outWeight, ht, ht'] using hP'.min_le t
    have hsum : (fun t => W t + V t) = outWeight i X Y fun t => W t + W' t :=
      funext fun t => Nat.add_sub_cancel' (hge t)
    refine termOut_eq_zero (hsum ▸ ?_)
    rw [hlow]
    rcases hv with hv | hv
    · exact hv.add_right X.upper.le z.le hxz hP.min_le hVle
    · refine (vanishes_transfer X.2.1.1 X.2.1.2 (P := z.1) (Q := Y.lower.1) (W' := V)
        (fun t ht ht' => ?_) (fun L R hk => ?_) hv).add_left z.le Y.lower.le
        (z.card.trans Y.lower.card.symm) hP.min_le hVle
      · exact ⟨rfl, OutOK.countFrom_lower Y ht ht', by simp [hV, outWeight, ht, ht']⟩
      · rw [hV, Nat.cast_sub (hge i), Nat.cast_sub (hge (i + 1)), hoI, hoJ, OutOK.window_lower]
        exact killed_borderline (bits_windowAt _ _) (bits_windowAt _ _) (hX ▸ fitsWindow_upper X)
          (fitsWindow_upper Y) (hP'.balanced i) hb hk
  · have hvt : Vanishes m X.upper.1 Y.upper.1 fun t => W t + W' t :=
      hv.elim (fun hv => hv.add_right X.upper.le z.le hxz hP.min_le hP'.min_le)
        fun hv => hv.add_left z.le Y.upper.le hzy hP.min_le hP'.min_le
    refine termOut_eq_zero (vanishes_transfer X.2.1.1 X.2.1.2 (fun t ht ht' => ?_)
      (fun L R hk => ?_) hvt)
    · exact ⟨OutOK.countFrom_lower X ht ht', OutOK.countFrom_lower Y ht ht', by
        simp [outWeight, ht, ht']⟩
    · rw [OutOK.window_lower, OutOK.window_lower, outWeight_left h, outWeight_right h, hX]
      push_cast at hk ⊢
      exact dead_twoInput (bits_windowAt _ _) (bits_windowAt _ _) (hX ▸ fitsWindow_upper X)
        (hP.balanced i) (hP'.balanced i) h1 hb hk

end BorderedKnot.CrossingLocal
