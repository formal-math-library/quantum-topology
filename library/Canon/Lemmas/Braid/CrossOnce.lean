import Canon.Lemmas.Braid.StrandCrossing
import Canon.Lemmas.Garside.Inversion

/-!
# Words whose strands cross at most once

Seen from the front, two strands of the geometric braid of a word (`Braid.strand`) cross at the
depths at which they have the same first coordinate. This file shows that any two strands of a
word cross at most once exactly when the word is as short as its permutation allows: the
permutation of the strands has as many inversions as the word has letters.

## Main results

* `Braid.strand_cons_re_eq_iff`: the crossings of the word `a :: w` are the crossing of the
  letter `a` and the crossings of `w`, one unit lower.
* `Braid.crossOnce_cons_iff`: the strands of `a :: w` cross at most once exactly when those of
  `w` do and the two strands of `w` that start in the two slots of `a` do not cross.
* `Braid.strandPerm_lt_iff_of_crossOnce`: if the strands cross at most once, two strands keep
  their order exactly when they do not cross.
* `Braid.crossOnce_iff_invCount_strandPerm`: the strands cross at most once exactly when the
  number of inversions of the permutation of the strands is the number of letters.
-/

namespace Braid

open BraidGroup (adjSwap)

/-- At and above the top two distinct strands of a word have different first coordinates. -/
theorem strand_re_ne_of_nonpos {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k k' : Fin n}
    (hk : k ≠ k') {t : ℝ} (ht : t ≤ 0) : (strand w k t).re ≠ (strand w k' t).re := by
  rw [strand_of_nonpos w k ht, strand_of_nonpos w k' ht, Complex.natCast_re, Complex.natCast_re]
  exact fun h => hk (Fin.ext (Nat.cast_injective h))

/-- The depths at which two distinct strands of the word `a :: w` have the same first
coordinate: the depth `1 / 2` if the letter `a` exchanges the two strands, and the depths below
`1` at which the strands of `w` that continue them have the same first coordinate. -/
theorem strand_cons_re_eq_iff {n : ℕ} (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    {k k' : Fin n} (hk : k ≠ k') (t : ℝ) :
    (strand (a :: w) k t).re = (strand (a :: w) k' t).re ↔
      t = 1 / 2 ∧ (k.val = a.1.val ∧ k'.val = a.1.val + 1 ∨
        k.val = a.1.val + 1 ∧ k'.val = a.1.val) ∨
      1 < t ∧ (strand w (adjSwap n a.1 k) (t - 1)).re =
        (strand w (adjSwap n a.1 k') (t - 1)).re := by
  rcases le_or_gt t 1 with ht | ht
  · rw [strand_cons_of_le a w k ht, strand_cons_of_le a w k' ht, halfTurn_re_eq_iff a hk t]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h (not_lt.2 ht)
  · rw [strand_cons, strand_cons, if_neg (not_le.2 ht), if_neg (not_le.2 ht)]
    constructor
    · exact fun h => Or.inr ⟨ht, h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · rw [h] at ht
        norm_num at ht
      · exact h

/-- Any two strands of the word `a :: w` cross at most once in the picture exactly when any two
strands of `w` do and the two strands of `w` that start in the two slots of the letter `a` do not
cross. -/
theorem crossOnce_cons_iff {m : ℕ} (a : Fin m × Bool) (w : List (Fin m × Bool)) :
    (∀ k k' : Fin (m + 1), k ≠ k' →
      {t : ℝ | (strand (n := m + 1) (a :: w) k t).re =
        (strand (n := m + 1) (a :: w) k' t).re}.Subsingleton) ↔
      (∀ k k' : Fin (m + 1), k ≠ k' →
        {t : ℝ | (strand (n := m + 1) w k t).re =
          (strand (n := m + 1) w k' t).re}.Subsingleton) ∧
      ∀ t : ℝ, (strand (n := m + 1) w a.1.castSucc t).re ≠
        (strand (n := m + 1) w a.1.succ t).re := by
  have hs : ∀ u : Fin (m + 1), adjSwap (m + 1) a.1 (adjSwap (m + 1) a.1 u) = u :=
    fun u => Equiv.swap_apply_self _ _ _
  have hic : adjSwap (m + 1) a.1 a.1.castSucc = a.1.succ := Equiv.swap_apply_left _ _
  have his : adjSwap (m + 1) a.1 a.1.succ = a.1.castSucc := Equiv.swap_apply_right _ _
  have hne : a.1.castSucc ≠ a.1.succ := Fin.castSucc_lt_succ.ne
  have hlift : ∀ u u' : Fin (m + 1), u ≠ u' → ∀ t : ℝ,
      (strand (n := m + 1) w u t).re = (strand (n := m + 1) w u' t).re →
        0 < t ∧ (strand (n := m + 1) (a :: w) (adjSwap (m + 1) a.1 u) (t + 1)).re =
          (strand (n := m + 1) (a :: w) (adjSwap (m + 1) a.1 u') (t + 1)).re := by
    intro u u' hu t ht
    have h0 : 0 < t := by
      by_contra h
      exact strand_re_ne_of_nonpos (n := m + 1) w hu (not_lt.1 h) ht
    refine ⟨h0, ?_⟩
    have h1 : (1 : ℝ) ≤ t + 1 := by linarith
    rw [strand_cons_of_one_le (n := m + 1) a w _ h1, strand_cons_of_one_le (n := m + 1) a w _ h1,
      hs, hs, add_sub_cancel_right]
    exact ht
  constructor
  · intro hO
    refine ⟨fun u u' hu t ht t' ht' => ?_, fun t ht => ?_⟩
    · have hkk : adjSwap (m + 1) a.1 u ≠ adjSwap (m + 1) a.1 u' :=
        fun h => hu ((adjSwap (m + 1) a.1).injective h)
      have := hO _ _ hkk (hlift u u' hu t ht).2 (hlift u u' hu t' ht').2
      linarith
    · obtain ⟨h0, h1⟩ := hlift _ _ hne t ht
      rw [hic, his] at h1
      have h2 : (strand (n := m + 1) (a :: w) a.1.succ (1 / 2)).re =
          (strand (n := m + 1) (a :: w) a.1.castSucc (1 / 2)).re := by
        rw [strand_cons_re_eq_iff (n := m + 1) a w hne.symm]
        exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
      have := hO _ _ hne.symm h1 h2
      linarith
  · rintro ⟨hO, hX⟩ k k' hk t ht t' ht'
    rw [Set.mem_ofPred_eq, strand_cons_re_eq_iff (n := m + 1) a w hk] at ht ht'
    have hkk : adjSwap (m + 1) a.1 k ≠ adjSwap (m + 1) a.1 k' :=
      fun h => hk ((adjSwap (m + 1) a.1).injective h)
    have hpair : (k.val = a.1.val ∧ k'.val = a.1.val + 1 ∨
        k.val = a.1.val + 1 ∧ k'.val = a.1.val) → ∀ x : ℝ,
          (strand (n := m + 1) w (adjSwap (m + 1) a.1 k) x).re ≠
            (strand (n := m + 1) w (adjSwap (m + 1) a.1 k') x).re := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) x hx
      · have e1 : adjSwap (m + 1) a.1 k = a.1.succ :=
          Fin.ext (by rw [adjSwap_val_left (n := m + 1) a.1 h1]; rfl)
        have e2 : adjSwap (m + 1) a.1 k' = a.1.castSucc :=
          Fin.ext (by rw [adjSwap_val_right (n := m + 1) a.1 h2]; rfl)
        rw [e1, e2] at hx
        exact hX x hx.symm
      · have e1 : adjSwap (m + 1) a.1 k = a.1.castSucc :=
          Fin.ext (by rw [adjSwap_val_right (n := m + 1) a.1 h1]; rfl)
        have e2 : adjSwap (m + 1) a.1 k' = a.1.succ :=
          Fin.ext (by rw [adjSwap_val_left (n := m + 1) a.1 h2]; rfl)
        rw [e1, e2] at hx
        exact hX x hx
    rcases ht with ⟨rfl, hp⟩ | ⟨-, h2⟩
    · rcases ht' with ⟨rfl, -⟩ | ⟨-, h2'⟩
      · rfl
      · exact absurd h2' (hpair hp _)
    · rcases ht' with ⟨rfl, hp⟩ | ⟨-, h2'⟩
      · exact absurd h2 (hpair hp _)
      · have := hO _ _ hkk h2 h2'
        linarith

/-- In a word any two strands of which cross at most once in the picture, two strands arrive in
the order in which they start exactly when they do not cross. -/
theorem strandPerm_lt_iff_of_crossOnce {m : ℕ} (w : List (Fin m × Bool))
    (hO : ∀ k k' : Fin (m + 1), k ≠ k' →
      {t : ℝ | (strand (n := m + 1) w k t).re =
        (strand (n := m + 1) w k' t).re}.Subsingleton)
    {k k' : Fin (m + 1)} (hk : k < k') :
    strandPerm (n := m + 1) w k < strandPerm (n := m + 1) w k' ↔
      ∀ t : ℝ, (strand (n := m + 1) w k t).re ≠ (strand (n := m + 1) w k' t).re := by
  induction w generalizing k k' with
  | nil =>
    have h1 : strandPerm (n := m + 1) [] = 1 := rfl
    simp only [h1, Equiv.Perm.coe_one, id_eq, hk, true_iff]
    exact fun t => strand_re_ne_of_nonpos (n := m + 1) [] hk.ne (t := 0) le_rfl
  | cons a w ih =>
    obtain ⟨hO', hX⟩ := (crossOnce_cons_iff a w).1 hO
    rw [strandPerm_cons (n := m + 1), Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases hp : k = a.1.castSucc ∧ k' = a.1.succ
    · obtain ⟨rfl, rfl⟩ := hp
      have hic : adjSwap (m + 1) a.1 a.1.castSucc = a.1.succ := Equiv.swap_apply_left _ _
      have his : adjSwap (m + 1) a.1 a.1.succ = a.1.castSucc := Equiv.swap_apply_right _ _
      rw [hic, his]
      have h1 : strandPerm (n := m + 1) w a.1.castSucc < strandPerm (n := m + 1) w a.1.succ :=
        (ih hO' hk).2 hX
      constructor
      · intro h
        exact absurd h1 (lt_asymm h)
      · intro h
        exfalso
        apply h (1 / 2)
        rw [strand_cons_re_eq_iff (n := m + 1) a w hk.ne]
        exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · have hlt : adjSwap (m + 1) a.1 k < adjSwap (m + 1) a.1 k' :=
        Garside.Perm.adjSwap_lt_adjSwap hk hp
      rw [ih hO' hlt]
      constructor
      · intro h t ht
        rw [strand_cons_re_eq_iff (n := m + 1) a w hk.ne] at ht
        rcases ht with ⟨-, h1 | h1⟩ | ⟨-, h2⟩
        · exact hp ⟨Fin.ext h1.1, Fin.ext h1.2⟩
        · have := Fin.lt_def.1 hk
          omega
        · exact h _ h2
      · intro h t ht
        have h0 : 0 < t := by
          by_contra h0
          exact strand_re_ne_of_nonpos (n := m + 1) w hlt.ne (not_lt.1 h0) ht
        apply h (t + 1)
        rw [strand_cons_re_eq_iff (n := m + 1) a w hk.ne]
        exact Or.inr ⟨by linarith, by rwa [add_sub_cancel_right]⟩

/-- Any two strands of a word cross at most once in the picture exactly when the permutation of
the strands has as many inversions as the word has letters. -/
theorem crossOnce_iff_invCount_strandPerm {m : ℕ} (w : List (Fin m × Bool)) :
    (∀ k k' : Fin (m + 1), k ≠ k' →
      {t : ℝ | (strand (n := m + 1) w k t).re =
        (strand (n := m + 1) w k' t).re}.Subsingleton) ↔
      Garside.Perm.invCount (strandPerm (n := m + 1) w) = w.length := by
  have hle : ∀ w : List (Fin m × Bool),
      Garside.Perm.invCount (strandPerm (n := m + 1) w) ≤ w.length := by
    intro w
    induction w with
    | nil =>
      have h1 : strandPerm (n := m + 1) [] = 1 := rfl
      rw [h1, Garside.Perm.invCount_one, List.length_nil]
    | cons a w ih =>
      rw [strandPerm_cons (n := m + 1), List.length_cons]
      exact le_trans (Garside.Perm.invCount_mul_adjSwap_le _ _) (Nat.succ_le_succ ih)
  induction w with
  | nil =>
    have h1 : strandPerm (n := m + 1) [] = 1 := rfl
    simp only [h1, Garside.Perm.invCount_one, List.length_nil, iff_true]
    intro k k' hk t ht
    exact absurd ht (strand_re_ne_of_nonpos (n := m + 1) [] hk (t := 0) le_rfl)
  | cons a w ih =>
    have e : adjSwap (m + 1) a.1 = Garside.Perm.adjSwap a.1 := rfl
    rw [crossOnce_cons_iff, strandPerm_cons (n := m + 1), List.length_cons, e]
    constructor
    · rintro ⟨hO, hX⟩
      have h1 := (strandPerm_lt_iff_of_crossOnce w hO (Fin.castSucc_lt_succ (i := a.1))).2 hX
      rw [Garside.Perm.invCount_mul_adjSwap_of_lt h1, ih.1 hO]
    · intro h
      rcases lt_trichotomy (strandPerm (n := m + 1) w a.1.castSucc)
        (strandPerm (n := m + 1) w a.1.succ) with h1 | h1 | h1
      · have h2 := Garside.Perm.invCount_mul_adjSwap_of_lt h1
        have hO := ih.2 (by omega)
        exact ⟨hO, (strandPerm_lt_iff_of_crossOnce w hO Fin.castSucc_lt_succ).1 h1⟩
      · exact absurd ((strandPerm (n := m + 1) w).injective h1) Fin.castSucc_lt_succ.ne
      · have h2 := Garside.Perm.invCount_mul_adjSwap_of_gt h1
        have := hle w
        omega

end Braid
