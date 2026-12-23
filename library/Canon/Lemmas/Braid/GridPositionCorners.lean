import Canon.Lemmas.Braid.GridPositionRadius

/-!
# The corners of the rectilinear closed braid of a word

The loop of configurations `Braid.GridPosition.radius`, `Braid.GridPosition.height` of a braid
word has, on every turn, `w.length + 3` horizontal parts per strand.  This file computes the
points at which these parts begin and end.

## Main results

* `Braid.GridPosition.corner_lo`: at the beginning of the horizontal part number `u` the strand
  `a` is at the point `(col a u, row a u)`, at height zero.
* `Braid.GridPosition.corner_hi`: at the end of the horizontal part number `u`, when it is not
  the last of the turn, the strand is at the point `(col a (u + 1), row a u)`, at height zero.
* `Braid.GridPosition.corner_last`: at the end of the last horizontal part of a turn the strand
  `a` is on the first vertical part of the strand that continues it.
-/

namespace Braid

namespace GridPosition

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {NP : ℕ} {δ : ℝ}

/-! ### The corners of the horizontal parts -/

/-- The beginning of a horizontal part lies on the first turn. -/
theorem ulo_mem_firstTurn (hNP : NP ≤ w.length) (a : Fin n) {u : ℕ} (hu : u < w.length + 3) :
    ulo w NP a u ∈ Set.Icc 0 (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hhalf := arctan_half_lt
  have hhalf0 := arctan_half_pos
  rcases lt_trichotomy u NP with h | rfl | h
  · rw [ulo_of_lt w h]
    have h1 := jlo_pos (NP := NP) w (show u ≤ w.length by omega) a
    have h2 := jlo_lt_jhi w hNP (show u ≤ w.length by omega) a
    have h3 := jhi_lt_two_pi (NP := NP) (k := u) w a
    exact ⟨h1.le, by linarith⟩
  · rw [ulo_top]
    exact ⟨by linarith, by linarith⟩
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
    · rw [ulo_bottom]
      have h1 := arctan_kappa_pos n NP w.length
      have h2 := Real.arctan_lt_pi_div_two (kappa n NP w.length)
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
      rw [ulo_of_ge w (by omega)]
      have h1 := jlo_pos (NP := NP) w (show k ≤ w.length by omega) a
      have h2 := jlo_lt_jhi w hNP (show k ≤ w.length by omega) a
      have h3 := jhi_lt_two_pi (NP := NP) (k := k) w a
      exact ⟨h1.le, by linarith⟩

/-- The end of a horizontal part lies on the first turn. -/
theorem uhi_mem_firstTurn (hNP : NP ≤ w.length) (a : Fin n) {u : ℕ} (hu : u < w.length + 3) :
    uhi w NP a u ∈ Set.Icc 0 (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hhalf := arctan_half_lt
  have hhalf0 := arctan_half_pos
  rcases lt_trichotomy u NP with h | rfl | h
  · rw [uhi_of_lt w h]
    have h1 := jlo_pos (NP := NP) w (show u ≤ w.length by omega) a
    have h2 := jlo_lt_jhi w hNP (show u ≤ w.length by omega) a
    have h3 := jhi_lt_two_pi (NP := NP) (k := u) w a
    exact ⟨by linarith, h3.le⟩
  · rw [uhi_top]
    exact ⟨by linarith, by linarith⟩
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
    · rw [uhi_bottom]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
      rw [uhi_of_ge w (by omega)]
      have h1 := jlo_pos (NP := NP) w (show k ≤ w.length by omega) a
      have h2 := jlo_lt_jhi w hNP (show k ≤ w.length by omega) a
      have h3 := jhi_lt_two_pi (NP := NP) (k := k) w a
      exact ⟨by linarith, h3.le⟩

/-- The corner at the beginning of a horizontal part. -/
theorem corner_lo (hNP : NP ≤ w.length) (hδ : IsMargin w NP δ) (a : Fin n) {u : ℕ}
    (hu : u < w.length + 3) :
    radius w NP a (ulo w NP a u) * Real.cos (ulo w NP a u) = col w NP a u ∧
      radius w NP a (ulo w NP a u) * Real.sin (ulo w NP a u) = row w NP a u ∧
      height w NP δ a (ulo w NP a u) = 0 := by
  have hpi := Real.pi_pos
  have hhalf := arctan_half_lt
  have hhalf0 := arctan_half_pos
  have h45 := arctan_half_lt_four_fifths
  have hκ := kappa_pos n NP w.length
  have hmem := ulo_mem_firstTurn w hNP a hu
  refine ⟨?_, ?_, by rw [height_eq hδ a hmem, zfun_ulo hδ a hu]⟩
  · rcases lt_trichotomy u NP with h | rfl | h
    · have hk : u ≤ w.length := by omega
      have hs : scale w NP a (jlo w NP u a) = invLev w NP u a :=
        scale_of_between w hNP hk a
          (fun k' hk' => (jhi_lt_jlo_of_lt w hNP hk' hk a a).le) le_rfl
      have h1 := jlo_lt_jhi w hNP hk a
      have h2 := jhi_le_of_lt w h a
      rw [ulo_of_lt w h, radius_mul_cos_P w hNP a (jlo_pos w hk a).le (by linarith), hs,
        col_of_le w h.le]
    · rw [ulo_top] at hmem ⊢
      rw [radius_mul_cos w hNP a hmem, scale_middle w hNP a (by linarith) (by linarith),
        (GridProfile.profile_corner_one hκ).1, mul_one, col_of_le w le_rfl]
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
      · have h1 := arctan_kappa_pos n NP w.length
        have h2 := Real.arctan_lt_pi_div_two (kappa n NP w.length)
        rw [ulo_bottom] at hmem ⊢
        rw [radius_mul_cos w hNP a hmem, scale_middle w hNP a (by linarith) (by linarith),
          (GridProfile.profile_corner_three hκ).1, col_bottom]
        ring
      · obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
        have hk : NP ≤ k := by omega
        have hk' : k ≤ w.length := by omega
        have hs : scale w NP a (jlo w NP k a) = invLev w NP k a :=
          scale_of_between w hNP hk' a
            (fun k' hkk' => (jhi_lt_jlo_of_lt w hNP hkk' hk' a a).le) le_rfl
        have h1 := jlo_lt_jhi w hNP hk' a
        have h2 := le_jlo_of_le w hk hk' a
        have h3 := jhi_lt_two_pi (NP := NP) (k := k) w a
        rw [ulo_of_ge w hk, radius_mul_cos_M w hNP a (by linarith) (by linarith), hs,
          col_of_ge w hk]
  · rcases lt_trichotomy u NP with h | rfl | h
    · have hk : u ≤ w.length := by omega
      have hs : scale w NP a (jlo w NP u a) = invLev w NP u a :=
        scale_of_between w hNP hk a
          (fun k' hk' => (jhi_lt_jlo_of_lt w hNP hk' hk a a).le) le_rfl
      have h1 := jlo_lt_jhi w hNP hk a
      have h2 := jhi_le_of_lt w h a
      rw [ulo_of_lt w h, radius_mul_sin_P w hNP a (jlo_pos w hk a).le (by linarith), hs,
        tan_jlo_of_lt w h, two_zpow_loExp_div, row_of_lt w h]
    · rw [ulo_top] at hmem ⊢
      rw [radius_mul_sin w hNP a hmem, scale_middle w hNP a (by linarith) (by linarith),
        (GridProfile.profile_corner_one hκ).2, mul_one, row_top]
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
      · have h1 := arctan_kappa_pos n NP w.length
        have h2 := Real.arctan_lt_pi_div_two (kappa n NP w.length)
        rw [ulo_bottom] at hmem ⊢
        rw [radius_mul_sin w hNP a hmem, scale_middle w hNP a (by linarith) (by linarith),
          (GridProfile.profile_corner_three hκ).2, row_bottom]
        ring
      · obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
        have hk : NP ≤ k := by omega
        have hk' : k ≤ w.length := by omega
        have hs : scale w NP a (jlo w NP k a) = invLev w NP k a :=
          scale_of_between w hNP hk' a
            (fun k' hkk' => (jhi_lt_jlo_of_lt w hNP hkk' hk' a a).le) le_rfl
        have h1 := jlo_lt_jhi w hNP hk' a
        have h2 := le_jlo_of_le w hk hk' a
        have h3 := jhi_lt_two_pi (NP := NP) (k := k) w a
        rw [ulo_of_ge w hk, radius_mul_sin_M w hNP a (by linarith) (by linarith), hs,
          tan_jlo_of_le w hk, neg_div, two_zpow_loExp_div, row_of_ge w hk]
        ring

/-- The corner at the end of a horizontal part that is not the last of its turn. -/
theorem corner_hi (hNP : NP ≤ w.length) (hδ : IsMargin w NP δ) (a : Fin n) {u : ℕ}
    (hu : u + 1 < w.length + 3) :
    radius w NP a (uhi w NP a u) * Real.cos (uhi w NP a u) = col w NP a (u + 1) ∧
      radius w NP a (uhi w NP a u) * Real.sin (uhi w NP a u) = row w NP a u ∧
      height w NP δ a (uhi w NP a u) = 0 := by
  have hpi := Real.pi_pos
  have hhalf := arctan_half_lt
  have hhalf0 := arctan_half_pos
  have h45 := arctan_half_lt_four_fifths
  have hκ := kappa_pos n NP w.length
  have hu' : u < w.length + 3 := by omega
  have hmem := uhi_mem_firstTurn w hNP a hu'
  refine ⟨?_, ?_, by rw [height_eq hδ a hmem, zfun_uhi hδ a hu']⟩
  · rcases lt_trichotomy u NP with h | rfl | h
    · have hk : u ≤ w.length := by omega
      have hs : scale w NP a (uhi w NP a u) = invLev w NP (u + 1) a :=
        scale_of_over_P w hNP a h le_rfl (uhi_lt_ulo_succ w hNP a hu).le
      have h1 := jlo_lt_jhi w hNP hk a
      have h2 := jhi_le_of_lt w h a
      have h0 := jlo_pos (NP := NP) w hk a
      rw [uhi_of_lt w h] at hs ⊢
      rw [radius_mul_cos_P w hNP a (by linarith) (by linarith), hs, col_of_le w h]
    · rw [uhi_top] at hmem ⊢
      rw [radius_mul_cos w hNP a hmem, scale_middle w hNP a (by linarith) (by linarith),
        (GridProfile.profile_corner_two hκ).1, col_bottom]
      ring
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
      · rw [uhi_bottom] at hmem ⊢
        rw [radius_mul_cos w hNP a hmem, scale_middle w hNP a (by linarith) (by linarith),
          (GridProfile.profile_corner_four hκ).1, col_of_ge w le_rfl]
        ring
      · obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
        have hk : NP ≤ k := by omega
        have hk' : k + 1 ≤ w.length := by omega
        have hs : scale w NP a (jhi w NP k a) = invLev w NP (k + 1) a :=
          scale_of_succ w hNP hk' a le_rfl (jhi_lt_jlo_succ w hk' a a).le
        have h1 := jlo_lt_jhi w hNP (show k ≤ w.length by omega) a
        have h2 := le_jlo_of_le w hk (show k ≤ w.length by omega) a
        have h3 := jhi_lt_two_pi (NP := NP) (k := k) w a
        rw [uhi_of_ge w hk, radius_mul_cos_M w hNP a (by linarith) (by linarith), hs,
          show k + 2 + 1 = (k + 1) + 2 by ring, col_of_ge w (show NP ≤ k + 1 by omega)]
  · rcases lt_trichotomy u NP with h | rfl | h
    · have hk : u ≤ w.length := by omega
      have hs : scale w NP a (uhi w NP a u) = invLev w NP (u + 1) a :=
        scale_of_over_P w hNP a h le_rfl (uhi_lt_ulo_succ w hNP a hu).le
      have h1 := jlo_lt_jhi w hNP hk a
      have h2 := jhi_le_of_lt w h a
      have h0 := jlo_pos (NP := NP) w hk a
      rw [uhi_of_lt w h] at hs ⊢
      rw [radius_mul_sin_P w hNP a (by linarith) (by linarith), hs, tan_jhi_of_lt w h,
        two_zpow_hiExp_div, row_of_lt w h]
    · rw [uhi_top] at hmem ⊢
      rw [radius_mul_sin w hNP a hmem, scale_middle w hNP a (by linarith) (by linarith),
        (GridProfile.profile_corner_two hκ).2, mul_one, row_top]
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
      · rw [uhi_bottom] at hmem ⊢
        rw [radius_mul_sin w hNP a hmem, scale_middle w hNP a (by linarith) (by linarith),
          (GridProfile.profile_corner_four hκ).2, row_bottom]
        ring
      · obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
        have hk : NP ≤ k := by omega
        have hk' : k + 1 ≤ w.length := by omega
        have hs : scale w NP a (jhi w NP k a) = invLev w NP (k + 1) a :=
          scale_of_succ w hNP hk' a le_rfl (jhi_lt_jlo_succ w hk' a a).le
        have h1 := jlo_lt_jhi w hNP (show k ≤ w.length by omega) a
        have h2 := le_jlo_of_le w hk (show k ≤ w.length by omega) a
        have h3 := jhi_lt_two_pi (NP := NP) (k := k) w a
        rw [uhi_of_ge w hk, radius_mul_sin_M w hNP a (by linarith) (by linarith), hs,
          tan_jhi_of_le w hk, neg_div, two_zpow_hiExp_div, row_of_ge w hk]
        ring

/-- The corner at the end of the last horizontal part of a turn. -/
theorem corner_last (hNP : NP ≤ w.length) (hδ : IsMargin w NP δ) (a : Fin n) :
    radius w NP a (uhi w NP a (w.length + 2)) * Real.cos (uhi w NP a (w.length + 2)) =
        col w NP (strandPerm w a) 0 ∧
      radius w NP a (uhi w NP a (w.length + 2)) * Real.sin (uhi w NP a (w.length + 2)) =
        row w NP a (w.length + 2) ∧
      height w NP δ a (uhi w NP a (w.length + 2)) = 0 := by
  have hhalf := arctan_half_lt
  have h45 := arctan_half_lt_four_fifths
  have hu : w.length + 2 < w.length + 3 := by omega
  have hmem := uhi_mem_firstTurn w hNP a hu
  have hs : scale w NP a (jhi w NP w.length a) = invLev w NP (w.length + 1) a :=
    scale_of_ge_last w hNP a le_rfl
  have h1 := jlo_lt_jhi w hNP (le_refl w.length) a
  have h2 := le_jlo_of_le w hNP (le_refl w.length) a
  have h3 := jhi_lt_two_pi (NP := NP) (k := w.length) w a
  refine ⟨?_, ?_, by rw [height_eq hδ a hmem, zfun_uhi hδ a hu]⟩
  · rw [uhi_of_ge w hNP, radius_mul_cos_M w hNP a (by linarith) (by linarith), hs,
      col_zero_strandPerm]
  · rw [uhi_of_ge w hNP, radius_mul_sin_M w hNP a (by linarith) (by linarith), hs,
      tan_jhi_of_le w hNP, neg_div, two_zpow_hiExp_div, row_of_ge w hNP]
    ring

end GridPosition

end Braid
