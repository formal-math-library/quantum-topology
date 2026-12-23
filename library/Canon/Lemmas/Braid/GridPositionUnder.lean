import Canon.Lemmas.Braid.GridPositionRadius
import Canon.Lemmas.Braid.GridPositionRows
import Canon.Lemmas.Braid.GridPositionJog

/-!
# The rectilinear closed braid of a word: the horizontal parts

On a horizontal part of a strand of the rectilinear closed braid of a word, seen from above, the
ordinate of the strand stays closer to the ordinate of this part than to the ordinate of any
other horizontal part, the abscissa moves strictly monotonically from the abscissa of the
vertical part before it to that of the vertical part after it, and the strand is below the
level of the picture.

## Main results

* `Braid.GridPosition.under_inward`, `Braid.GridPosition.under_outward`: the ordinate and the
  abscissa of a strand during the jog of an inward and of an outward step.
* `Braid.GridPosition.under`, `Braid.GridPosition.under_last`: the horizontal parts of a turn.
-/

namespace Braid

namespace GridPosition

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {NP : ℕ} {δ : ℝ}

/-! ### The horizontal parts -/

/-- On the first turn the height of a strand is negative inside a horizontal part. -/
theorem height_neg_of_mem_Ioo (hδ : IsMargin w NP δ) (a : Fin n) {u : ℕ}
    (hu : u < w.length + 3) {θ : ℝ} (hθ : θ ∈ Set.Ioo (ulo w NP a u) (uhi w NP a u))
    (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi) : height w NP δ a θ < 0 := by
  rw [height_eq hδ a ⟨h0, h1⟩]
  exact zfun_neg hδ a hu hθ.1 hθ.2

/-- During the jog of an inward step the ordinate of the strand stays closer to the ordinate of
the jog than to any other ordinate, and its abscissa decreases. -/
theorem under_inward (hNP : NP ≤ w.length) (a : Fin n) {u : ℕ} (hu : u < NP) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (jlo w NP u a) (jhi w NP u a)) :
    (∀ a' u', u' < w.length + 3 → row w NP a' u' ≠ row w NP a u →
      |radius w NP a θ * Real.sin θ - row w NP a u| <
        |radius w NP a θ * Real.sin θ - row w NP a' u'|) ∧
    deriv (fun t => radius w NP a t * Real.cos t) θ < 0 := by
  have h0 : 0 < θ := (jlo_pos w (by omega) a).trans hθ.1
  have h1 : θ < Real.arctan (4 / 5) :=
    hθ.2.trans_le ((jhi_le_of_lt w hu a).trans arctan_half_lt_four_fifths.le)
  obtain ⟨j1, j2, j3⟩ := jog_inward w hNP hu a hθ
  refine ⟨fun a' u' hu' hrow => ?_, ?_⟩
  · rw [radius_mul_sin_P w hNP a h0.le h1.le]
    refine abs_sub_row_lt_of_inward w hNP hu ?_ ?_ hu' hrow
    · rw [row_of_lt w hu a]
      exact j1
    · rw [row_of_lt w hu a]
      exact j2
  · rw [deriv_radius_mul_cos_P w hNP a h0 h1]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos j3) (pow_pos (scale_pos w hNP a θ) 2)

/-- During the jog of an outward step the ordinate of the strand stays closer to the ordinate of
the jog than to any other ordinate, and its abscissa increases. -/
theorem under_outward (hNP : NP ≤ w.length) (a : Fin n) {k : ℕ} (hk : NP ≤ k)
    (hk' : k ≤ w.length) {θ : ℝ} (hθ : θ ∈ Set.Ioo (jlo w NP k a) (jhi w NP k a)) :
    (∀ a' u', u' < w.length + 3 → row w NP a' u' ≠ row w NP a (k + 2) →
      |radius w NP a θ * Real.sin θ - row w NP a (k + 2)| <
        |radius w NP a θ * Real.sin θ - row w NP a' u'|) ∧
    0 < deriv (fun t => radius w NP a t * Real.cos t) θ := by
  have h0 : 2 * Real.pi - Real.arctan (4 / 5) < θ := by
    have e1 := le_jlo_of_le w hk hk' a
    have e2 := arctan_half_lt_four_fifths
    linarith [hθ.1]
  have h1 : θ < 2 * Real.pi := hθ.2.trans (jhi_lt_two_pi w a)
  obtain ⟨j1, j2, j3⟩ := jog_outward w hNP hk hk' a hθ
  rw [neg_div] at j1 j2
  have hκ := kappa_pos n NP w.length
  refine ⟨fun a' u' hu' hrow => ?_, ?_⟩
  · rw [radius_mul_sin_M w hNP a h0.le h1.le]
    refine abs_sub_row_lt_of_outward w hNP hk hk' ?_ ?_ hu' hrow
    · rw [row_of_ge w hk a]
      nlinarith [mul_nonneg hκ.le (sub_nonneg.2 j2)]
    · rw [row_of_ge w hk a]
      nlinarith [mul_nonneg hκ.le (sub_nonneg.2 j1)]
  · rw [deriv_radius_mul_cos_M w hNP a h0 h1]
    exact div_pos (neg_pos.2 (mul_neg_of_pos_of_neg hκ j3)) (pow_pos (scale_pos w hNP a θ) 2)

/-- A horizontal part that is not the last of its turn. -/
theorem under (hNP : NP ≤ w.length) (hδ : IsMargin w NP δ) (a : Fin n) {u : ℕ}
    (hu : u + 1 < w.length + 3) {θ : ℝ} (hθ : θ ∈ Set.Ioo (ulo w NP a u) (uhi w NP a u)) :
    (∀ a' u', u' < w.length + 3 → row w NP a' u' ≠ row w NP a u →
      |radius w NP a θ * Real.sin θ - row w NP a u| <
        |radius w NP a θ * Real.sin θ - row w NP a' u'|) ∧
    0 < (col w NP a (u + 1) - col w NP a u) *
      deriv (fun t => radius w NP a t * Real.cos t) θ ∧
    height w NP δ a θ < 0 := by
  have hpi := Real.pi_pos
  have hhalf := arctan_half_lt
  have hκ := kappa_pos n NP w.length
  rcases lt_trichotomy u NP with h | h | h
  · -- the jog of an inward step
    have hθ' : θ ∈ Set.Ioo (jlo w NP u a) (jhi w NP u a) := by
      rw [ulo_of_lt w h, uhi_of_lt w h] at hθ
      exact hθ
    obtain ⟨hv, hd⟩ := under_inward w hNP a h hθ'
    have h0 : 0 < θ := (jlo_pos w (by omega) a).trans hθ'.1
    have h1 : θ < 2 * Real.pi := hθ'.2.trans (jhi_lt_two_pi w a)
    refine ⟨hv, ?_, height_neg_of_mem_Ioo w hδ a (by omega) hθ h0.le h1.le⟩
    have hc : col w NP a (u + 1) - col w NP a u < 0 := by
      rw [col_of_le w (show u + 1 ≤ NP by omega) a, col_of_le w h.le a]
      have e := inv_strictAnti₀ (invLev_pos w NP u a) (invLev_lt_succ w h a a)
      linarith
    exact mul_pos_of_neg_of_neg hc hd
  · -- the top side of the closing rectangle
    subst h
    have hθ' : θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4) := by
      rw [ulo_top, uhi_top] at hθ
      exact hθ
    have hsc : ∀ t ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4),
        scale w u a t = invLev w u u a :=
      fun t ht => scale_middle w hNP a (by linarith [ht.1]) (by linarith [ht.2])
    obtain ⟨p1, p2⟩ := GridProfile.profile_top hκ hθ'
    have hmem : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
    have hy : radius w u a θ * Real.sin θ = row w u a u := by
      rw [radius_mul_sin w hNP a hmem, p1, mul_one, hsc θ hθ', row_top]
    refine ⟨fun a' u' _ hrow => ?_, ?_, height_neg_of_mem_Ioo w hδ a (by omega) hθ hmem.1 hmem.2⟩
    · rw [hy, sub_self, abs_zero]
      exact abs_pos.2 (sub_ne_zero.2 (Ne.symm hrow))
    · have hev := eventually_radius_eq w hNP a (α := Real.pi / 4) (β := 3 * Real.pi / 4)
        (by positivity) (by linarith) hsc hθ'
      rw [deriv_radius_mul_cos w hev, col_bottom, col_of_le w le_rfl a]
      have hp := inv_pos.2 (invLev_pos w u u a)
      exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hp p2)
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
    · -- the bottom side of the closing rectangle
      have hu' : u = NP + 1 := h'.symm
      subst hu'
      have hθ' : θ ∈ Set.Ioo (Real.pi + Real.arctan (kappa n NP w.length))
          (7 * Real.pi / 4) := by
        rw [ulo_bottom, uhi_bottom] at hθ
        exact hθ
      have hak := arctan_kappa_pos n NP w.length
      have hsc : ∀ t ∈ Set.Ioo (Real.pi + Real.arctan (kappa n NP w.length)) (7 * Real.pi / 4),
          scale w NP a t = invLev w NP NP a :=
        fun t ht => scale_middle w hNP a (by linarith [ht.1]) (by linarith [ht.2])
      obtain ⟨p1, p2⟩ := GridProfile.profile_bottom hκ hθ'
      have hmem : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
      have hy : radius w NP a θ * Real.sin θ = row w NP a (NP + 1) := by
        rw [radius_mul_sin w hNP a hmem, p1, hsc θ hθ', row_bottom]
        ring
      refine ⟨fun a' u' _ hrow => ?_, ?_,
        height_neg_of_mem_Ioo w hδ a (by omega) hθ hmem.1 hmem.2⟩
      · rw [hy, sub_self, abs_zero]
        exact abs_pos.2 (sub_ne_zero.2 (Ne.symm hrow))
      · have hev := eventually_radius_eq w hNP a
          (α := Real.pi + Real.arctan (kappa n NP w.length)) (β := 7 * Real.pi / 4)
          (by linarith) (by linarith) hsc hθ'
        rw [deriv_radius_mul_cos w hev, show NP + 1 + 1 = NP + 2 by ring,
          col_of_ge w le_rfl a, col_bottom]
        have hp := inv_pos.2 (invLev_pos w NP NP a)
        have e := mul_pos hκ hp
        exact mul_pos (by linarith) (mul_pos hp p2)
    · -- the jog of an outward step
      obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
      have hk : NP ≤ k := by omega
      have hk' : k ≤ w.length := by omega
      have hθ' : θ ∈ Set.Ioo (jlo w NP k a) (jhi w NP k a) := by
        rw [ulo_of_ge w hk, uhi_of_ge w hk] at hθ
        exact hθ
      obtain ⟨hv, hd⟩ := under_outward w hNP a hk hk' hθ'
      have h0 : 0 < θ := (jlo_pos w hk' a).trans hθ'.1
      have h1 : θ < 2 * Real.pi := hθ'.2.trans (jhi_lt_two_pi w a)
      refine ⟨hv, ?_, height_neg_of_mem_Ioo w hδ a (by omega) hθ h0.le h1.le⟩
      have hc : 0 < col w NP a (k + 2 + 1) - col w NP a (k + 2) := by
        rw [show k + 2 + 1 = (k + 1) + 2 by ring, col_of_ge w (show NP ≤ k + 1 by omega) a,
          col_of_ge w hk a]
        have e := inv_strictAnti₀ (invLev_pos w NP (k + 1) a) (invLev_succ_lt w hNP hk hk' a a)
        nlinarith
      exact mul_pos hc hd

/-- The last horizontal part of a turn. -/
theorem under_last (hNP : NP ≤ w.length) (hδ : IsMargin w NP δ) (a : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (ulo w NP a (w.length + 2)) (uhi w NP a (w.length + 2))) :
    (∀ a' u', u' < w.length + 3 → row w NP a' u' ≠ row w NP a (w.length + 2) →
      |radius w NP a θ * Real.sin θ - row w NP a (w.length + 2)| <
        |radius w NP a θ * Real.sin θ - row w NP a' u'|) ∧
    0 < (col w NP (strandPerm w a) 0 - col w NP a (w.length + 2)) *
      deriv (fun t => radius w NP a t * Real.cos t) θ ∧
    height w NP δ a θ < 0 := by
  have hκ := kappa_pos n NP w.length
  have hθ' : θ ∈ Set.Ioo (jlo w NP w.length a) (jhi w NP w.length a) := by
    rw [ulo_of_ge w hNP, uhi_of_ge w hNP] at hθ
    exact hθ
  obtain ⟨hv, hd⟩ := under_outward w hNP a hNP le_rfl hθ'
  have h0 : 0 < θ := (jlo_pos w le_rfl a).trans hθ'.1
  have h1 : θ < 2 * Real.pi := hθ'.2.trans (jhi_lt_two_pi w a)
  refine ⟨hv, ?_, height_neg_of_mem_Ioo w hδ a (by omega) hθ h0.le h1.le⟩
  have hc : 0 < col w NP (strandPerm w a) 0 - col w NP a (w.length + 2) := by
    rw [col_zero_strandPerm, col_of_ge w hNP a]
    have e := inv_strictAnti₀ (invLev_pos w NP (w.length + 1) a)
      (invLev_succ_lt w hNP hNP le_rfl a a)
    nlinarith
  exact mul_pos hc hd

end GridPosition

end Braid
