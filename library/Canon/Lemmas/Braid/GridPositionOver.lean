import Canon.Lemmas.Braid.GridPositionRadius
import Canon.Lemmas.Braid.GridPositionRows

/-!
# The rectilinear closed braid of a word: the vertical parts

Between two consecutive horizontal parts, before the first one and after the last one of a
turn, a strand of the rectilinear closed braid of a word runs along a vertical part: its
inverse scale is a constant there, so that its abscissa is that of the profile divided by this
constant and stays closer to the abscissa of the part than to any other abscissa, its ordinate
moves strictly towards the ordinate of the next horizontal part, and its height is positive.

## Main results

* `Braid.GridPosition.over`: a vertical part between two horizontal parts of a turn.
* `Braid.GridPosition.over_first`: the beginning of a turn.
* `Braid.GridPosition.over_last`: the end of a turn.
-/

open scoped Topology

namespace Braid

namespace GridPosition

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {NP : ℕ} {δ : ℝ}

/-! ### The order of the ordinates of consecutive horizontal parts -/

/-- The exponents of the ordinates of the jogs of the inward steps increase from each step to
the next. -/
private theorem rowExp_lt_succ_of_inward {u : ℕ} (hu : u + 1 < NP) (a : Fin n) :
    rowExp w NP u a < rowExp w NP (u + 1) a := by
  unfold rowExp
  rw [if_pos (by omega), if_pos hu]
  have h1 := jogIdx_upper_P w (show u < NP by omega) a
  have h2 := jogIdx_lower_P w hu a
  have hn : (1 : ℤ) ≤ n := by
    have := a.isLt
    omega
  push_cast at h2
  have hJ : (jogIdx w NP u a : ℤ) + 1 ≤ jogIdx w NP (u + 1) a := by linarith
  have key := mul_le_mul_of_nonneg_left hJ (by linarith : (0 : ℤ) ≤ n)
  linarith

/-- The ordinate of the jog of an inward step is below the ordinate of the top side of the
closing rectangle: the exponents compare strictly. -/
private theorem rowExp_lt_neg_levExp_of_inward {u : ℕ} (hu : u < NP) (a : Fin n) :
    rowExp w NP u a < -levExp w NP NP a := by
  unfold rowExp
  rw [if_pos hu]
  have h1 := jogIdx_upper_P w hu a
  have h2 := levExp_upper w NP NP a
  rw [epochExp_eq_of_le le_rfl] at h2
  have hn : (1 : ℤ) ≤ n := by
    have := a.isLt
    omega
  have hu' : (u : ℤ) + 1 ≤ NP := by exact_mod_cast hu
  have h3 := mul_le_mul_of_nonneg_right hu' (by linarith : (0 : ℤ) ≤ n)
  have hJ : (jogIdx w NP u a : ℤ) ≤ (NP : ℤ) * n - 1 := by linarith
  have key := mul_le_mul_of_nonneg_left hJ (by linarith : (0 : ℤ) ≤ n)
  linarith

/-- The ordinates of the jogs of the outward steps, taken positively, decrease from each step
to the next: the exponents compare strictly. -/
private theorem rowExp_succ_lt_of_outward {k : ℕ} (hk : NP ≤ k) (a : Fin n) :
    rowExp w NP (k + 1) a < rowExp w NP k a := by
  unfold rowExp
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 := jogIdx_upper_M w hk a
  have h2 := jogIdx_lower_M w (show NP ≤ k + 1 by omega) a
  have hn : (1 : ℤ) ≤ n := by
    have := a.isLt
    omega
  push_cast at h2
  have hJ : (jogIdx w NP k a : ℤ) + 1 ≤ jogIdx w NP (k + 1) a := by linarith
  have key := mul_le_mul_of_nonneg_left hJ (by linarith : (0 : ℤ) ≤ n)
  linarith

/-- The ordinate of the jog of the first outward step, taken positively, is below the ordinate
of the top side of the closing rectangle: the exponents compare strictly. -/
private theorem rowExp_lt_neg_levExp_of_outward (a : Fin n) :
    rowExp w NP NP a < -levExp w NP NP a := by
  unfold rowExp
  rw [if_neg (lt_irrefl _)]
  have h2 := levExp_upper w NP NP a
  rw [epochExp_eq_of_le le_rfl] at h2
  have hn : (1 : ℤ) ≤ n := by
    have := a.isLt
    omega
  have hJ : (0 : ℤ) ≤ jogIdx w NP NP a := Int.natCast_nonneg _
  have key := mul_nonneg (by linarith : (0 : ℤ) ≤ n) hJ
  linarith

/-- The first horizontal part of a strand lies above the horizontal axis. -/
private theorem row_zero_pos (a : Fin n) : 0 < row w NP a 0 := by
  rcases Nat.eq_zero_or_pos NP with rfl | h
  · rw [row_top]
    exact inv_pos.2 (invLev_pos _ _ _ _)
  · rw [row_of_lt w h]
    positivity

/-- The last horizontal part of a strand lies below the horizontal axis. -/
private theorem row_last_neg (hNP : NP ≤ w.length) (a : Fin n) :
    row w NP a (w.length + 2) < 0 := by
  rw [row_of_ge w hNP]
  have h1 := kappa_pos n NP w.length
  have h2 : (0 : ℝ) < (2 : ℝ) ^ rowExp w NP w.length a := by positivity
  have h3 := mul_pos h1 h2
  linarith

/-! ### The coordinates where the inverse scale is constant -/

/-- On an interval of the first turn on which the inverse scale of a strand is a constant, the
abscissa of the strand and the derivative of its ordinate are those of the profile divided by
this constant. -/
private theorem coords_of_scale_eq (hNP : NP ≤ w.length) (a : Fin n) {α β c θ : ℝ} (hα : 0 ≤ α)
    (hβ : β ≤ 2 * Real.pi) (hc : ∀ t ∈ Set.Ioo α β, scale w NP a t = c)
    (hθ : θ ∈ Set.Ioo α β) :
    radius w NP a θ * Real.cos θ =
        c⁻¹ * (Real.cos θ / GridProfile.profR (kappa n NP w.length) θ) ∧
      deriv (fun t => radius w NP a t * Real.sin t) θ =
        c⁻¹ * deriv (fun t => Real.sin t / GridProfile.profR (kappa n NP w.length) t) θ := by
  refine ⟨?_, deriv_radius_mul_sin w (eventually_radius_eq w hNP a hα hβ hc hθ)⟩
  rw [radius_mul_cos w hNP a ⟨hα.trans hθ.1.le, hθ.2.le.trans hβ⟩, hc θ hθ]

/-! ### The vertical parts -/

/-- A vertical part between two horizontal parts of a turn. -/
theorem over (hNP : NP ≤ w.length) (hδ : IsMargin w NP δ) (a : Fin n) {u : ℕ}
    (hu : u + 1 < w.length + 3) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (uhi w NP a u) (ulo w NP a (u + 1))) :
    (∀ a' u', u' < w.length + 3 → col w NP a' u' ≠ col w NP a (u + 1) →
      |radius w NP a θ * Real.cos θ - col w NP a (u + 1)| <
        |radius w NP a θ * Real.cos θ - col w NP a' u'|) ∧
    0 < (row w NP a (u + 1) - row w NP a u) *
      deriv (fun t => radius w NP a t * Real.sin t) θ ∧
    0 < height w NP δ a θ := by
  have hpi := Real.pi_pos
  have hκ := kappa_pos n NP w.length
  have hhalf := arctan_half_lt
  rcases Nat.lt_or_ge u NP with hlt | hge
  · -- the vertical part before a jog of an inward step or before the top side
    have hc : ∀ t ∈ Set.Ioo (uhi w NP a u) (ulo w NP a (u + 1)),
        scale w NP a t = invLev w NP (u + 1) a :=
      fun t ht => scale_of_over_P w hNP a hlt ht.1.le ht.2.le
    have h0 : 0 ≤ uhi w NP a u := by
      rw [uhi_of_lt w hlt]
      exact ((jlo_pos w (by omega) a).trans (jlo_lt_jhi w hNP (by omega) a)).le
    have h1 : ulo w NP a (u + 1) ≤ Real.pi / 4 := by
      rcases Nat.lt_or_ge (u + 1) NP with h | h
      · rw [ulo_of_lt w h]
        have e1 := jlo_lt_jhi w hNP (show u + 1 ≤ w.length by omega) a
        have e2 := jhi_le_of_lt w h a
        linarith
      · obtain rfl : u + 1 = NP := by omega
        rw [ulo_top]
    obtain ⟨hx, hd⟩ := coords_of_scale_eq w hNP a h0 (by linarith) hc hθ
    obtain ⟨p1, p2, p3⟩ := GridProfile.profile_right_up hκ (θ := θ)
      ⟨h0.trans hθ.1.le, hθ.2.trans_le h1⟩
    have hcpos := inv_pos.2 (invLev_pos w NP (u + 1) a)
    have hcol : col w NP a (u + 1) = (invLev w NP (u + 1) a)⁻¹ := col_of_le w hlt a
    refine ⟨fun a' u' hu' hne => ?_, ?_, ?_⟩
    · apply abs_sub_col_lt w hNP hu (by omega) _ _ hu' hne
      · rw [hx, hcol]
        exact le_mul_of_one_le_right hcpos.le p1
      · rw [hx, hcol]
        have := mul_le_mul_of_nonneg_left p2 hcpos.le
        linarith
    · rw [hd]
      refine mul_pos (sub_pos.2 ?_) (mul_pos hcpos p3)
      rw [row_of_lt w hlt]
      rcases Nat.lt_or_ge (u + 1) NP with h | h
      · rw [row_of_lt w h]
        exact two_zpow_lt (rowExp_lt_succ_of_inward w h a)
      · obtain rfl : u + 1 = NP := by omega
        rw [row_top]
        unfold invLev
        rw [← zpow_neg]
        exact two_zpow_lt (rowExp_lt_neg_levExp_of_inward w hlt a)
    · rw [height_eq hδ a ⟨h0.trans hθ.1.le, by linarith [hθ.2]⟩]
      exact zfun_pos_between hδ a hu hθ.1 hθ.2
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · -- the left side of the closing rectangle
      subst heq
      have e1 := uhi_top w (NP := NP) a
      have e2 := ulo_bottom w (NP := NP) a
      have hat := Real.arctan_lt_pi_div_two (kappa n NP w.length)
      have hat0 := arctan_kappa_pos n NP w.length
      rw [e1, e2] at hθ
      have hc : ∀ t ∈ Set.Ioo (3 * Real.pi / 4) (Real.pi + Real.arctan (kappa n NP w.length)),
          scale w NP a t = invLev w NP NP a :=
        fun t ht => scale_middle w hNP a (by linarith [ht.1]) (by linarith [ht.2])
      obtain ⟨hx, hd⟩ := coords_of_scale_eq w hNP a (by linarith) (by linarith) hc hθ
      obtain ⟨p1, p2, p3⟩ := GridProfile.profile_left_down hκ hθ
      have hcpos := inv_pos.2 (invLev_pos w NP NP a)
      have hcol := col_bottom w (NP := NP) a
      refine ⟨fun a' u' hu' hne => ?_, ?_, ?_⟩
      · apply abs_sub_col_lt_of_left w hNP _ _ hu' hne
        · rw [hx, hcol]
          have := mul_le_mul_of_nonneg_left p1 hcpos.le
          linarith
        · rw [hx, hcol]
          have := mul_le_mul_of_nonneg_left p2 hcpos.le
          linarith
      · rw [hd, row_bottom, row_top]
        refine mul_pos_of_neg_of_neg ?_ (mul_neg_of_pos_of_neg hcpos p3)
        have := mul_pos hκ hcpos
        linarith
      · rw [height_eq hδ a ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
        exact zfun_pos_between hδ a hu (by rw [e1]; exact hθ.1) (by rw [e2]; exact hθ.2)
    · -- the vertical part before the jog of an outward step
      obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
      have hk : NP ≤ k := by omega
      have hk' : k ≤ w.length := by omega
      have hc : ∀ t ∈ Set.Ioo (uhi w NP a (k + 1)) (ulo w NP a (k + 1 + 1)),
          scale w NP a t = invLev w NP k a :=
        fun t ht => scale_of_over_M w hNP a hk hk' ht.1.le ht.2.le
      have h0 : 7 * Real.pi / 4 ≤ uhi w NP a (k + 1) := by
        rcases Nat.eq_or_lt_of_le hk with h | h
        · subst h
          rw [uhi_bottom]
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [uhi_of_ge w (show NP ≤ j by omega)]
          have e1 := le_jlo_of_le w (show NP ≤ j by omega) (show j ≤ w.length by omega) a
          have e2 := jlo_lt_jhi w hNP (show j ≤ w.length by omega) a
          linarith
      have h1 : ulo w NP a (k + 1 + 1) < 2 * Real.pi := by
        rw [show k + 1 + 1 = k + 2 from rfl, ulo_of_ge w hk]
        exact (jlo_lt_jhi w hNP hk' a).trans (jhi_lt_two_pi w a)
      obtain ⟨hx, hd⟩ := coords_of_scale_eq w hNP a (by linarith) h1.le hc hθ
      obtain ⟨p1, p2, p3⟩ := GridProfile.profile_return_up hκ (θ := θ)
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hcpos := inv_pos.2 (invLev_pos w NP k a)
      have hcol : col w NP a (k + 1 + 1) = kappa n NP w.length * (invLev w NP k a)⁻¹ :=
        col_of_ge w hk a
      refine ⟨fun a' u' hu' hne => ?_, ?_, ?_⟩
      · apply abs_sub_col_lt w hNP hu (by omega) _ _ hu' hne
        · rw [hx, hcol]
          have := mul_le_mul_of_nonneg_left p1 hcpos.le
          linarith
        · rw [hx, hcol]
          have := mul_le_mul_of_nonneg_left p2 hcpos.le
          linarith
      · rw [hd]
        refine mul_pos (sub_pos.2 ?_) (mul_pos hcpos p3)
        rw [show k + 1 + 1 = k + 2 from rfl, row_of_ge w hk]
        rcases Nat.eq_or_lt_of_le hk with h | h
        · subst h
          rw [row_bottom]
          have e : (2 : ℝ) ^ rowExp w NP NP a < (invLev w NP NP a)⁻¹ := by
            unfold invLev
            rw [← zpow_neg]
            exact two_zpow_lt (rowExp_lt_neg_levExp_of_outward w a)
          have := mul_lt_mul_of_pos_left e hκ
          linarith
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [show j + 1 + 1 = j + 2 from rfl, row_of_ge w (show NP ≤ j by omega)]
          have e := two_zpow_lt (rowExp_succ_lt_of_outward w (show NP ≤ j by omega) a)
          have := mul_lt_mul_of_pos_left e hκ
          linarith
      · rw [height_eq hδ a ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
        exact zfun_pos_between hδ a hu hθ.1 hθ.2

/-- The beginning of a turn, up to the first horizontal part. -/
theorem over_first (hNP : NP ≤ w.length) (hδ : IsMargin w NP δ) (a : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (ulo w NP a 0)) :
    (∀ a' u', u' < w.length + 3 → col w NP a' u' ≠ col w NP a 0 →
      |radius w NP a θ * Real.cos θ - col w NP a 0| <
        |radius w NP a θ * Real.cos θ - col w NP a' u'|) ∧
    0 < (row w NP a 0 - row w NP ((strandPerm w).symm a) (w.length + 2)) *
      deriv (fun t => radius w NP a t * Real.sin t) θ ∧
    0 < height w NP δ a θ := by
  have hpi := Real.pi_pos
  have hκ := kappa_pos n NP w.length
  have hhalf := arctan_half_lt
  have h1 : ulo w NP a 0 ≤ Real.pi / 4 := by
    rcases Nat.eq_zero_or_pos NP with rfl | h
    · rw [ulo_top]
    · rw [ulo_of_lt w h]
      have e1 := jlo_lt_jhi w hNP (Nat.zero_le _) a
      have e2 := jhi_le_of_lt w h a
      linarith
  have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
  have hx : radius w NP a θ * Real.cos θ = (invLev w NP 0 a)⁻¹ *
      (Real.cos θ / GridProfile.profR (kappa n NP w.length) θ) := by
    rw [radius_mul_cos w hNP a hθ', scale_of_le_ulo_zero w hNP a hθ.2.le]
  have hev : ∀ᶠ t in 𝓝 θ, radius w NP a t =
      (invLev w NP 0 a * GridProfile.profR (kappa n NP w.length) t)⁻¹ := by
    rcases eq_or_lt_of_le hθ.1 with h0 | h0
    · rw [← h0]
      exact eventually_radius_eq_zero w hNP a
    · exact eventually_radius_eq w hNP a le_rfl (by linarith)
        (fun t ht => scale_of_le_ulo_zero w hNP a ht.2.le) ⟨h0, hθ.2⟩
  have hd := deriv_radius_mul_sin w hev
  obtain ⟨p1, p2, p3⟩ := GridProfile.profile_right_up hκ (θ := θ) ⟨hθ.1, hθ.2.trans_le h1⟩
  have hcpos := inv_pos.2 (invLev_pos w NP 0 a)
  have hcol : col w NP a 0 = (invLev w NP 0 a)⁻¹ := col_of_le w (Nat.zero_le _) a
  refine ⟨fun a' u' hu' hne => ?_, ?_, ?_⟩
  · apply abs_sub_col_lt w hNP (by omega) (by omega) _ _ hu' hne
    · rw [hx, hcol]
      exact le_mul_of_one_le_right hcpos.le p1
    · rw [hx, hcol]
      have := mul_le_mul_of_nonneg_left p2 hcpos.le
      linarith
  · rw [hd]
    exact mul_pos (sub_pos.2 ((row_last_neg w hNP _).trans (row_zero_pos w a)))
      (mul_pos hcpos p3)
  · rw [height_eq hδ a hθ']
    exact zfun_pos_first hδ a hθ.2

/-- The end of a turn, after the last horizontal part. -/
theorem over_last (hNP : NP ≤ w.length) (hδ : IsMargin w NP δ) (a : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (uhi w NP a (w.length + 2)) (2 * Real.pi)) :
    (∀ a' u', u' < w.length + 3 → col w NP a' u' ≠ col w NP (strandPerm w a) 0 →
      |radius w NP a θ * Real.cos θ - col w NP (strandPerm w a) 0| <
        |radius w NP a θ * Real.cos θ - col w NP a' u'|) ∧
    0 < (row w NP (strandPerm w a) 0 - row w NP a (w.length + 2)) *
      deriv (fun t => radius w NP a t * Real.sin t) θ ∧
    0 < height w NP δ a θ := by
  have hpi := Real.pi_pos
  have hκ := kappa_pos n NP w.length
  have hhalf := arctan_half_lt
  have e : uhi w NP a (w.length + 2) = jhi w NP w.length a := uhi_of_ge w hNP a
  have h7 : 7 * Real.pi / 4 ≤ uhi w NP a (w.length + 2) := by
    rw [e]
    have e1 := le_jlo_of_le w hNP le_rfl a
    have e2 := jlo_lt_jhi w hNP le_rfl a
    linarith
  have hc : ∀ t ∈ Set.Ioo (uhi w NP a (w.length + 2)) (2 * Real.pi),
      scale w NP a t = invLev w NP (w.length + 1) a :=
    fun t ht => scale_of_ge_last w hNP a (by rw [← e]; exact ht.1.le)
  obtain ⟨hx, hd⟩ := coords_of_scale_eq w hNP a (by linarith) le_rfl hc hθ
  obtain ⟨p1, p2, p3⟩ := GridProfile.profile_return_up hκ (θ := θ)
    ⟨by linarith [hθ.1], hθ.2.le⟩
  have hcpos := inv_pos.2 (invLev_pos w NP (w.length + 1) a)
  have hcol := col_zero_strandPerm w (NP := NP) a
  refine ⟨fun a' u' hu' hne => ?_, ?_, ?_⟩
  · apply abs_sub_col_lt w hNP (by omega) (by omega) _ _ hu' hne
    · rw [hx, hcol]
      have := mul_le_mul_of_nonneg_left p1 hcpos.le
      linarith
    · rw [hx, hcol]
      have := mul_le_mul_of_nonneg_left p2 hcpos.le
      linarith
  · rw [hd]
    exact mul_pos (sub_pos.2 ((row_last_neg w hNP a).trans (row_zero_pos w _)))
      (mul_pos hcpos p3)
  · rw [height_eq hδ a ⟨by linarith [hθ.1], hθ.2.le⟩]
    exact zfun_pos_last hδ a hθ.1

end GridPosition

end Braid
