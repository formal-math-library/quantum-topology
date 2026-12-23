import Canon.Lemmas.Braid.ShortCircuitClosure.Model

/-!
# The loop of the round curve, sector by sector

The round curve of a short-circuit closure (`Braid.ShortCircuitClosure.roundCurve`) winds `k + 1`
times round its axis; the strand `a` of its loop of configurations
(`Braid.ShortCircuitClosure.loopRadius`, `Braid.ShortCircuitClosure.loopHeight`) is the turn that
begins at the parameter `2 * a`.  This file gives these functions on the four sectors of a turn:

* `0 ≤ θ < π / 4`: the end of the move to the point `2 * a`;
* `π / 4 ≤ θ ≤ 3 * π / 4`, the window: the even strand `2 * a` of the braid in the box;
* `3 * π / 4 ≤ θ < 5 * π / 4`: the move to the point `2 * a + 1` under the box, and for the last
  strand the way back under the box, with its bulge;
* `5 * π / 4 ≤ θ < 2 * π`: the odd strand `2 * a + 1` and the move to the point `2 * a + 2` above
  the box, and for the last strand the way up along the line over `-1`.

It also shows that the functions are smooth, that the radii are positive, and that a full turn
takes the strand `a` to the next strand.
-/

open scoped ContDiff

open Real

namespace Braid.ShortCircuitClosure

open OddSerpentine

variable {k : ℕ} (hk : 1 ≤ k) {v : List (Fin (k + 1 - 1) × Bool)} {σ : ℝ → ℝ}
  {Γ : Fin (2 * k + 1) → ℝ → ℂ}

/-! ### Smoothness, positivity, full turns -/

/-- The radius of a strand of the loop of the round curve is a smooth function of the angle. -/
theorem contDiff_loopRadius
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) (a : Fin (k + 1)) : ContDiff ℝ ∞ (loopRadius hk Γ a) := by
  have h : ContDiff ℝ ∞ fun θ : ℝ => 2 * (a : ℝ) + θ / π :=
    contDiff_const.add (contDiff_id.div_const _)
  exact contDiff_const.sub (((contDiff_model_apply hk hΓ 0).comp h).div_const _)

/-- The height of a strand of the loop of the round curve is a smooth function of the angle. -/
theorem contDiff_loopHeight
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) (a : Fin (k + 1)) : ContDiff ℝ ∞ (loopHeight hk Γ a) := by
  have h : ContDiff ℝ ∞ fun θ : ℝ => 2 * (a : ℝ) + θ / π :=
    contDiff_const.add (contDiff_id.div_const _)
  exact contDiff_const.sub ((contDiff_radius hk hΓ).comp h)

/-- The first coordinate of the serpentine is at most `2 * k`. -/
theorem X_le (u : ℝ) : X k u ≤ 2 * k := by
  obtain ⟨r, m, w, hr, hw, hw2, rfl⟩ := exists_stage k u
  have hT0 := T_nonneg w
  have hT1 := T_le_one w
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [X_add_int_mul]
  rcases Nat.lt_or_ge r (2 * k) with h | h
  · have hr' : (r : ℝ) + 1 ≤ 2 * k := by exact_mod_cast h
    rw [X_stage (by omega) hw (by linarith)]
    linarith
  · rcases Nat.lt_or_ge r (2 * k + 1) with h' | h'
    · have e : r = 2 * k := by omega
      rw [X_stage_last e hw (by linarith), e]
      push_cast
      nlinarith
    · rw [X_stage_back (by omega) hw (by linarith)]
      linarith

/-- The first coordinate of the model is at most `2 * k`. -/
theorem model_apply_zero_le
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) (u : ℝ) : model hk Γ u 0 ≤ 2 * k := by
  obtain ⟨r, m, w, hr, hw, hw2, rfl⟩ := exists_stage k u
  rw [model_add_int_mul]
  by_cases h : r ≤ 2 * k ∧ w ≤ 3 / 4
  · rw [model_flat hk Γ h.1 hw h.2]
    have h2 := (hΓ.re_mem 0 (Set.mem_univ _) ⟨r, by omega⟩ (1 - Z k (r + w))).2
    push_cast at h2
    have h3 : (Γ ⟨r, by omega⟩ (1 - Z k (r + w))).re ≤ 2 * k := by linarith
    exact h3
  · have hw' : 2 / 3 < w ∨ r = 2 * k + 1 := by
      by_contra hcon
      rw [not_or] at hcon
      exact h ⟨by omega, by linarith [hcon.1]⟩
    rw [model_stage_eq_pt hk hΓ hr hw hw2 (Or.inr hw')]
    exact X_le (r + w)

/-- The strands of the loop of the round curve stay at a positive distance from the vertical
axis. -/
theorem loopRadius_pos
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) (a : Fin (k + 1)) (θ : ℝ) : 0 < loopRadius hk Γ a θ := by
  have h := model_apply_zero_le hk hΓ (2 * (a : ℝ) + θ / π)
  rw [loopRadius]
  linarith

/-- The parameter of the strand `a` after a full turn is the parameter of the next strand, up
to a period of the model. -/
theorem exists_add_two_pi_eq (a : Fin (k + 1)) (θ : ℝ) : ∃ m : ℤ,
    2 * (a : ℝ) + (θ + 2 * π) / π =
      2 * ((finRotate (k + 1) a : Fin (k + 1)) : ℝ) + θ / π + m * (2 * k + 2) := by
  have hπ : π ≠ 0 := pi_ne_zero
  by_cases ha : a = Fin.last k
  · refine ⟨1, ?_⟩
    rw [ha, finRotate_last, Fin.val_last, Fin.val_zero]
    push_cast
    field_simp
    ring
  · refine ⟨0, ?_⟩
    rw [coe_finRotate_of_ne_last ha]
    push_cast
    field_simp
    ring

/-- After a full turn the radius of the strand `a` of the loop of the round curve is that of the
next strand. -/
theorem loopRadius_add_two_pi (Γ : Fin (2 * k + 1) → ℝ → ℂ) (a : Fin (k + 1)) (θ : ℝ) :
    loopRadius hk Γ a (θ + 2 * π) = loopRadius hk Γ (finRotate (k + 1) a) θ := by
  obtain ⟨m, hm⟩ := exists_add_two_pi_eq a θ
  rw [loopRadius, loopRadius, hm, model_add_int_mul]

/-- After a full turn the height of the strand `a` of the loop of the round curve is that of the
next strand. -/
theorem loopHeight_add_two_pi (Γ : Fin (2 * k + 1) → ℝ → ℂ) (a : Fin (k + 1)) (θ : ℝ) :
    loopHeight hk Γ a (θ + 2 * π) = loopHeight hk Γ (finRotate (k + 1) a) θ := by
  obtain ⟨m, hm⟩ := exists_add_two_pi_eq a θ
  rw [loopHeight, loopHeight, hm, radius_add_int_mul]

/-! ### The four sectors of a turn -/

/-- Sector 0: the end of the stage before the strand `2 a` (for `a = 0`: of the way up). -/
theorem loopRadius_of_lt_quarter
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) (a : Fin (k + 1)) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 4) :
    loopRadius hk Γ a θ = (k + 1 : ℝ) - (2 * (a.val : ℝ) - 1 + T (1 + θ / π)) / 2 := by
  have hπ := pi_pos
  have hw0 : 0 ≤ θ / π := div_nonneg h0 hπ.le
  have hw1 : θ / π < 1 / 4 := by
    rw [div_lt_iff₀ hπ]
    linarith
  have ha := a.isLt
  rw [loopRadius]
  congr 2
  rcases Nat.eq_zero_or_pos a.val with h | h
  · have e : 2 * (a : ℝ) + θ / π =
        ((2 * k + 1 : ℕ) : ℝ) + (1 + θ / π) + ((-1 : ℤ) : ℝ) * (2 * k + 2) := by
      rw [h]
      push_cast
      ring
    rw [e, model_add_int_mul, model_stage_eq_pt hk hΓ (by omega) (by linarith) (by linarith)
      (Or.inr (Or.inr rfl))]
    refine (X_stage_back rfl (by linarith) (by linarith)).trans ?_
    rw [h]
    push_cast
    ring
  · obtain ⟨j, hj⟩ : ∃ j, a.val = j + 1 := ⟨a.val - 1, by omega⟩
    have e : 2 * (a : ℝ) + θ / π = ((2 * j + 1 : ℕ) : ℝ) + (1 + θ / π) := by
      rw [hj]
      push_cast
      ring
    rw [e, model_stage_eq_pt hk hΓ (by omega) (by linarith) (by linarith)
      (Or.inr (Or.inl (by linarith)))]
    refine (X_stage (by omega) (by linarith) (by linarith)).trans ?_
    rw [hj]
    push_cast
    ring

/-- In the window the depth of the serpentine in the box is `1 / 2 - cos θ`. -/
theorem one_sub_Z_window (a : Fin (k + 1)) {θ : ℝ} (h0 : π / 4 ≤ θ) (h1 : θ ≤ 3 * π / 4) :
    1 - Z k (((2 * a.val : ℕ) : ℝ) + θ / π) = 1 / 2 - cos θ := by
  have hπ := pi_pos
  have ha := a.isLt
  have hpow : ((-1 : ℝ)) ^ (2 * a.val) = 1 := by
    rw [pow_mul]
    norm_num
  rw [Z_flat (by omega) (by rw [le_div_iff₀ hπ]; linarith) (by rw [div_le_iff₀ hπ]; linarith),
    hpow, mul_div_cancel₀ _ hπ.ne']
  ring

/-- Sector 1, the window: the even strand `2 a` of the box content. -/
theorem loopRadius_window (h : IsBoxContent v σ Γ) (a : Fin (k + 1)) {θ : ℝ} (h0 : π / 4 ≤ θ)
    (h1 : θ ≤ 3 * π / 4) :
    loopRadius hk Γ a θ = (k + 1 : ℝ) - (strand v a (v.length * σ (1 / 2 - cos θ))).re := by
  have hπ := pi_pos
  have ha := a.isLt
  have e : 2 * (a : ℝ) + θ / π = ((2 * a.val : ℕ) : ℝ) + θ / π := by
    push_cast
    ring
  have hm : model hk Γ (((2 * a.val : ℕ) : ℝ) + θ / π) 0 =
      (Γ (evenStrand k a) (1 - Z k (((2 * a.val : ℕ) : ℝ) + θ / π))).re := by
    rw [model_flat hk Γ (by omega) (by rw [le_div_iff₀ hπ]; linarith)
      (by rw [div_le_iff₀ hπ]; linarith)]
    rfl
  rw [loopRadius, e, hm, one_sub_Z_window a h0 h1, h.re_evenStrand]
  ring

/-- Sector 1, the window: the height is the depth of the even strand `2 a` of the box
content. -/
theorem loopHeight_window (Γ : Fin (2 * k + 1) → ℝ → ℂ) (a : Fin (k + 1)) {θ : ℝ}
    (h0 : π / 4 ≤ θ) (h1 : θ ≤ 3 * π / 4) :
    loopHeight hk Γ a θ = -(Γ (evenStrand k a) (1 / 2 - cos θ)).im := by
  have hπ := pi_pos
  have ha := a.isLt
  have hw0 : 1 / 4 ≤ θ / π := by
    rw [le_div_iff₀ hπ]
    linarith
  have hw1 : θ / π ≤ 3 / 4 := by
    rw [div_le_iff₀ hπ]
    linarith
  have e : 2 * (a : ℝ) + θ / π = ((2 * a.val : ℕ) : ℝ) + θ / π := by
    push_cast
    ring
  have hm : model hk Γ (((2 * a.val : ℕ) : ℝ) + θ / π) 1 =
      (Γ (evenStrand k a) (1 - Z k (((2 * a.val : ℕ) : ℝ) + θ / π))).im := by
    rw [model_flat hk Γ (by omega) hw0 hw1]
    rfl
  have hb : bulge k (((2 * a.val : ℕ) : ℝ) + θ / π) = 0 := by
    by_cases hak : 2 * a.val = 2 * k
    · rw [bulge_stage_last hak hw0 (by linarith), T_of_le hw1, zero_mul]
    · exact bulge_stage hk (by omega) hak hw0 (by linarith)
  rw [loopHeight, radius, e, hm, hb, one_sub_Z_window a h0 h1]
  ring

/-- Sector 2: the move under the box, for the short strands. -/
theorem loopRadius_of_lt
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) {a : Fin (k + 1)} (ha : a.val < k) {θ : ℝ} (h0 : 3 * π / 4 ≤ θ)
    (h1 : θ < 5 * π / 4) :
    loopRadius hk Γ a θ = (k + 1 : ℝ) - (2 * (a.val : ℝ) + T (θ / π)) / 2 := by
  have hπ := pi_pos
  have hw0 : 3 / 4 ≤ θ / π := by
    rw [le_div_iff₀ hπ]
    linarith
  have hw1 : θ / π < 5 / 4 := by
    rw [div_lt_iff₀ hπ]
    linarith
  have e : 2 * (a : ℝ) + θ / π = ((2 * a.val : ℕ) : ℝ) + θ / π := by
    push_cast
    ring
  rw [loopRadius, e, model_stage_eq_pt hk hΓ (by omega) (by linarith) hw1
    (Or.inr (Or.inl (by linarith)))]
  congr 2
  refine (X_stage (by omega) (by linarith) (by linarith)).trans ?_
  push_cast
  ring

/-- Sector 2: under the box the short strands are in the plane of the serpentine. -/
theorem loopHeight_of_lt
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) {a : Fin (k + 1)} (ha : a.val < k) {θ : ℝ} (h0 : 3 * π / 4 ≤ θ)
    (h1 : θ < 5 * π / 4) : loopHeight hk Γ a θ = 0 := by
  have hπ := pi_pos
  have hw0 : 3 / 4 ≤ θ / π := by
    rw [le_div_iff₀ hπ]
    linarith
  have hw1 : θ / π < 5 / 4 := by
    rw [div_lt_iff₀ hπ]
    linarith
  have e : 2 * (a : ℝ) + θ / π = ((2 * a.val : ℕ) : ℝ) + θ / π := by
    push_cast
    ring
  have hm : model hk Γ (((2 * a.val : ℕ) : ℝ) + θ / π) 1 = 0 := by
    rw [model_stage_eq_pt hk hΓ (by omega) (by linarith) hw1 (Or.inr (Or.inl (by linarith)))]
    rfl
  rw [loopHeight, radius, e, hm, bulge_stage hk (by omega) (by omega) (by linarith) (by linarith)]
  ring

/-- Sector 2, the long strand: the way back under the box. -/
theorem loopRadius_last
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) {a : Fin (k + 1)} (ha : a.val = k) {θ : ℝ} (h0 : 3 * π / 4 ≤ θ)
    (h1 : θ < 5 * π / 4) :
    loopRadius hk Γ a θ = (k + 1 : ℝ) - (2 * (k : ℝ) - (2 * k + 1) * T (θ / π)) / 2 := by
  have hπ := pi_pos
  have hw0 : 3 / 4 ≤ θ / π := by
    rw [le_div_iff₀ hπ]
    linarith
  have hw1 : θ / π < 5 / 4 := by
    rw [div_lt_iff₀ hπ]
    linarith
  have e : 2 * (a : ℝ) + θ / π = ((2 * k : ℕ) : ℝ) + θ / π := by
    rw [ha]
    push_cast
    ring
  rw [loopRadius, e, model_stage_eq_pt hk hΓ (by omega) (by linarith) hw1
    (Or.inr (Or.inl (by linarith)))]
  congr 2
  refine (X_stage_last rfl (by linarith) (by linarith)).trans ?_
  push_cast
  ring

/-- Sector 2, the long strand: on the way back under the box the strand is below the plane of
the serpentine by the bulge. -/
theorem loopHeight_last
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) {a : Fin (k + 1)} (ha : a.val = k) {θ : ℝ} (h0 : 3 * π / 4 ≤ θ)
    (h1 : θ < 5 * π / 4) :
    loopHeight hk Γ a θ = -(T (θ / π) * (1 - T (θ / π))) := by
  have hπ := pi_pos
  have hw0 : 3 / 4 ≤ θ / π := by
    rw [le_div_iff₀ hπ]
    linarith
  have hw1 : θ / π < 5 / 4 := by
    rw [div_lt_iff₀ hπ]
    linarith
  have e : 2 * (a : ℝ) + θ / π = ((2 * k : ℕ) : ℝ) + θ / π := by
    rw [ha]
    push_cast
    ring
  have hm : model hk Γ (((2 * k : ℕ) : ℝ) + θ / π) 1 = 0 := by
    rw [model_stage_eq_pt hk hΓ (by omega) (by linarith) hw1 (Or.inr (Or.inl (by linarith)))]
    rfl
  rw [loopHeight, radius, e, hm, bulge_stage_last rfl (by linarith) (by linarith)]
  ring

/-- Sector 3: the odd strand `2 a + 1` and the move above the box. -/
theorem loopRadius_of_lt_of_ge (h : IsBoxContent v σ Γ) {a : Fin (k + 1)} (ha : a.val < k)
    {θ : ℝ} (h0 : 5 * π / 4 ≤ θ) (h1 : θ < 2 * π) :
    loopRadius hk Γ a θ = (k + 1 : ℝ) - (2 * (a.val : ℝ) + 1 + T (θ / π - 1)) / 2 := by
  have hπ := pi_pos
  have hw0 : 1 / 4 ≤ θ / π - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hπ]
    linarith
  have hw1 : θ / π - 1 < 1 := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hπ]
    linarith
  have e : 2 * (a : ℝ) + θ / π = ((2 * a.val + 1 : ℕ) : ℝ) + (θ / π - 1) := by
    push_cast
    ring
  rw [loopRadius, e]
  congr 2
  by_cases hw : θ / π - 1 < 1 / 3 ∨ 2 / 3 < θ / π - 1
  · rw [model_stage_eq_pt hk h.isBraidFamily (by omega) hw0 (by linarith)
      (hw.elim Or.inl fun h' => Or.inr (Or.inl h'))]
    refine (X_stage (by omega) hw0 (by linarith)).trans ?_
    push_cast
    ring
  · rw [not_or, not_lt, not_lt] at hw
    have hm : model hk Γ (((2 * a.val + 1 : ℕ) : ℝ) + (θ / π - 1)) 0 =
        (Γ (oddStrand k ⟨a.val, ha⟩)
          (1 - Z k (((2 * a.val + 1 : ℕ) : ℝ) + (θ / π - 1)))).re := by
      rw [model_flat hk Γ (by omega) hw0 (by linarith)]
      rfl
    rw [hm, h.re_oddStrand, T_of_le (by linarith)]
    push_cast
    ring

/-- Sector 3, the long strand: the way up along the line over `-1`. -/
theorem loopRadius_last_of_ge
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) {a : Fin (k + 1)} (ha : a.val = k) {θ : ℝ} (h0 : 5 * π / 4 ≤ θ)
    (h1 : θ < 2 * π) :
    loopRadius hk Γ a θ = (k + 1 : ℝ) - (-1 + T (θ / π - 1)) / 2 := by
  have hπ := pi_pos
  have hw0 : 1 / 4 ≤ θ / π - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hπ]
    linarith
  have hw1 : θ / π - 1 < 1 := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hπ]
    linarith
  have e : 2 * (a : ℝ) + θ / π = ((2 * k + 1 : ℕ) : ℝ) + (θ / π - 1) := by
    rw [ha]
    push_cast
    ring
  rw [loopRadius, e, model_stage_eq_pt hk hΓ (by omega) hw0 (by linarith) (Or.inr (Or.inr rfl))]
  congr 2
  exact X_stage_back rfl hw0 (by linarith)

end Braid.ShortCircuitClosure
