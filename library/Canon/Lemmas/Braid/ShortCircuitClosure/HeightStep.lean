/-
The heights of the round model are moved to the heights of the serpentine.
-/
import Canon.Lemmas.Braid.ConfLoop
import Canon.Lemmas.Braid.ShortCircuitClosure.CycleWord
import Canon.Lemmas.Braid.ShortCircuitClosure.HeightRegular
import Canon.Lemmas.Knot.CoordMove

/-!
# The height step

The round curve of the model of a short-circuit closure
(`Braid.ShortCircuitClosure.roundCurve`) winds the model round the first axis.  This file moves
its heights to the heights of the serpentine, keeping the first two coordinates: the result is
the curve `Braid.ShortCircuitClosure.midCurve`.

The heights move along segments (`Knot.Link.exists_isotopic_update_coord`).  For this, any two
points of the round curve over the same point of the plane of the first two coordinates must be
in the same order on the round curve and on the serpentine.  Two such points are at the same
depth `ρ sin θ`; if their angles have different cosines, the one with the larger cosine is higher
on the round curve (`Braid.ShortCircuitClosure.mul_cos_lt_mul_cos`), and also on the serpentine,
whose height is the cosine lowered on the way back under the box: there the round curve is
further from the axis than everywhere else in the bottom sector
(`Braid.ShortCircuitClosure.radius_lt_of_bulge_pos`), so a point of the way back is never the
higher one.  If the cosines agree, the two points are at the same angle, hence, being different
points of the loop of configurations, at a tip of the round curve, one on the way back and one
on a turn under the box.

## Main results

* `Braid.ShortCircuitClosure.roundCurve_sep`: the order of the heights.
* `Braid.ShortCircuitClosure.exists_isotopicB_midCurve`: the height step.
-/

open scoped ContDiff Manifold

open Real

noncomputable section

namespace Braid

namespace ShortCircuitClosure

open OddSerpentine

variable {k : ℕ}

/-! ### Two radii at one depth -/

/-- Of two points of the half-planes through an axis that are at the same depth, the one at the
larger angle from the upward direction is lower. -/
theorem mul_cos_lt_mul_cos {ρ ρ' θ θ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hs : ρ * sin θ = ρ' * sin θ') (hc : cos θ' < cos θ) : ρ' * cos θ' < ρ * cos θ := by
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq θ'
  have hsq : ρ ^ 2 * sin θ ^ 2 = ρ' ^ 2 * sin θ' ^ 2 := by
    rw [← mul_pow, ← mul_pow, hs]
  rcases le_or_gt (cos θ') 0 with hc' | hc'
  · rcases le_or_gt 0 (cos θ) with hc0 | hc0
    · rcases eq_or_lt_of_le hc0 with h0 | h0
      · rw [← h0, mul_zero]
        exact mul_neg_of_pos_of_neg hρ' (by linarith)
      · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hρ'.le hc') (mul_pos hρ h0)
    · -- both cosines are negative
      have hlt : sin θ' ^ 2 < sin θ ^ 2 := by nlinarith
      have hρρ : ρ ^ 2 < ρ' ^ 2 := by
        by_contra hcon
        push Not at hcon
        have h3 : ρ' ^ 2 * sin θ' ^ 2 ≤ ρ ^ 2 * sin θ' ^ 2 :=
          mul_le_mul_of_nonneg_right hcon (sq_nonneg _)
        have h4 : ρ ^ 2 * sin θ' ^ 2 < ρ ^ 2 * sin θ ^ 2 :=
          mul_lt_mul_of_pos_left hlt (by positivity)
        linarith
      have hρlt : ρ < ρ' := lt_of_pow_lt_pow_left₀ 2 hρ'.le hρρ
      nlinarith
  · -- both cosines are positive
    have hlt : sin θ ^ 2 < sin θ' ^ 2 := by nlinarith
    have hρρ : ρ' ^ 2 < ρ ^ 2 := by
      by_contra hcon
      push Not at hcon
      have h3 : ρ ^ 2 * sin θ ^ 2 ≤ ρ' ^ 2 * sin θ ^ 2 :=
        mul_le_mul_of_nonneg_right hcon (sq_nonneg _)
      have h4 : ρ' ^ 2 * sin θ ^ 2 < ρ' ^ 2 * sin θ' ^ 2 :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      linarith
    have hρlt : ρ' < ρ := lt_of_pow_lt_pow_left₀ 2 hρ.le hρρ
    nlinarith

/-! ### The cosine on the stages -/

/-- For `3 / 4 ≤ v ≤ 5 / 4` the cosine of `π * v` is at most `-cos (π / 4)`. -/
theorem cos_le_neg_of_mem {v : ℝ} (h1 : 3 / 4 ≤ v) (h2 : v ≤ 5 / 4) :
    cos (π * v) ≤ -cos (π / 4) := by
  have hπ := pi_pos
  rw [← cos_pi_sub]
  rcases le_total v 1 with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by nlinarith) (by nlinarith)
  · rw [← cos_two_pi_sub (π * v)]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by nlinarith) (by nlinarith)

/-- For `1 / 4 ≤ v ≤ 3 / 4` the cosine of `π * v` is at least `-cos (π / 4)`. -/
theorem neg_le_cos_of_mem {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 3 / 4) :
    -cos (π / 4) ≤ cos (π * v) := by
  have hπ := pi_pos
  rw [← cos_pi_sub]
  exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by linarith) (by nlinarith)

/-- For `1 / 4 ≤ v ≤ 5 / 4` the cosine of `π * v` is at most `cos (π / 4)`. -/
theorem cos_le_of_mem {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 5 / 4) : cos (π * v) ≤ cos (π / 4) := by
  have hπ := pi_pos
  have h0 : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rcases le_total v (3 / 4) with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by nlinarith) (by nlinarith)
  · linarith [cos_le_neg_of_mem h h2]

/-- The function `u ↦ cos (π * u)` has every integer multiple of `2 * k + 2` as a period. -/
theorem cos_add_int_mul (u : ℝ) (m : ℤ) (k : ℕ) :
    cos (π * (u + m * (2 * k + 2))) = cos (π * u) := by
  have h := cos_add_int_mul_two_pi (π * u) (m * (k + 1))
  rw [← h]
  congr 1
  push_cast
  ring

/-- A parameter at which the cosine is below `-cos (π / 4)` lies in the second part of an even
stage. -/
theorem exists_stage_of_cos_lt (k : ℕ) {u : ℝ} (h : cos (π * u) < -cos (π / 4)) :
    ∃ (b : ℕ) (m : ℤ) (v : ℝ), b ≤ k ∧ 3 / 4 < v ∧ v < 5 / 4 ∧
      u = (2 * b : ℕ) + v + m * (2 * k + 2) := by
  obtain ⟨r, m, v, hr, hv, hv2, rfl⟩ := exists_stage k u
  rw [cos_add_int_mul, cos_stage] at h
  rcases Nat.even_or_odd r with he | ho
  · rw [he.neg_one_pow, one_mul] at h
    obtain ⟨b, hb⟩ := he
    obtain rfl : r = 2 * b := by omega
    refine ⟨b, m, v, by omega, ?_, hv2, rfl⟩
    by_contra hcon
    push Not at hcon
    linarith [neg_le_cos_of_mem hv hcon]
  · rw [ho.neg_one_pow] at h
    linarith [cos_le_of_mem hv hv2.le]

/-- Where the bulge is positive the parameter lies in the second part of the stage of the way
back. -/
theorem exists_stage_of_bulge_pos (hk : 1 ≤ k) {u : ℝ} (h : 0 < bulge k u) :
    ∃ (m : ℤ) (v : ℝ), 3 / 4 < v ∧ v < 5 / 4 ∧ u = (2 * k : ℕ) + v + m * (2 * k + 2) := by
  obtain ⟨r, m, v, hr, hv, hv2, rfl⟩ := exists_stage k u
  rw [bulge_add_int_mul] at h
  by_cases hr2 : r = 2 * k
  · subst hr2
    refine ⟨m, v, ?_, hv2, rfl⟩
    by_contra hcon
    push Not at hcon
    rw [bulge_stage_last rfl hv (by linarith), T_of_le hcon] at h
    simp at h
  · rw [bulge_stage hk hr hr2 hv (by linarith)] at h
    exact absurd h (lt_irrefl _)

/-- Where the cosine is not negative the bulge vanishes. -/
theorem bulge_eq_zero_of_cos_nonneg (hk : 1 ≤ k) {u : ℝ} (h : 0 ≤ cos (π * u)) :
    bulge k u = 0 := by
  by_contra hcon
  have hpos : 0 < bulge k u := lt_of_le_of_ne (bulge_nonneg hk u) (Ne.symm hcon)
  obtain ⟨m, v, hv1, hv2, rfl⟩ := exists_stage_of_bulge_pos hk hpos
  have hπ := pi_pos
  have h0 : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [cos_add_int_mul, cos_stage, Even.neg_one_pow ⟨k, by ring⟩, one_mul] at h
  linarith [cos_le_neg_of_mem hv1.le hv2.le]

/-! ### The round curve near the tips and on the way back -/

section Model

variable (hk : 1 ≤ k) {Γ : Fin (2 * k + 1) → ℝ → ℂ}
  (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
    (fun _ : ℝ => Γ))

include hΓ

/-- At the parameters where the sine vanishes the model lies in the plane of the picture. -/
theorem model_apply_one_of_sin_eq_zero {u : ℝ} (h : sin (π * u) = 0) : model hk Γ u 1 = 0 := by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
  have hπ := pi_pos
  have hu : u = n := by
    have : (n : ℝ) * π = u * π := by linarith
    exact (mul_right_cancel₀ hπ.ne' this).symm
  obtain ⟨r, m, v, hr, hv, hv2, hu'⟩ := exists_stage k u
  have hv' : v = ((n - r - m * (2 * k + 2) : ℤ) : ℝ) := by
    push_cast
    linarith
  have hv1 : v = 1 := by
    rw [hv'] at hv hv2 ⊢
    have h1 : (0 : ℝ) < ((n - r - m * (2 * k + 2) : ℤ) : ℝ) := by linarith
    have h2 : ((n - r - m * (2 * k + 2) : ℤ) : ℝ) < 2 := by linarith
    have h3 : (0 : ℤ) < n - r - m * (2 * k + 2) := by exact_mod_cast h1
    have h4 : n - r - m * (2 * k + 2) < 2 := by exact_mod_cast h2
    have h5 : n - r - m * (2 * k + 2) = 1 := by omega
    rw [h5]
    norm_num
  rw [hu', model_add_int_mul,
    model_stage_eq_pt hk hΓ hr hv hv2 (Or.inr (Or.inl (by rw [hv1]; norm_num)))]
  rfl

/-- A point of the way back under the box is further from the axis than every lower point of the
round model over the same point of the first axis. -/
theorem radius_lt_of_bulge_pos {u u' : ℝ} (hb : 0 < bulge k u)
    (hX : model hk Γ u' 0 = model hk Γ u 0) (hc : cos (π * u') < cos (π * u)) :
    radius hk Γ u' < radius hk Γ u := by
  obtain ⟨m, v, hv1, hv2, rfl⟩ := exists_stage_of_bulge_pos hk hb
  have hcu : cos (π * (((2 * k : ℕ) : ℝ) + v + m * (2 * k + 2))) = cos (π * v) := by
    rw [cos_add_int_mul, cos_stage, Even.neg_one_pow ⟨k, by ring⟩, one_mul]
  rw [hcu] at hc
  obtain ⟨b, m', v', hb', hv1', hv2', rfl⟩ :=
    exists_stage_of_cos_lt k (hc.trans_le (cos_le_neg_of_mem hv1.le hv2.le))
  have hcu' : cos (π * (((2 * b : ℕ) : ℝ) + v' + m' * (2 * k + 2))) = cos (π * v') := by
    rw [cos_add_int_mul, cos_stage, Even.neg_one_pow ⟨b, by ring⟩, one_mul]
  rw [hcu'] at hc
  have e := model_stage_eq_pt hk hΓ (r := 2 * k) (by omega) (by linarith) hv2
    (Or.inr (Or.inl (by linarith)))
  have e' := model_stage_eq_pt hk hΓ (r := 2 * b) (by omega) (by linarith) hv2'
    (Or.inr (Or.inl (by linarith)))
  rw [bulge_add_int_mul] at hb
  rw [radius_add_int_mul, radius_add_int_mul, radius, radius, e, e']
  rw [model_add_int_mul, model_add_int_mul, e, e'] at hX
  have hy : ∀ x : ℝ, pt k x 1 = 0 := fun x => rfl
  have hx : ∀ x : ℝ, pt k x 0 = X k x := fun x => rfl
  rw [hy, hy]
  rw [hx, hx] at hX
  rcases Nat.lt_or_ge b k with hlt | hge
  · rw [bulge_stage hk (r := 2 * b) (by omega) (by omega) (by linarith) (by linarith)]
    linarith
  · obtain rfl : k = b := le_antisymm hge hb'
    rw [X_stage_last rfl (by linarith) (by linarith),
      X_stage_last rfl (by linarith) (by linarith)] at hX
    have hT : T v' = T v := by
      have hpos : (0 : ℝ) < 2 * k + 1 := by positivity
      have : (2 * (k : ℝ) + 1) * T v' = (2 * k + 1) * T v := by linarith
      exact mul_left_cancel₀ hpos.ne' this
    rcases T_eq_imp hv2' hv2 hT with h | h
    · linarith [h.1]
    · rw [h] at hc
      exact absurd hc (lt_irrefl _)

omit hΓ in
/-- Two parameters of the round curve that differ by an even integer and have the same first
coordinate and the same radius differ by a period: they are the same point of the loop of
configurations. -/
theorem exists_int_mul_of_loop {π₀ : Equiv.Perm (Fin (k + 1))}
    (hloop : IsConfLoop π₀ (loopRadius hk Γ) (loopHeight hk Γ)) {u u' : ℝ} (j : ℤ)
    (hj : u - u' = 2 * j) (hX : model hk Γ u 0 = model hk Γ u' 0)
    (hρ : radius hk Γ u = radius hk Γ u') : ∃ m : ℤ, u - u' = m * (2 * k + 2) := by
  have hN : (0 : ℤ) < (k + 1 : ℕ) := by positivity
  have h0 := Int.emod_nonneg j hN.ne'
  have h1 := Int.emod_lt_of_pos j hN
  have h2 := Int.emod_add_mul_ediv j ((k + 1 : ℕ) : ℤ)
  have hπ := pi_pos
  set a : Fin (k + 1) := ⟨(j % ((k + 1 : ℕ) : ℤ)).toNat, by omega⟩ with ha
  have hav : ((a : ℕ) : ℝ) = ((j % ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
    rw [ha, ← Int.cast_natCast, Int.toNat_of_nonneg h0]
  have h2' : ((j % ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) +
      (k + 1) * ((j / ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = j := by
    exact_mod_cast h2
  have eu : (2 * ((a : ℕ) : ℝ) + π * u' / π) +
      ((j / ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (2 * k + 2) = u := by
    rw [hav, mul_div_cancel_left₀ _ hπ.ne']
    linarith
  have eu' : 2 * (((0 : Fin (k + 1)) : ℕ) : ℝ) + π * u' / π = u' := by
    rw [mul_div_cancel_left₀ _ hπ.ne']
    simp
  have hr : loopRadius hk Γ a (π * u') = loopRadius hk Γ 0 (π * u') := by
    rw [loopRadius, loopRadius, ← model_add_int_mul hk Γ _ (j / ((k + 1 : ℕ) : ℤ)), eu, eu', hX]
  have hz : loopHeight hk Γ a (π * u') = loopHeight hk Γ 0 (π * u') := by
    rw [loopHeight, loopHeight, ← radius_add_int_mul hk Γ _ (j / ((k + 1 : ℕ) : ℤ)), eu, eu', hρ]
  have ha0 : a = 0 := hloop.inj (π * u') a 0 hr hz
  have hmod : j % ((k + 1 : ℕ) : ℤ) = 0 := by
    have := congrArg Fin.val ha0
    simp only [ha, Fin.val_zero] at this
    omega
  refine ⟨j / ((k + 1 : ℕ) : ℤ), ?_⟩
  rw [hmod] at h2'
  rw [hj]
  push_cast at h2' ⊢
  linarith

/-- **The heights of the round curve and of the serpentine are in the same order** at any two
points of the round curve that lie over the same point of the plane of the first two
coordinates. -/
theorem roundCurve_sep {π₀ : Equiv.Perm (Fin (k + 1))}
    (hloop : IsConfLoop π₀ (loopRadius hk Γ) (loopHeight hk Γ)) {u u' : ℝ}
    (hX : model hk Γ u 0 = model hk Γ u' 0)
    (hY : radius hk Γ u * sin (π * u) = radius hk Γ u' * sin (π * u'))
    (hne : ¬∃ m : ℤ, u - u' = m * (2 * k + 2)) :
    0 < (radius hk Γ u * cos (π * u) - radius hk Γ u' * cos (π * u')) * (Z k u - Z k u') := by
  have hμ : (0 : ℝ) < (2 * k + 1) ^ 2 := by positivity
  -- the case of a strictly larger cosine
  have key : ∀ u u' : ℝ, model hk Γ u 0 = model hk Γ u' 0 →
      radius hk Γ u * sin (π * u) = radius hk Γ u' * sin (π * u') →
      cos (π * u') < cos (π * u) →
      radius hk Γ u' * cos (π * u') < radius hk Γ u * cos (π * u) ∧ Z k u' < Z k u := by
    intro u u' hX hY hc
    have hρ : 0 < radius hk Γ u := lt_of_lt_of_le one_pos (one_le_radius hk hΓ u)
    have hρ' : 0 < radius hk Γ u' := lt_of_lt_of_le one_pos (one_le_radius hk hΓ u')
    refine ⟨mul_cos_lt_mul_cos hρ hρ' hY hc, ?_⟩
    rw [Z_eq, Z_eq]
    by_cases hb : 0 < bulge k u
    · exfalso
      have hlt := radius_lt_of_bulge_pos hk hΓ hb hX.symm hc
      obtain ⟨m, v, hv1, hv2, rfl⟩ := exists_stage_of_bulge_pos hk hb
      have hcu : cos (π * (((2 * k : ℕ) : ℝ) + v + m * (2 * k + 2))) ≤ -cos (π / 4) := by
        rw [cos_add_int_mul, cos_stage, Even.neg_one_pow ⟨k, by ring⟩, one_mul]
        exact cos_le_neg_of_mem hv1.le hv2.le
      have h0 : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      set θ := π * (((2 * k : ℕ) : ℝ) + v + m * (2 * k + 2)) with hθ
      set θ' := π * u' with hθ'
      have h1 := sin_sq_add_cos_sq θ
      have h2 := sin_sq_add_cos_sq θ'
      have hsin : sin θ' ^ 2 < sin θ ^ 2 := by nlinarith
      have hsq : radius hk Γ (((2 * k : ℕ) : ℝ) + v + m * (2 * k + 2)) ^ 2 * sin θ ^ 2 =
          radius hk Γ u' ^ 2 * sin θ' ^ 2 := by
        rw [← mul_pow, ← mul_pow, hY]
      have hρsq : radius hk Γ u' ^ 2 < radius hk Γ (((2 * k : ℕ) : ℝ) + v + m * (2 * k + 2)) ^ 2 :=
        pow_lt_pow_left₀ hlt hρ'.le two_ne_zero
      have h3 : radius hk Γ u' ^ 2 * sin θ' ^ 2 ≤ radius hk Γ u' ^ 2 * sin θ ^ 2 :=
        mul_le_mul_of_nonneg_left hsin.le (by positivity)
      have h4 : radius hk Γ u' ^ 2 * sin θ ^ 2 <
          radius hk Γ (((2 * k : ℕ) : ℝ) + v + m * (2 * k + 2)) ^ 2 * sin θ ^ 2 :=
        mul_lt_mul_of_pos_right hρsq (lt_of_le_of_lt (sq_nonneg _) hsin)
      linarith
    · have hb0 : bulge k u = 0 := le_antisymm (not_lt.1 hb) (bulge_nonneg hk u)
      have hb' := bulge_nonneg hk u'
      rw [hb0]
      nlinarith
  rcases lt_trichotomy (cos (π * u')) (cos (π * u)) with hc | hc | hc
  · obtain ⟨h1, h2⟩ := key u u' hX hY hc
    exact mul_pos (by linarith) (by linarith)
  · -- equal cosines
    have hρ : 0 < radius hk Γ u := lt_of_lt_of_le one_pos (one_le_radius hk hΓ u)
    have hρ' : 0 < radius hk Γ u' := lt_of_lt_of_le one_pos (one_le_radius hk hΓ u')
    have h1 := sin_sq_add_cos_sq (π * u)
    have h2 := sin_sq_add_cos_sq (π * u')
    have hsq : sin (π * u) ^ 2 = sin (π * u') ^ 2 := by
      rw [hc] at h2
      linarith
    have hsin : sin (π * u) = sin (π * u') := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
      · exact h
      · have h3 : (radius hk Γ u + radius hk Γ u') * sin (π * u') = 0 := by
          rw [h] at hY
          linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · linarith
        · rw [h, h4, neg_zero]
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc.symm hsin)
    have hj' : u - u' = 2 * j := by
      have hπ := pi_pos
      have : π * (u - u') = π * (2 * j) := by linarith
      exact mul_left_cancel₀ hπ.ne' this
    have hρne : radius hk Γ u ≠ radius hk Γ u' := fun h =>
      hne (exists_int_mul_of_loop hk hloop j hj' hX h)
    have hs0 : sin (π * u) = 0 := by
      by_contra h0
      apply hρne
      rw [← hsin] at hY
      exact mul_right_cancel₀ h0 hY
    have hs0' : sin (π * u') = 0 := by rw [← hsin]; exact hs0
    have hy := model_apply_one_of_sin_eq_zero hk hΓ hs0
    have hy' := model_apply_one_of_sin_eq_zero hk hΓ hs0'
    have hbne : bulge k u ≠ bulge k u' := fun h => hρne (by rw [radius, radius, hy, hy', h])
    have hcneg : cos (π * u) < 0 := by
      by_contra hcon
      push Not at hcon
      exact hbne (by rw [bulge_eq_zero_of_cos_nonneg hk hcon,
        bulge_eq_zero_of_cos_nonneg hk (hc ▸ hcon)])
    have hc1 : cos (π * u) = -1 := by
      have h3 : cos (π * u) ^ 2 = 1 := by
        rw [hs0] at h1
        linarith
      have h4 : (cos (π * u) - 1) * (cos (π * u) + 1) = 0 := by linear_combination h3
      rcases mul_eq_zero.1 h4 with h | h
      · linarith
      · linarith
    rw [Z_eq, Z_eq, hc, hc1, radius, radius, hy, hy']
    have hd : bulge k u - bulge k u' ≠ 0 := sub_ne_zero.2 hbne
    have hpos : 0 < (bulge k u - bulge k u') ^ 2 := by positivity
    nlinarith
  · obtain ⟨h1, h2⟩ := key u' u hX.symm hY.symm hc
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

end Model

/-- **The height step.** The round curve of a braid in the box is isotopic to the curve with the
same first two coordinates and the heights of the serpentine: the heights move along segments,
and at any two points over the same point of the plane of the first two coordinates the two
heights are in the same order. -/
theorem exists_isotopicB_midCurve (hk : 1 ≤ k) {v : List (Fin (k + 1 - 1) × Bool)} {σ : ℝ → ℝ}
    {Γ : Fin (2 * k + 1) → ℝ → ℂ} (h : IsBoxContent v σ Γ)
    (hloop : IsConfLoop (strandPerm (v ++ cycleWord false k)) (loopRadius hk Γ)
      (loopHeight hk Γ))
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ t, L 0 t = roundCurve hk Γ ((k + 1) * t / π)) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' ∧ ∀ t, L' 0 t = midCurve hk Γ ((k + 1) * t / π) := by
  have hΓ := h.isBraidFamily
  have hπ := pi_pos
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  -- the parameter of the serpentine
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun t => (k + 1) * t / π := ⟨_, rfl⟩
  have hcd : ∀ t, HasDerivAt c ((k + 1) / π) t := fun t => by
    have := ((hasDerivAt_id t).const_mul ((k : ℝ) + 1)).div_const π
    rw [hc]
    simpa using this
  have hcs : ContDiff ℝ ∞ c := by
    rw [hc]
    exact (contDiff_const.mul contDiff_id).div_const _
  have hcp : ∀ t, c (t + 2 * π) = c t + (2 * k + 2) := fun t => by
    rw [hc]
    field_simp
  have hct : ∀ t, (k + 1) * t / π = c t := fun t => by rw [hc]
  simp only [hct] at hL ⊢
  have hf : ContDiff ℝ ∞ fun t => Z k (c t) := (contDiff_Z k).comp hcs
  have hper : Function.Periodic (fun t => Z k (c t)) (2 * π) := fun t => by
    simp only [hcp, Z_add]
  have h0 : ∀ t, L 0 t 0 = model hk Γ (c t) 0 := fun t => by rw [hL]; rfl
  have h1 : ∀ t, L 0 t 1 = radius hk Γ (c t) * sin (π * c t) := fun t => by rw [hL]; rfl
  have h2 : ∀ t, L 0 t 2 = radius hk Γ (c t) * cos (π * c t) := fun t => by rw [hL]; rfl
  have hsep : ∀ s t, (∀ j, j ≠ (2 : Fin 3) → L 0 s j = L 0 t j) →
      (¬∃ m : ℤ, s - t = m * (2 * π)) → 0 < (L 0 s 2 - L 0 t 2) * (Z k (c s) - Z k (c t)) := by
    intro s t hst hne
    have e0 := hst 0 (by decide)
    have e1 := hst 1 (by decide)
    rw [h0, h0] at e0
    rw [h1, h1] at e1
    rw [h2, h2]
    refine roundCurve_sep hk hΓ hloop e0 e1 fun ⟨m, hm⟩ => hne ⟨m, ?_⟩
    rw [hc] at hm
    field_simp at hm
    linarith
  have hreg : ∀ t, (∀ j, j ≠ (2 : Fin 3) → deriv (fun τ => L 0 τ j) t = 0) →
      0 < deriv (fun τ => L 0 τ 2) t * deriv (fun t => Z k (c t)) t := by
    intro t ht
    have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → ∀ t,
        deriv (fun τ => g (c τ)) t = deriv g (c t) * ((k + 1) / π) := fun g hg t =>
      ((hg.differentiable (by simp) (c t)).hasDerivAt.comp t (hcd t)).deriv
    have hc0 : (0 : ℝ) < (k + 1) / π := by positivity
    have hsin : ContDiff ℝ ∞ fun u : ℝ => sin (π * u) :=
      contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hcos : ContDiff ℝ ∞ fun u : ℝ => cos (π * u) :=
      contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have d0 := ht 0 (by decide)
    have d1 := ht 1 (by decide)
    rw [funext h0, key _ (contDiff_model_apply hk hΓ 0)] at d0
    rw [funext h1, key _ ((contDiff_radius hk hΓ).mul hsin)] at d1
    have d0' : deriv (fun u => model hk Γ u 0) (c t) = 0 := by
      rcases mul_eq_zero.1 d0 with h | h
      · exact h
      · exact absurd h hc0.ne'
    have d1' : deriv (fun u => radius hk Γ u * sin (π * u)) (c t) = 0 := by
      rcases mul_eq_zero.1 d1 with h | h
      · exact h
      · exact absurd h hc0.ne'
    have hpos := deriv_radius_mul_cos_mul_deriv_Z_pos hk hΓ d0' d1'
    rw [funext h2, key _ ((contDiff_radius hk hΓ).mul hcos), key _ (contDiff_Z k)]
    have e : deriv (fun u => radius hk Γ u * cos (π * u)) (c t) * ((k + 1) / π) *
        (deriv (Z k) (c t) * ((k + 1) / π)) =
        deriv (fun u => radius hk Γ u * cos (π * u)) (c t) * deriv (Z k) (c t) *
          ((k + 1) / π) ^ 2 := by ring
    rw [e]
    positivity
  obtain ⟨L', hiso, hL'⟩ := Knot.Link.exists_isotopic_update_coord L 2 hf hper hsep hreg
  refine ⟨L', hiso, fun t => ?_⟩
  rw [hL', hL, midCurve, roundCurve]
  ext j
  fin_cases j <;> simp

end ShortCircuitClosure

end Braid
