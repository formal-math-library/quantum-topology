/-
The fixed vectors of a linear flow in the plane and the least and greatest turns.
-/
import Canon.Lemmas.EmbeddedContact.Ends.RotationNumber

/-!
# Turns and fixed vectors

The turns of the vectors under a linear flow in the plane from the time zero to one form an interval
of length below one half.  The flow preserves the area, so a vector that makes full turns is fixed
if it turns least or most.  The dimension of the space of fixed vectors is the number of ends of
the interval that are integers.

## Main definitions

* `EmbeddedContact.Ends.minTurns`, `EmbeddedContact.Ends.maxTurns`: the least and greatest turns.

## Main result

* `EmbeddedContact.Ends.finrank_fixed`: the dimension of the space of fixed vectors.
-/

open Complex Manifold3 Metric Module Set

noncomputable section

namespace EmbeddedContact.Ends

/-- The least number of turns of a vector. -/
def minTurns (Φ : ℝ → ℂ →L[ℝ] ℂ) : ℝ := sInf (turns Φ 1 '' sphere 0 1)

/-- The greatest number of turns of a vector. -/
def maxTurns (Φ : ℝ → ℂ →L[ℝ] ℂ) : ℝ := sSup (turns Φ 1 '' sphere 0 1)

section Linear

variable {A : ℂ →L[ℝ] ℂ} {v : ℂ}

private theorem cross_add_smul (v w : ℂ) (s t : ℝ) : cross (s • v + t • w) (A (s • v + t • w)) =
    s ^ 2 * cross v (A v) + s * t * (cross v (A w) + cross w (A v)) + t ^ 2 * cross w (A w) := by
  rw [map_add, map_smul, map_smul]
  simp only [cross_eq, real_smul, add_re, add_im, re_ofReal_mul, im_ofReal_mul]
  ring

private theorem cross_I_mul (v : ℂ) : cross v (I * v) = ‖v‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, cross_eq]
  simp

private theorem cross_self (v : ℂ) : cross v v = 0 := by
  rw [cross_eq]
  ring

private theorem cross_comm (v w : ℂ) : cross v w = -cross w v := by
  rw [cross_eq, cross_eq]
  ring

variable (hA : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) = 1) (hv : v ≠ 0)
include hA hv

/-- If a map which keeps the area fixes a vector, it turns all others to the same side. -/
private theorem cross_nonneg_or_nonpos (h : A v = v) :
    (∀ w, 0 ≤ cross w (A w)) ∨ ∀ w, cross w (A w) ≤ 0 := by
  have key (w : ℂ) : cross w (A w) = (w / v).im ^ 2 * cross (I * v) (A (I * v)) := by
    have h1 : w = (w / v).re • v + (w / v).im • (I * v) := by
      rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ hv]
    have h2 := cross_map (A : ℂ →ₗ[ℝ] ℂ) v (I * v)
    rw [hA, one_mul, ContinuousLinearMap.coe_coe, h] at h2
    nth_rw 1 2 [h1]
    rw [cross_add_smul, h, h2, cross_self, cross_comm (I * v) v]
    ring
  rcases le_total 0 (cross (I * v) (A (I * v))) with h1 | h1
  · exact .inl fun w => key w ▸ mul_nonneg (sq_nonneg _) h1
  · exact .inr fun w => key w ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h1

/-- If a map which keeps the area turns all vectors to the same side, its eigenvectors with positive
eigenvalues are fixed. -/
private theorem apply_eq_of_cross {l e : ℝ} (hl : 0 < l) (h : A v = l • v) (he : e ≠ 0)
    (hc : ∀ w, 0 ≤ e * cross w (A w)) : A v = v := by
  have h1 := cross_map (A : ℂ →ₗ[ℝ] ℂ) v (I * v)
  have hs (r : ℝ) (x y : ℂ) : cross (r • x) y = r * cross x y := by
    simp only [cross_eq, real_smul, re_ofReal_mul, im_ofReal_mul]
    ring
  rw [hA, one_mul, ContinuousLinearMap.coe_coe, h, hs, cross_I_mul] at h1
  have h2 (s : ℝ) : 0 ≤ s * (e * (cross v (A (I * v)) - l * ‖v‖ ^ 2)) +
      e * cross (I * v) (A (I * v)) := by
    have h3 := hc (s • v + (1 : ℝ) • (I * v))
    rw [cross_add_smul, h, cross_comm v (l • v), cross_comm (I * v) (l • v), hs, hs, cross_self,
      cross_I_mul] at h3
    linarith
  have h3 : e * (cross v (A (I * v)) - l * ‖v‖ ^ 2) = 0 := by
    by_contra h4
    have h5 := h2 (-(e * cross (I * v) (A (I * v)) + 1) /
      (e * (cross v (A (I * v)) - l * ‖v‖ ^ 2)))
    rw [div_mul_cancel₀ _ h4] at h5
    linarith
  rw [sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left he), ← mul_assoc] at h1
  have h4 := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hv)) (h1.trans (one_mul _).symm)
  rw [h, show l = 1 by nlinarith, one_smul]

end Linear

variable {S : ℝ → ℂ →L[ℝ] ℂ} {Φ : ℝ → ℂ →L[ℝ] ℂ} (hS : IsSymmetricLoop S)
  (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t)

/-- A vector is turned by the flow. -/
theorem exists_apply_eq_exp (hc : Continuous Φ) (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) {v : ℂ}
    (hv : ∀ t, Φ t v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ Φ 1 v = r * exp ((2 * Real.pi * turns Φ 1 v : ℝ) * I) * v := by
  obtain ⟨φ, hφ, h⟩ := exists_argument zero_le_one hc.continuousOn fun t _ => hv t
  obtain ⟨r, hr, er⟩ := h 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨s, hs, es⟩ := h 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨s / r, div_pos hs hr, ?_⟩
  have h2 : v = r * exp (φ 0 * I) := by simpa [h0] using er
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [turns_eq zero_le_one hφ h, mul_div_cancel₀ _ Real.two_pi_pos.ne', es, h2,
    ofReal_sub, sub_mul, exp_sub, ofReal_div]
  field_simp [exp_ne_zero]

include hS h0 hΦ

private theorem isCompact_turns : IsCompact (turns Φ 1 '' sphere 0 1) :=
  (isCompact_sphere 0 1).image_of_continuousOn fun _ hv => (continuousAt_turns
    (continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt) (injective_flow hS h0 hΦ)
    zero_le_one (ne_of_mem_sphere hv one_ne_zero)).continuousWithinAt

/-- Some vector turns least. -/
theorem exists_turns_eq_minTurns : ∃ v : ℂ, v ≠ 0 ∧ turns Φ 1 v = minTurns Φ :=
  have ⟨v, hv, h⟩ := (isCompact_turns hS h0 hΦ).sInf_mem ⟨_, mem_image_of_mem _ (x := 1) (by simp)⟩
  ⟨v, ne_of_mem_sphere hv one_ne_zero, h⟩

/-- Some vector turns most. -/
theorem exists_turns_eq_maxTurns : ∃ v : ℂ, v ≠ 0 ∧ turns Φ 1 v = maxTurns Φ :=
  have ⟨v, hv, h⟩ := (isCompact_turns hS h0 hΦ).sSup_mem ⟨_, mem_image_of_mem _ (x := 1) (by simp)⟩
  ⟨v, ne_of_mem_sphere hv one_ne_zero, h⟩

/-- All vectors turn between the least and the greatest turns. -/
theorem turns_mem_Icc {v : ℂ} (hv : v ≠ 0) : turns Φ 1 v ∈ Icc (minTurns Φ) (maxTurns Φ) := by
  have h1 : turns Φ 1 v ∈ turns Φ 1 '' sphere 0 1 := ⟨(‖v‖⁻¹ : ℝ) • v,
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv), turns_smul zero_le_one
      (fun t _ => (hΦ t).continuousAt.continuousWithinAt) (fun t _ h =>
        hv (injective_flow hS h0 hΦ t (h.trans (map_zero _).symm)))
      (inv_ne_zero (norm_ne_zero_iff.2 hv))⟩
  exact ⟨csInf_le (isCompact_turns hS h0 hΦ).bddBelow h1,
    le_csSup (isCompact_turns hS h0 hΦ).bddAbove h1⟩

theorem maxTurns_lt : maxTurns Φ < minTurns Φ + 1 / 2 := by
  obtain ⟨v, hv, h⟩ := exists_turns_eq_minTurns hS h0 hΦ
  obtain ⟨w, hw, h'⟩ := exists_turns_eq_maxTurns hS h0 hΦ
  have h1 := abs_turns_sub_turns_lt zero_le_one (fun t _ => (hΦ t).continuousAt.continuousWithinAt)
    (fun t _ => injective_flow hS h0 hΦ t) hw hv
  rw [h, h'] at h1
  linarith [(abs_lt.1 h1).2]

/-- **The fixed vectors.**  The dimension of their space is the number of integers among the least
and the greatest turns. -/
theorem finrank_fixed [Decidable (∃ k : ℤ, minTurns Φ = k)] [Decidable (∃ k : ℤ, maxTurns Φ = k)] :
    finrank ℝ (LinearMap.eqLocus (Φ 1 : ℂ →ₗ[ℝ] ℂ) LinearMap.id) =
      (if ∃ k : ℤ, minTurns Φ = k then 1 else 0) + if ∃ k : ℤ, maxTurns Φ = k then 1 else 0 := by
  set F := LinearMap.eqLocus (Φ 1 : ℂ →ₗ[ℝ] ℂ) LinearMap.id
  have hF (v : ℂ) : v ∈ F ↔ Φ 1 v = v := Iff.rfl
  have hA := det_flow hS h0 hΦ 1
  have hexp {v : ℂ} (hv : v ≠ 0) := exists_apply_eq_exp (continuous_iff_continuousAt.2 fun t =>
    (hΦ t).continuousAt) h0 fun t h => hv (injective_flow hS h0 hΦ t (h.trans (map_zero _).symm))
  have hmem {v : ℂ} (hv : v ≠ 0) := turns_mem_Icc hS h0 hΦ hv
  have hlt := maxTurns_lt hS h0 hΦ
  -- the side to which a vector is turned
  have hq {v : ℂ} (hv : v ≠ 0) (k : ℤ) : ∃ r : ℝ, 0 < r ∧
      cross v (Φ 1 v) = r * Real.sin (2 * Real.pi * (turns Φ 1 v - k)) := by
    obtain ⟨r, hr, h⟩ := hexp hv
    refine ⟨r * ‖v‖ ^ 2, mul_pos hr (pow_pos (norm_pos_iff.2 hv) 2), ?_⟩
    rw [h, mul_sub, mul_comm (2 * Real.pi) (k : ℝ), Real.sin_sub_int_mul_two_pi, cross,
      ← normSq_eq_norm_sq, mul_left_comm, ← normSq_eq_conj_mul_self, im_mul_ofReal, im_ofReal_mul,
      exp_ofReal_mul_I_im]
    ring
  -- fixed vectors make full turns
  have hint {v : ℂ} (hv : v ≠ 0) (h : Φ 1 v = v) : ∃ k : ℤ, turns Φ 1 v = k := by
    obtain ⟨r, hr, h1⟩ := hexp hv
    have h2 := mul_right_cancel₀ hv ((h1.symm.trans h).trans (one_mul v).symm)
    have h3 := congrArg norm h2
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_one, norm_real, Real.norm_of_nonneg hr.le]
      at h3
    rw [h3, ofReal_one, one_mul, exp_eq_one_iff] at h2
    obtain ⟨n, hn⟩ := h2
    refine ⟨n, ?_⟩
    have h4 : ((2 * Real.pi * turns Φ 1 v : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ I_ne_zero (hn.trans ?_)
      push_cast
      ring
    have h5 := ofReal_injective h4
    rw [mul_comm] at h5
    exact mul_right_cancel₀ Real.two_pi_pos.ne' h5
  -- a vector that makes full turns is an eigenvector
  have heig {v : ℂ} (hv : v ≠ 0) {k : ℤ} (h : turns Φ 1 v = k) :
      ∃ r : ℝ, 0 < r ∧ Φ 1 v = r • v := by
    obtain ⟨r, hr, h1⟩ := hexp hv
    refine ⟨r, hr, h1.trans ?_⟩
    have h2 : ((2 * Real.pi * turns Φ 1 v : ℝ) : ℂ) * I = k * (2 * Real.pi * I) := by
      rw [h]
      push_cast
      ring
    rw [h2, exp_int_mul_two_pi_mul_I, mul_one, real_smul]
  -- and it is fixed if it turns least or most
  have hmin {v : ℂ} (hv : v ≠ 0) {k : ℤ} (hk : minTurns Φ = k) (h : turns Φ 1 v = k) :
      Φ 1 v = v := by
    obtain ⟨r, hr, h1⟩ := heig hv h
    refine apply_eq_of_cross hA hv hr h1 one_ne_zero fun w => ?_
    rcases eq_or_ne w 0 with rfl | hw
    · simp [cross]
    obtain ⟨s, hs, h2⟩ := hq hw k
    rw [one_mul, h2]
    refine mul_nonneg hs.le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · exact mul_nonneg Real.two_pi_pos.le (by linarith [(hmem hw).1])
    · nlinarith [(hmem hw).2, Real.pi_pos]
  have hmax {v : ℂ} (hv : v ≠ 0) {k : ℤ} (hk : maxTurns Φ = k) (h : turns Φ 1 v = k) :
      Φ 1 v = v := by
    obtain ⟨r, hr, h1⟩ := heig hv h
    refine apply_eq_of_cross hA hv hr h1 (neg_ne_zero.2 one_ne_zero) fun w => ?_
    rcases eq_or_ne w 0 with rfl | hw
    · simp [cross]
    obtain ⟨s, hs, h2⟩ := hq hw k
    rw [neg_one_mul, neg_nonneg, h2]
    refine mul_nonpos_of_nonneg_of_nonpos hs.le (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
    · exact mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le (by linarith [(hmem hw).2])
    · nlinarith [(hmem hw).1, Real.pi_pos]
  -- if a vector is fixed, then one of the ends is an integer
  have hend {v : ℂ} (hv : v ≠ 0) (h : Φ 1 v = v) :
      (∃ k : ℤ, minTurns Φ = k) ∨ ∃ k : ℤ, maxTurns Φ = k := by
    obtain ⟨k, hk⟩ := hint hv h
    have h1 := hmem hv
    rw [hk] at h1
    rcases cross_nonneg_or_nonpos hA hv h with h2 | h2
    · obtain ⟨w, hw, h3⟩ := exists_turns_eq_minTurns hS h0 hΦ
      refine .inl ⟨k, h1.1.antisymm ?_⟩
      by_contra! h4
      obtain ⟨s, hs, h5⟩ := hq hw k
      have h6 := h2 w
      rw [h5, h3] at h6
      refine h6.not_gt (mul_neg_of_pos_of_neg hs (Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_))
      · exact mul_neg_of_pos_of_neg Real.two_pi_pos (by linarith)
      · nlinarith [h1.2, Real.pi_pos]
    · obtain ⟨w, hw, h3⟩ := exists_turns_eq_maxTurns hS h0 hΦ
      refine .inr ⟨k, le_antisymm ?_ h1.2⟩
      by_contra! h4
      obtain ⟨s, hs, h5⟩ := hq hw k
      have h6 := h2 w
      rw [h5, h3] at h6
      refine h6.not_gt (mul_pos hs (Real.sin_pos_of_pos_of_lt_pi ?_ ?_))
      · exact mul_pos Real.two_pi_pos (by linarith)
      · nlinarith [h1.1, Real.pi_pos]
  obtain ⟨v, hv, hv'⟩ := exists_turns_eq_minTurns hS h0 hΦ
  obtain ⟨w, hw, hw'⟩ := exists_turns_eq_maxTurns hS h0 hΦ
  have hone (h1 : F ≠ ⊥) (h2 : F ≠ ⊤) : finrank ℝ F = 1 := by
    have h3 := Submodule.finrank_lt h2
    rw [Complex.finrank_real_complex] at h3
    exact le_antisymm (Nat.lt_succ_iff.1 h3) (Submodule.one_le_finrank_iff.2 h1)
  split_ifs with h1 h2 h2
  · obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    have h3 := hmem hv
    have h4 : l = k := by
      rw [hk, hl] at hlt
      have h5 : (k : ℝ) ≤ l := hk ▸ hl ▸ h3.1.trans h3.2
      have h6 : l < k + 1 := by
        rw [← Int.cast_lt (R := ℝ)]
        push_cast
        linarith
      exact le_antisymm (Int.lt_add_one_iff.1 h6) (Int.cast_le.1 h5)
    have h5 : F = ⊤ := Submodule.eq_top_iff'.2 fun x => (hF x).2 <| by
      rcases eq_or_ne x 0 with rfl | hx
      · exact map_zero _
      · exact hmin hx hk (le_antisymm (h4 ▸ hl ▸ (hmem hx).2) (hk ▸ (hmem hx).1))
    rw [h5, finrank_top, Complex.finrank_real_complex]
  · obtain ⟨k, hk⟩ := h1
    exact hone ((Submodule.ne_bot_iff _).2 ⟨v, hmin hv hk (hv'.trans hk), hv⟩) fun h =>
      h2 (hw' ▸ hint hw ((hF w).1 (h ▸ Submodule.mem_top)))
  · obtain ⟨k, hk⟩ := h2
    exact hone ((Submodule.ne_bot_iff _).2 ⟨w, hmax hw hk (hw'.trans hk), hw⟩) fun h =>
      h1 (hv' ▸ hint hv ((hF v).1 (h ▸ Submodule.mem_top)))
  · have h3 : F = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
      by_contra h
      exact (hend h hx).elim h1 h2
    rw [h3, finrank_bot]

end EmbeddedContact.Ends
