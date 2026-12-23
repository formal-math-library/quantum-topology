/-
One-variable estimates for the times of a band of saddles.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceModel

/-!
# Times along the orbits of a band, one variable

A time along an orbit equal to the height far down, to the height plus an exit time far up, and
passing the middle of a saddle in between, is increasing when the differences are non-negative in
the two switching intervals; in a handle they are so when these are far out.

## Main results

* `BordismPresentation.Signature.exists_hasDerivAt_switched`: the derivative of the switched time.
* `BordismPresentation.Signature.log_norm_snd_le`: the estimate in a handle.
-/

open scoped ContDiff Topology
open Set Filter MonotoneInterpolation
open Canon.RokhlinTrace

noncomputable section

namespace BordismPresentation.Signature

/-- The switch has no derivative outside its interval. -/
theorem deriv_switch_eq_zero {a b T : ℝ} (hab : a < b) (hT : T ∉ Icc a b) :
    deriv (switch a b) T = 0 := by
  rcases lt_or_ge T a with h | h
  · have : switch a b =ᶠ[𝓝 T] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with s hs using switch_of_le hab hs.le
    rw [this.deriv_eq, deriv_const]
  · have : switch a b =ᶠ[𝓝 T] fun _ => 1 := by
      filter_upwards [lt_mem_nhds (show b < T from not_le.1 fun hb => hT ⟨h, hb⟩)] with s hs
      exact switch_of_ge hab hs.le
    rw [this.deriv_eq, deriv_const]

/-- The switch has non-negative derivative times a quantity non-negative on its interval. -/
theorem deriv_switch_mul_nonneg {a b T u : ℝ} (hab : a < b) (hu : T ∈ Icc a b → 0 ≤ u) :
    0 ≤ deriv (switch a b) T * u := by
  by_cases hT : T ∈ Icc a b
  · exact mul_nonneg (deriv_switch_nonneg hab T) (hu hT)
  · rw [deriv_switch_eq_zero hab hT, zero_mul]

/-- The time which is the height far down and the height plus `e` far up. -/
def directTime (M e T : ℝ) : ℝ := T + switch (M - 1) M T * e

/-- The time which is the height far down, `m` in the middle and the height plus `e` far up. -/
def middledTime (M e m T : ℝ) : ℝ :=
  T + switch (-M) (-M + 1) T * (m - T) + switch (M - 1) M T * (T + e - m)

/-- The direct time increases. -/
theorem exists_hasDerivAt_direct {M e T : ℝ} (he : T ∈ Icc (M - 1) M → 0 ≤ e) :
    ∃ d, 0 < d ∧ HasDerivAt (directTime M e) d T := by
  refine ⟨1 + deriv (switch (M - 1) M) T * e, ?_, ?_⟩
  · linarith [deriv_switch_mul_nonneg (sub_one_lt M) he]
  · exact (hasDerivAt_id T).add
      (((contDiff_switch _ _).differentiable (by simp) T).hasDerivAt.mul_const e)

/-- The switched time increases. -/
theorem exists_hasDerivAt_switched {M e T d : ℝ} {m : ℝ → ℝ} (hM : 1 ≤ M)
    (hm : HasDerivAt m d T) (hd : 0 < d) (h₁ : T ∈ Icc (-M) (-M + 1) → 0 ≤ m T - T)
    (h₂ : T ∈ Icc (M - 1) M → 0 ≤ T + e - m T) :
    ∃ d', 0 < d' ∧ HasDerivAt (fun T => middledTime M e (m T) T) d' T := by
  set a := switch (-M) (-M + 1) T
  set b := switch (M - 1) M T
  set a' := deriv (switch (-M) (-M + 1)) T
  set b' := deriv (switch (M - 1) M) T
  refine ⟨1 + (a' * (m T - T) + a * (d - 1)) + (b' * (T + e - m T) + b * (1 - d)), ?_, ?_⟩
  · have := deriv_switch_mul_nonneg (lt_add_one (-M)) h₁
    have := deriv_switch_mul_nonneg (sub_one_lt M) h₂
    have ha := switch_nonneg (-M) (-M + 1) T
    have ha' := switch_le_one (-M) (-M + 1) T
    have hb' := switch_le_one (M - 1) M T
    rcases eq_or_lt_of_le (switch_nonneg (M - 1) M T) with hb | hb
    · rw [show b = 0 from hb.symm] at *
      rcases eq_or_lt_of_le ha with h | h
      · rw [show a = 0 from h.symm] at *
        linarith
      · nlinarith [mul_pos h hd]
    · have : -M + 1 ≤ T := le_of_not_gt fun hlt => hb.ne'
        (switch_of_le (sub_one_lt M) (by linarith))
      rw [show a = 1 from switch_of_ge (lt_add_one (-M)) this] at *
      nlinarith [mul_le_mul_of_nonneg_right hb' hd.le]
  · have hs : ∀ a b : ℝ, HasDerivAt (switch a b) (deriv (switch a b) T) T := fun a b =>
      ((contDiff_switch a b).differentiable (by simp) T).hasDerivAt
    exact ((hasDerivAt_id T).add ((hs _ _).mul (hm.sub (hasDerivAt_id T)))).add
      ((hs _ _).mul (((hasDerivAt_id T).add_const e).sub hm))

/-- Over a tube point of radius at most two, high up, the logarithm of the second radius is at
most half the height and one. -/
theorem log_norm_snd_le {p : ℂ × ℂ} (hp : ‖p.1‖ * ‖p.2‖ ≤ 2) (hT : 2 ≤ (handleTube p).2) :
    Real.log ‖p.2‖ ≤ ((handleTube p).2 + 2) / 2 := by
  have h : (2 : ℝ) ≤ ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 := hT
  have hy : 0 < ‖p.2‖ := by nlinarith [norm_nonneg p.2, sq_nonneg ‖p.1‖]
  have hx : ‖p.1‖ ^ 2 ≤ 2 := by
    nlinarith [pow_le_pow_left₀ (mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)) hp 2,
      sq_nonneg ‖p.1‖]
  have := Real.log_le_sub_one_of_pos (pow_pos hy 2)
  rw [Real.log_pow, Nat.cast_ofNat] at this
  show _ ≤ (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 + 2) / 2
  linarith

/-- Over a tube point of radius at most two, far down, the logarithm of the first radius is at
most one less half the height. -/
theorem log_norm_fst_le {p : ℂ × ℂ} (hp : ‖p.1‖ * ‖p.2‖ ≤ 2) (hT : (handleTube p).2 ≤ -2) :
    Real.log ‖p.1‖ ≤ (2 - (handleTube p).2) / 2 := by
  have h := log_norm_snd_le (p := p.swap) ((mul_comm _ _).trans_le hp)
    (show 2 ≤ ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 by
      have : ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 ≤ -2 := hT
      linarith)
  simp only [handleTube, Prod.fst_swap, Prod.snd_swap] at h ⊢
  linarith

/-- The logarithm of the radius in the core decreases in the height. -/
theorem hasDerivAt_log_coreRadius {q : Circle × ℂ} {T : ℝ} (hq : (q, T) ∈ handleTarget) :
    HasDerivAt (fun T => -Real.log (coreRadius (q, T)))
      (2 * √(T ^ 2 + 4 * ‖q.2‖ ^ 2))⁻¹ T := by
  obtain ⟨h₁, h₂⟩ := inner_sq_pos hq
  set r : ℝ := √(T ^ 2 + 4 * ‖q.2‖ ^ 2) with hr
  have hin : HasDerivAt (fun T : ℝ => (-T + √(T ^ 2 + 4 * ‖q.2‖ ^ 2)) / 2)
      ((-1 + 2 * T / (2 * r)) / 2) T := by
    have h3 : HasDerivAt (fun T : ℝ => T ^ 2 + 4 * ‖q.2‖ ^ 2) (2 * T) T := by
      simpa using ((hasDerivAt_id T).pow 2).add_const (4 * ‖q.2‖ ^ 2)
    exact (((hasDerivAt_id T).neg.add (h3.sqrt h₁.ne'))).div_const 2
  have hr0 : 0 < r := Real.sqrt_pos.2 h₁
  have := ((hin.sqrt h₂.ne').log (Real.sqrt_pos.2 h₂).ne').neg
  refine this.congr_deriv ?_
  replace h₂ : 0 < (-T + r) / 2 := h₂
  have hs : √((-T + r) / 2) * √((-T + r) / 2) = (-T + r) / 2 := Real.mul_self_sqrt h₂.le
  rw [← hr, div_div, mul_assoc 2, hs]
  have hi : -T + r ≠ 0 := fun h => by simp [h] at h₂
  field_simp
  ring

end BordismPresentation.Signature

end
