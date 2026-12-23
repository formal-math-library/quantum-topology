/-
Immersed closed curves with a given turning.
-/
import Canon.Lemmas.BorderedFloer.PuncturedTorus.Homotopy
import Canon.Lemmas.BorderedFloer.RegularHomotopy.Oscillation
import Canon.Lemmas.BorderedFloer.RegularHomotopy.SmoothApprox

/-!
# Immersed closed curves with a given turning

A fast oscillation about a rotating direction makes a closed curve turn as often as the direction
does.  So a free homotopy class of closed curves in the punctured torus contains immersed curves of
every turning.

## Main results

* `BorderedFloer.RegularHomotopy.hasTurning_of_forall_ne`: velocities near a rotating direction.
* `BorderedFloer.RegularHomotopy.exists_hasTurning_eq`: curves of every turning.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace BorderedFloer.RegularHomotopy

/-- A smooth vector rotated by a smooth angle is smooth. -/
theorem contDiff_rotate {θ : ℝ → ℝ} {v : ℝ → ℝ × ℝ} (hθ : ContDiff ℝ ∞ θ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun t => rotate (θ t) (v t) :=
  ((hv.fst.mul hθ.cos).sub (hv.snd.mul hθ.sin)).prodMk
    ((hv.fst.mul hθ.sin).add (hv.snd.mul hθ.cos))

/-- A smooth curve whose velocity never points against a direction that rotates `m` times in a
period turns `m` times. -/
theorem hasTurning_of_forall_ne {γ : ℝ → ℝ × ℝ} {m : ℤ} (hγ : ContDiff ℝ ∞ γ)
    (hp : ∀ t, deriv γ (t + 1) = deriv γ t)
    (h : ∀ t, ∀ a : ℝ, 0 ≤ a → (a, 0) + rotate (-(2 * π * m * t)) (deriv γ t) ≠ 0) :
    HasTurning γ m := by
  let R : ℝ → ℝ × ℝ := fun t => rotate (-(2 * π * m * t)) (deriv γ t)
  let v : ℝ → ℂ := fun t => Complex.equivRealProdCLM.symm (R t)
  have hR : ContDiff ℝ ∞ R := contDiff_rotate (by fun_prop) (contDiff_infty_iff_deriv.1 hγ).2
  have hv (t : ℝ) : v t ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! hc
    refine h t (-(R t).1) ?_ ?_
    · simpa [v] using hc.1
    · have h1 : (R t).2 = 0 := by simpa [v] using hc.2
      exact Prod.ext (by simp [R]) (by simpa [R] using h1)
  have hR1 (t : ℝ) : R (t + 1) = R t := by
    simp only [R, hp]
    rw [show -(2 * π * m * (t + 1)) = -(2 * π * m * t) + (-m : ℤ) * (2 * π) by push_cast; ring,
      rotate_add_int_mul_two_pi]
  refine ⟨fun t => 2 * π * m * t + (Complex.log (v t)).im, ?_, fun t => ?_, fun t => ?_⟩
  · have h1 : ContDiff ℝ ∞ v := Complex.equivRealProdCLM.symm.contDiff.comp hR
    exact (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * π * m * t).add
      (Complex.imCLM.contDiff.comp (contDiff_iff_contDiffAt.2 fun t =>
        ((Complex.contDiffAt_log (hv t)).restrict_scalars ℝ).comp t h1.contDiffAt))
  · refine ⟨‖v t‖, norm_pos_iff.2 (Complex.slitPlane_ne_zero (hv t)), ?_⟩
    have h1 := Complex.norm_mul_cos_arg (v t)
    have h2 := Complex.norm_mul_sin_arg (v t)
    have h3 := rotate_neg_rotate (-(2 * π * m * t)) (deriv γ t)
    rw [neg_neg] at h3
    have h4 : (v t).re = (R t).1 := by simp [v]
    have h5 : (v t).im = (R t).2 := by simp [v]
    rw [← h3]
    change rotate _ (R t) = _
    simp only [rotate, Complex.log_im, cos_add, sin_add, ← h4, ← h5, ← h1, ← h2]
    ext <;> ring
  · simp only [v, hR1]
    ring

/-- **Curves of every turning.**  An immersed closed curve in the punctured torus is freely
homotopic to immersed curves that turn as often as one likes. -/
theorem exists_hasTurning_eq {γ : ℝ → ℝ × ℝ} (hγ : IsImmersedCurve γ) (m : ℤ) :
    ∃ δ, IsImmersedCurve δ ∧ IsFreelyHomotopic γ δ ∧ HasTurning δ m := by
  obtain ⟨⟨hc, ⟨p, hp⟩, ha⟩, hs, -⟩ := hγ
  obtain ⟨M, hM, hM'⟩ := exists_bound ((contDiff_infty_iff_deriv.1 hs).2.continuous)
    (deriv_add_one hp)
  obtain ⟨ε, hε, hε'⟩ := exists_margin (F := fun _ => γ) (hc.comp continuous_snd)
    (fun _ _ => hp) fun _ _ => ha
  set R := 10 * (M + 1)
  have hR : 0 < R := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (R * (2 * π * |(m : ℝ)|)) (2 * R / ε))
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hN.le)
  let w : ℝ → ℝ × ℝ := fun t => (R / N) • rotate (2 * π * m * t) (wiggle (N * t))
  have hw (t : ℝ) : HasDerivAt w ((R / N) •
      (rotate (2 * π * m * t) ((N : ℝ) • wiggleVelocity (N * t)) +
        (2 * π * m) • rotate (2 * π * m * t) (-(wiggle (N * t)).2, (wiggle (N * t)).1))) t :=
    (hasDerivAt_rotate (by simpa using (hasDerivAt_id t).const_mul (2 * π * m))
      ((hasDerivAt_wiggle (N * t)).scomp t
        (by simpa using (hasDerivAt_id t).const_mul (N : ℝ)))).const_smul (R / N)
  have hws : ContDiff ℝ ∞ w :=
    (contDiff_rotate (θ := fun t => 2 * π * m * t) (v := fun t => wiggle (N * t)) (by fun_prop)
      (contDiff_wiggle.comp (contDiff_const.mul contDiff_id))).const_smul (R / N)
  have hw1 (t : ℝ) : w (t + 1) = w t := by
    simp only [w]
    rw [show 2 * π * m * (t + 1) = 2 * π * m * t + m * (2 * π) by ring, rotate_add_int_mul_two_pi,
      show (N : ℝ) * (t + 1) = N * t + ((N : ℤ) : ℝ) by push_cast; ring, wiggle_add_intCast]
  have hwε (t : ℝ) : ‖w t‖ < ε := by
    have h1 := (le_max_right _ _).trans_lt hN
    rw [div_lt_iff₀ hε] at h1
    calc ‖w t‖ = R / N * ‖rotate (2 * π * m * t) (wiggle (N * t))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ R / N * (2 * 1) := by
          gcongr
          exact (norm_rotate_le _ _).trans (by gcongr; exact norm_wiggle_le _)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hN0]
          linarith
  have hm (t a : ℝ) (ha : 0 ≤ a) :
      (a, 0) + rotate (-(2 * π * m * t)) (deriv (fun t => γ t + w t) t) ≠ 0 := by
    intro e
    set z : ℝ × ℝ := (-(wiggle (N * t)).2, (wiggle (N * t)).1) with hz
    have h1 : ((a, 0) : ℝ × ℝ) + R • wiggleVelocity (N * t) =
        -(rotate (-(2 * π * m * t)) (deriv γ t) + (R / N * (2 * π * m)) • z) := by
      simp only [deriv_fun_add (hs.differentiable (by simp) t) (hw t).differentiableAt,
        (hw t).deriv, rotate_add, rotate_smul, rotate_neg_rotate, smul_add, smul_smul,
        div_mul_cancel₀ _ hN0.ne', ← hz] at e
      rw [← add_eq_zero_iff_eq_neg, ← e]
      abel
    have h2 := le_norm_add_smul_wiggleVelocity ha hR.le (N * t)
    have h3 : ‖z‖ ≤ 1 := by
      refine le_trans (le_of_eq ?_) (norm_wiggle_le (N * t))
      simp only [z, Prod.norm_def, norm_neg, max_comm]
    have h4 : R * (2 * π * |(m : ℝ)|) < N := (le_max_left _ _).trans_lt hN
    have h5 : ‖(R / N * (2 * π * m)) • z‖ ≤ 1 := by
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity), norm_mul,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, div_mul_eq_mul_div]
      exact mul_le_one₀ ((div_le_one hN0).2 h4.le) (norm_nonneg _) h3
    have h6 := (norm_rotate_le (-(2 * π * m * t)) (deriv γ t)).trans
      (mul_le_mul_of_nonneg_left (hM' t) zero_le_two)
    rw [h1, norm_neg] at h2
    have h7 := h2.trans (norm_add_le _ _)
    simp only [R] at h7
    linarith
  have hδ : ContDiff ℝ ∞ fun t => γ t + w t := hs.add hws
  have hδ1 (t : ℝ) : γ (t + 1) + w (t + 1) = γ t + w t + latticePoint p := by
    rw [hp, hw1]; abel
  have hne (t u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (q : ℤ × ℤ) : γ t + u • w t ≠ latticePoint q := by
    intro e
    have h1 := hε' 0 (by simp) t q
    rw [← e, dist_self_add_right, norm_smul, Real.norm_of_nonneg hu.1] at h1
    exact ((mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt (hwε t)).not_ge h1
  refine ⟨fun t => γ t + w t, ⟨⟨hδ.continuous, ⟨p, hδ1⟩, fun t q e => ?_⟩, hδ, fun t e => ?_⟩, ?_,
    hasTurning_of_forall_ne hδ (deriv_add_one hδ1) hm⟩
  · exact hne t 1 (by simp) q (by simpa using e)
  · exact hm t 0 le_rfl (by rw [e]; simp [rotate])
  · refine PuncturedTorus.isFreelyHomotopic_of_segment hc hδ.continuous hp hδ1 fun t u hu q e => ?_
    exact hne t u hu q (by rw [← e]; module)

end BorderedFloer.RegularHomotopy
