/-
Round balls and shells of round spheres as windows of space.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Conical

/-!
# Balls and shells of spheres

The round spheres about the origin, each without the point in a given horizontal direction, are the
slices of a window of space, by stereographic projection.  The ball in a sphere is a window too.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.shell w R`: the window with the slices `s`, the spheres of radius
  `R exp(-s)`, without the points in the direction `w`.
* `ComparisonTheorems.WehrliEmbedded.ballMap R`: the window onto the ball of radius `R`.

## Main results

* `ComparisonTheorems.WehrliEmbedded.isWindow_shell`, `isWindow_ballMap`: they are windows.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open FurtherNotions.AnnularCobordism

/-- The window whose slices are round spheres without the points in the direction `w`. -/
def shell (w : ℂ) (R : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (R * Real.exp (-q.2) / (1 + ‖q.1‖ ^ 2)) • (⟨‖q.1‖ ^ 2 - 1, 2 * q.1.re⟩ * w, 2 * q.1.im)

/-- The inverse of the window of spheres. -/
def shellInv (w : ℂ) (R : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  ((√(normSq q) - (q.1 * starRingEnd ℂ w).re)⁻¹ • ⟨(q.1 * starRingEnd ℂ w).im, q.2⟩,
    -Real.log (√(normSq q) / R))

variable {w : ℂ} {R : ℝ}

/-- The window of spheres is smooth. -/
theorem contDiff_shell : ContDiff ℝ ∞ (shell w R) := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => ‖q.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ => (⟨‖q.1‖ ^ 2 - 1, 2 * q.1.re⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp ((h1.sub contDiff_const).prodMk
      (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst)))
  exact (((contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)).div
    (contDiff_const.add h1) fun q => by positivity).smul ((h2.mul contDiff_const).prodMk
      (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst))))

/-- The point of the slice `s` has the distance `R exp(-s)` from the origin. -/
theorem normSq_shell (hw : ‖w‖ = 1) (q : ℂ × ℝ) :
    normSq (shell w R q) = (R * Real.exp (-q.2)) ^ 2 := by
  have h1 : normSq (⟨‖q.1‖ ^ 2 - 1, 2 * q.1.re⟩ * w, 2 * q.1.im) = (1 + ‖q.1‖ ^ 2) ^ 2 := by
    rw [normSq, norm_mul, hw, mul_one, Complex.sq_norm, Complex.normSq_mk]
    have h2 : ‖q.1‖ ^ 2 = q.1.re * q.1.re + q.1.im * q.1.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    linear_combination (-4) * h2
  rw [shell, normSq_smul, h1, ← mul_pow, div_mul_cancel₀ _ (by positivity)]

/-- The slices above the slice `s` lie inside its sphere. -/
theorem normSq_shell_lt_iff (hw : ‖w‖ = 1) (hR : 0 < R) {q : ℂ × ℝ} {s : ℝ} :
    normSq (shell w R q) < (R * Real.exp (-s)) ^ 2 ↔ s < q.2 := by
  rw [normSq_shell hw, sq_lt_sq₀ (by positivity) (by positivity), mul_lt_mul_iff_right₀ hR,
    Real.exp_lt_exp, neg_lt_neg_iff]

/-- The slices from the slice `s` on lie in its ball. -/
theorem normSq_shell_le_iff (hw : ‖w‖ = 1) (hR : 0 < R) {q : ℂ × ℝ} {s : ℝ} :
    normSq (shell w R q) ≤ (R * Real.exp (-s)) ^ 2 ↔ s ≤ q.2 := by
  rw [normSq_shell hw, sq_le_sq₀ (by positivity) (by positivity), mul_le_mul_iff_right₀ hR,
    Real.exp_le_exp, neg_le_neg_iff]

/-- The spheres do not contain the points in the direction `w`. -/
theorem re_lt_sqrt_normSq_shell (hw : ‖w‖ = 1) (hR : 0 < R) (q : ℂ × ℝ) :
    ((shell w R q).1 * starRingEnd ℂ w).re < √(normSq (shell w R q)) := by
  have h1 : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  have h2 : (shell w R q).1 * starRingEnd ℂ w =
      (R * Real.exp (-q.2) / (1 + ‖q.1‖ ^ 2)) • (⟨‖q.1‖ ^ 2 - 1, 2 * q.1.re⟩ : ℂ) := by
    show _ • (_ * w) * _ = _
    rw [smul_mul_assoc, mul_assoc, h1, mul_one]
  rw [normSq_shell hw, Real.sqrt_sq (by positivity), h2, Complex.smul_re, smul_eq_mul,
    div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  have : 0 < R * Real.exp (-q.2) := by positivity
  nlinarith

/-- The window of spheres has an inverse. -/
theorem shellInv_shell (hw : ‖w‖ = 1) (hR : 0 < R) (q : ℂ × ℝ) :
    shellInv w R (shell w R q) = q := by
  have h0 : 0 < R * Real.exp (-q.2) := by positivity
  have h1 : √(normSq (shell w R q)) = R * Real.exp (-q.2) := by
    rw [normSq_shell hw, Real.sqrt_sq h0.le]
  have h2 : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  set c := R * Real.exp (-q.2) / (1 + ‖q.1‖ ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have h3 : (shell w R q).1 * starRingEnd ℂ w = c • ⟨‖q.1‖ ^ 2 - 1, 2 * q.1.re⟩ := by
    show c • (_ * w) * _ = _
    rw [smul_mul_assoc, mul_assoc, h2, mul_one]
  have h4 : R * Real.exp (-q.2) - (c • (⟨‖q.1‖ ^ 2 - 1, 2 * q.1.re⟩ : ℂ)).re = 2 * c := by
    have h5 : R * Real.exp (-q.2) = c * (1 + ‖q.1‖ ^ 2) := by
      rw [hc, div_mul_cancel₀ _ (by positivity)]
    rw [h5, Complex.smul_re, smul_eq_mul]
    ring
  refine Prod.ext ?_ ?_
  · simp only [shellInv]
    rw [h1, h3, h4, inv_smul_eq_iff₀ (by positivity)]
    refine Complex.ext ?_ ?_
    · simp only [Complex.smul_im, Complex.smul_re, smul_eq_mul]
      ring
    · show c * (2 * q.1.im) = _
      simp only [Complex.smul_im, smul_eq_mul]
      ring
  · simp only [shellInv]
    rw [h1, mul_div_cancel_left₀ _ hR.ne', Real.log_exp, neg_neg]

/-- The inverse of the window of spheres, at points that are not in the direction `w`. -/
theorem shell_shellInv (hw : ‖w‖ = 1) (hR : 0 < R) {q : ℂ × ℝ}
    (hq : (q.1 * starRingEnd ℂ w).re < √(normSq q)) : shell w R (shellInv w R q) = q := by
  have h2 : starRingEnd ℂ w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  set N := √(normSq q)
  set v := q.1 * starRingEnd ℂ w with hv
  have hN : N ^ 2 = v.re ^ 2 + v.im ^ 2 + q.2 ^ 2 := by
    rw [Real.sq_sqrt (normSq_nonneg q), normSq]
    have h3 : ‖q.1‖ ^ 2 = ‖v‖ ^ 2 := by rw [hv, norm_mul, RCLike.norm_conj, hw, mul_one]
    rw [h3, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hd : 0 < N - v.re := sub_pos.2 hq
  have hN0 : 0 < N := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => ?_
    rw [← h] at hN hq
    nlinarith [sq_nonneg v.re, sq_nonneg v.im, sq_nonneg q.2]
  have h3 : ‖(shellInv w R q).1‖ ^ 2 = (N + v.re) / (N - v.re) := by
    show ‖(N - v.re)⁻¹ • (⟨v.im, q.2⟩ : ℂ)‖ ^ 2 = _
    rw [norm_smul, mul_pow, Complex.sq_norm, Complex.normSq_mk, norm_inv, inv_pow,
      Real.norm_eq_abs, sq_abs, inv_mul_eq_div, div_eq_div_iff (by positivity) hd.ne']
    linear_combination -(N - v.re) * hN
  have h4 : R * Real.exp (-(shellInv w R q).2) / (1 + ‖(shellInv w R q).1‖ ^ 2) =
      (N - v.re) / 2 := by
    have h5 : R * Real.exp (-(shellInv w R q).2) = N := by
      show R * Real.exp (- -Real.log (N / R)) = N
      rw [neg_neg, Real.exp_log (by positivity), mul_div_cancel₀ _ hR.ne']
    have h6 : 1 + (N + v.re) / (N - v.re) = N * 2 / (N - v.re) := by
      rw [one_add_div hd.ne']
      ring
    rw [h5, h3, h6, div_div_eq_mul_div, mul_div_mul_left _ _ hN0.ne']
  have h5 : (N - v.re) / 2 * (‖(shellInv w R q).1‖ ^ 2 - 1) = v.re := by
    rw [h3, div_sub_one hd.ne']
    field_simp
    ring
  have h6 : (shellInv w R q).1 = (N - v.re)⁻¹ • (⟨v.im, q.2⟩ : ℂ) := rfl
  have h7 : ∀ a : ℝ, (N - v.re) / 2 * (2 * ((N - v.re)⁻¹ * a)) = a := fun a => by field_simp
  rw [shell, h4]
  refine Prod.ext ?_ ?_
  · show ((N - v.re) / 2) • (_ * w) = q.1
    have h8 : ((N - v.re) / 2) • (⟨‖(shellInv w R q).1‖ ^ 2 - 1, 2 * (shellInv w R q).1.re⟩ : ℂ) =
        v := by
      refine Complex.ext ?_ ?_
      · rw [Complex.smul_re, smul_eq_mul, h5]
      · rw [Complex.smul_im, smul_eq_mul, h6, Complex.smul_re]
        exact h7 _
    rw [← smul_mul_assoc, h8, hv, mul_assoc, h2, mul_one]
  · show (N - v.re) / 2 * (2 * (shellInv w R q).1.im) = q.2
    rw [h6, Complex.smul_im]
    exact h7 _

/-- The window of spheres is a window. -/
theorem isWindow_shell (hw : ‖w‖ = 1) (hR : 0 < R) : IsWindow univ (shell w R) := by
  refine isWindow_of_leftInverse contDiff_shell (fun q => ?_) (shellInv_shell hw hR) fun q =>
    mem_univ _
  have h0 : 0 < normSq (shell w R q) := by
    rw [normSq_shell hw]
    positivity
  have h1 := Real.sqrt_pos.2 h0
  have h2 : ContDiffAt ℝ ∞ (fun q => √(normSq q)) (shell w R q) :=
    contDiff_normSq.contDiffAt.sqrt h0.ne'
  have h3 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1 * starRingEnd ℂ w := contDiff_fst.mul contDiff_const
  exact (((h2.sub (Complex.reCLM.contDiff.comp h3).contDiffAt).inv
    (sub_pos.2 (re_lt_sqrt_normSq_shell hw hR q)).ne').smul
      (Complex.equivRealProdCLM.symm.contDiff.comp ((Complex.imCLM.contDiff.comp h3).prodMk
        contDiff_snd)).contDiffAt).prodMk (((h2.div_const R).log (by positivity)).neg)

/-- The window onto the ball of radius `R`. -/
def ballMap (R : ℝ) (q : ℂ × ℝ) : ℂ × ℝ := (R / √(1 + normSq q)) • q

/-- The window onto a ball is a window. -/
theorem isWindow_ballMap (hR : 0 < R) : IsWindow univ (ballMap R) := by
  have h1 : ∀ q, 0 < 1 + normSq q := fun q => by linarith [normSq_nonneg q]
  have h2 : ∀ q, R ^ 2 - normSq (ballMap R q) = R ^ 2 / (1 + normSq q) := fun q => by
    rw [ballMap, normSq_smul, div_pow, Real.sq_sqrt (h1 q).le]
    have := (h1 q).ne'
    field_simp
    ring
  refine isWindow_of_leftInverse (g := fun q => (√(R ^ 2 - normSq q))⁻¹ • q)
    ((contDiff_const.div ((contDiff_const.add contDiff_normSq).sqrt fun q => (h1 q).ne') fun q =>
      (Real.sqrt_pos.2 (h1 q)).ne').smul contDiff_id) (fun q => ?_) (fun q => ?_)
      fun q => mem_univ _
  · have h3 : 0 < R ^ 2 - normSq (ballMap R q) := by
      rw [h2]
      exact div_pos (by positivity) (h1 q)
    exact (((contDiffAt_const.sub contDiff_normSq.contDiffAt).sqrt h3.ne').inv
      (Real.sqrt_pos.2 h3).ne').smul contDiffAt_id
  · have h3 : R / √(1 + normSq q) ≠ 0 := (div_pos hR (Real.sqrt_pos.2 (h1 q))).ne'
    show (√(R ^ 2 - normSq (ballMap R q)))⁻¹ • ballMap R q = q
    rw [h2, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR.le]
    exact inv_smul_smul₀ h3 q

/-- The window onto a ball maps onto the ball. -/
theorem range_ballMap (hR : 0 < R) : range (ballMap R) = {q | normSq q < R ^ 2} := by
  ext q
  constructor
  · rintro ⟨q, rfl⟩
    have h1 : 0 < 1 + normSq q := by linarith [normSq_nonneg q]
    rw [mem_ofPred_eq, ballMap, normSq_smul, div_pow, Real.sq_sqrt h1.le, div_mul_eq_mul_div,
      div_lt_iff₀ h1]
    nlinarith [pow_pos hR 2]
  · intro hq
    have h1 : 0 < R ^ 2 - normSq q := sub_pos.2 hq
    have h2 : 1 + normSq ((√(R ^ 2 - normSq q))⁻¹ • q) = R ^ 2 / (R ^ 2 - normSq q) := by
      rw [normSq_smul, inv_pow, Real.sq_sqrt h1.le]
      field_simp
      ring
    refine ⟨(√(R ^ 2 - normSq q))⁻¹ • q, ?_⟩
    rw [ballMap, h2, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR.le, div_div_cancel₀ hR.ne',
      smul_inv_smul₀ (Real.sqrt_pos.2 h1).ne']

end ComparisonTheorems.WehrliEmbedded
