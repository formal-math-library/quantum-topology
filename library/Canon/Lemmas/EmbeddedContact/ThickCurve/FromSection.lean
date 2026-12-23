/-
The zeros of a section that is nearly holomorphic are a thick curve.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Winding
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Thick curves from sections

The first part of a solution of the Seiberg-Witten equations with a large perturbation `r` is a
nearly holomorphic section of a line bundle. The closed two-form of its zeros is a thick curve of
width `1 / √r`.

## Main results

* `EmbeddedContact.exists_isThickCurve_of_isVortexSection`.
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K r : ℝ} {U : Set (ℂ × ℂ)} {w : ℂ × ℂ → ℂ}
  {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

/-- The area of the image of a complex line under a nearly complex linear map. -/
private theorem neg_le_im (a b : ℂ) : -(‖a‖ * ‖b - I * a‖) ≤ (conj a * b).im := by
  have h1 : (conj a * b).im = ‖a‖ ^ 2 + (conj a * (b - I * a)).im := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  have h2 := neg_le_of_abs_le (abs_im_le_norm (conj a * (b - I * a)))
  rw [norm_mul, norm_conj] at h2
  rw [h1]
  linarith [sq_nonneg ‖a‖]

/-- The area of the image of a plane under a nearly complex linear map. -/
private theorem abs_im_sub_le (a b a' b' : ℂ) : |(conj a' * b').im - (conj a * b).im| ≤
    ‖a‖ * ‖b' - I * b‖ + ‖a' - I * a‖ * ‖b‖ + ‖a' - I * a‖ * ‖b' - I * b‖ := by
  have h1 : conj a' * b' - conj a * b = conj (I * a) * (b' - I * b) + conj (a' - I * a) * (I * b) +
      conj (a' - I * a) * (b' - I * b) := by
    simp only [map_sub, map_mul, conj_I]
    linear_combination (-conj a * b) * I_sq
  rw [← sub_im, h1]
  refine (abs_im_le_norm _).trans ((norm_add₃_le).trans_eq ?_)
  simp only [norm_mul, norm_conj, norm_I, one_mul]

/-- Bounds for the two-form in terms of the Jacobian and the curvature. -/
private theorem neg_le_of_eq {T F t u a b : ℝ}
    (h : 2 * Real.pi * T = 16 * deriv Real.smoothTransition t * F -
      (1 - Real.smoothTransition t) * u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : -a ≤ F) (hu : u ≤ b) :
    -(32 * a + b) ≤ T := by
  have h1 := Real.deriv_smoothTransition_nonneg t
  have h2 := Real.deriv_smoothTransition_le_two t
  have h3 := Real.smoothTransition.nonneg t
  have h4 := Real.smoothTransition.le_one t
  have h5 : -(32 * a) ≤ 16 * deriv Real.smoothTransition t * F := by nlinarith
  have h6 : (1 - Real.smoothTransition t) * u ≤ b := by nlinarith
  nlinarith [Real.pi_gt_three]

private theorem abs_le_of_eq {T F t u a b : ℝ}
    (h : 2 * Real.pi * T = 16 * deriv Real.smoothTransition t * F -
      (1 - Real.smoothTransition t) * u) (hF : |F| ≤ a) (hu : |u| ≤ b) : |T| ≤ 32 * a + b := by
  have ha := (abs_nonneg _).trans hF
  have hb := (abs_nonneg _).trans hu
  rw [abs_le] at hF hu ⊢
  refine ⟨neg_le_of_eq h ha hb hF.1 hu.2, ?_⟩
  have h1 : 2 * Real.pi * (-T) = 16 * deriv Real.smoothTransition t * (-F) -
      (1 - Real.smoothTransition t) * (-u) := by linear_combination -h
  linarith [neg_le_of_eq h1 ha hb (neg_le_neg hF.2) (by linarith)]

namespace IsVortexSection

theorem nonneg (h : IsVortexSection J K r U w A) (hr : 0 < r) (hp : p ∈ U) : 0 ≤ K := by
  have h1 := (norm_nonneg _).trans (h.norm_covariantDeriv_le p hp (1, 0))
  have h2 : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  rw [h2, mul_one] at h1
  exact nonneg_of_mul_nonneg_left h1 (by positivity)

/-- The two-form of the zeros is bounded by `r`. -/
theorem norm_windingForm_le (h : IsVortexSection J K r U w A) (hU : IsOpen U) (hr : 0 < r)
    (hp : p ∈ U) : ‖windingForm w A p‖ ≤ (32 * K ^ 2 + K) * r := by
  have hK := h.nonneg hr hp
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun m => ?_
  have e : m = ![m 0, m 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h1 := two_pi_mul_windingForm hU h.contDiffOn h.contDiffOn_form hp (m 0) (m 1)
  rw [← e] at h1
  have h2 := (abs_im_le_norm _).trans_eq (norm_mul (conj (covariantDeriv A w p (m 0)))
    (covariantDeriv A w p (m 1)))
  have h3 := mul_le_mul (h.norm_covariantDeriv_le p hp (m 0)) (h.norm_covariantDeriv_le p hp (m 1))
    (norm_nonneg _) (by positivity)
  rw [norm_conj] at h2
  rw [Fin.prod_univ_two]
  refine (abs_le_of_eq h1 (h2.trans h3) (h.abs_curvature_le p hp (m 0) (m 1))).trans_eq ?_
  linear_combination (32 * K ^ 2 * ‖m 0‖ * ‖m 1‖) * Real.sq_sqrt hr.le

/-- The two-form of the zeros is nearly positive on complex lines. -/
theorem neg_le_windingForm (h : IsVortexSection J K r U w A) (hU : IsOpen U) (hr : 0 < r)
    (hp : p ∈ U) (x : ℂ × ℂ) :
    -((32 * K ^ 2 + K) * √r * ‖x‖ ^ 2) ≤ windingForm w A p ![x, J p x] := by
  have hK := h.nonneg hr hp
  have h1 := two_pi_mul_windingForm hU h.contDiffOn h.contDiffOn_form hp x (J p x)
  have h2 := neg_le_im (covariantDeriv A w p x) (covariantDeriv A w p (J p x))
  have h3 := mul_le_mul (h.norm_covariantDeriv_le p hp x) (h.norm_sub_le p hp x) (norm_nonneg _)
    (by positivity)
  refine (neg_le_neg ?_).trans (neg_le_of_eq h1 (by positivity) (by positivity)
    ((neg_le_neg h3).trans h2) (h.curvature_le p hp x))
  exact le_of_eq (by ring)

/-- The two-form of the zeros is nearly of type `(1, 1)`. -/
theorem abs_windingForm_sub_le (h : IsVortexSection J K r U w A) (hU : IsOpen U) (hr : 1 ≤ r)
    (hp : p ∈ U) (x y : ℂ × ℂ) :
    |windingForm w A p ![J p x, J p y] - windingForm w A p ![x, y]| ≤
      (96 * K ^ 2 + K) * √r * (‖x‖ * ‖y‖) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hK := h.nonneg hr0 hp
  have h1 := two_pi_mul_windingForm hU h.contDiffOn h.contDiffOn_form hp x y
  have h2 := two_pi_mul_windingForm hU h.contDiffOn h.contDiffOn_form hp (J p x) (J p y)
  have h3 := abs_im_sub_le (covariantDeriv A w p x) (covariantDeriv A w p y)
    (covariantDeriv A w p (J p x)) (covariantDeriv A w p (J p y))
  have h4 : ‖covariantDeriv A w p x‖ * ‖covariantDeriv A w p (J p y) - I * covariantDeriv A w p y‖ +
      ‖covariantDeriv A w p (J p x) - I * covariantDeriv A w p x‖ * ‖covariantDeriv A w p y‖ +
      ‖covariantDeriv A w p (J p x) - I * covariantDeriv A w p x‖ *
        ‖covariantDeriv A w p (J p y) - I * covariantDeriv A w p y‖ ≤
      K * √r * ‖x‖ * (K * ‖y‖) + K * ‖x‖ * (K * √r * ‖y‖) + K * √r * ‖x‖ * (K * ‖y‖) := by
    have hx := h.norm_covariantDeriv_le p hp x
    have hy := h.norm_covariantDeriv_le p hp y
    have hJx := h.norm_sub_le p hp x
    have hJy := h.norm_sub_le p hp y
    have hJx' : K * ‖x‖ ≤ K * √r * ‖x‖ := by
      gcongr
      exact le_mul_of_one_le_right hK (Real.one_le_sqrt.2 hr)
    have hJx'' := hJx.trans hJx'
    gcongr
  have h5 : 2 * Real.pi * (windingForm w A p ![J p x, J p y] - windingForm w A p ![x, y]) =
      16 * deriv Real.smoothTransition (8 * ‖w p‖ ^ 2 - 5) *
        ((conj (covariantDeriv A w p (J p x)) * covariantDeriv A w p (J p y)).im -
          (conj (covariantDeriv A w p x) * covariantDeriv A w p y).im) -
      (1 - Real.smoothTransition (8 * ‖w p‖ ^ 2 - 5)) *
        (connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y) := by
    linear_combination h2 - h1
  refine (abs_le_of_eq h5 (h3.trans h4) (h.abs_curvature_sub_le p hp x y)).trans_eq (by ring)

/-- The length of the section changes slowly in terms of `√r`. -/
theorem abs_norm_sq_sub_le (h : IsVortexSection J K r U w A) (hU : IsOpen U) (hr : 0 < r) {s : ℝ}
    (hs : ball p s ⊆ U) {q : ℂ × ℂ} (hq : q ∈ ball p s) :
    |‖w q‖ ^ 2 - ‖w p‖ ^ 2| ≤ 4 * K * √r * ‖q - p‖ := by
  have hp : p ∈ ball p s := mem_ball_self (pos_of_mem_ball hq)
  have hK := h.nonneg hr (hs hp)
  have hd (x) (hx : x ∈ ball p s) : HasFDerivAt (fun x => ‖w x‖ ^ 2) _ x := HasFDerivAt.norm_sq
    ((h.contDiffOn.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt (by simp)).hasFDerivAt
  refine (convex_ball p s).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hd x hx).differentiableAt) (fun x hx => ?_) hp hq
  rw [(hd x hx).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : ⟪w x, fderiv ℝ w x v⟫_ℝ = ⟪w x, covariantDeriv A w x v⟫_ℝ := by
    simp [covariantDeriv, Complex.inner]
    ring
  change ‖2 • ⟪w x, fderiv ℝ w x v⟫_ℝ‖ ≤ _
  rw [e, nsmul_eq_mul, norm_mul, Nat.cast_ofNat, Real.norm_ofNat]
  have h1 := mul_le_mul (h.norm_le x (hs hx)) (h.norm_covariantDeriv_le x (hs hx) v)
    (norm_nonneg _) zero_le_two
  have h2 := (norm_inner_le_norm (𝕜 := ℝ) (w x) (covariantDeriv A w x v)).trans h1
  linarith

/-- Where the section is short the two-form is large. -/
theorem le_norm_windingForm (h : IsVortexSection J K r U w A) (hJ : IsNearlyStandard J K U)
    (hU : IsOpen U) (hr : 0 < r) (hp : p ∈ U) (hw : ‖w p‖ ^ 2 ≤ 5 / 8) :
    r * (3 / 8) ≤ K * (K * √r + 15 * ‖windingForm w A p‖) := by
  have hK := h.nonneg hr hp
  refine (mul_le_mul_of_nonneg_left (by linarith) hr.le).trans ((h.le_neg_curvature p hp).trans
    (mul_le_mul_of_nonneg_left ?_ hK))
  have h1 (x y : ℂ × ℂ) :
      2 * Real.pi * windingForm w A p ![x, y] = -connectionCurvature A p x y := by
    rw [two_pi_mul_windingForm hU h.contDiffOn h.contDiffOn_form hp,
      Real.deriv_smoothTransition_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  have h2 (x : ℂ × ℂ) (hx : ‖x‖ = 1) :
      -connectionCurvature A p x (J p x) ≤ 2 * Real.pi * (‖windingForm w A p‖ * (9 / 8)) := by
    rw [← h1]
    gcongr
    have h3 := (le_abs_self _).trans ((windingForm w A p).le_opNorm ![x, J p x])
    have h4 := norm_le_norm_sub_add (J p x) (I • x)
    rw [norm_smul, norm_I, hx] at h4
    have h5 := hJ.norm_sub_smul_le p hp x
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hx, one_mul] at h3 h5
    exact h3.trans (by gcongr; linarith)
  have h3 := h2 (1, 0) (by simp [Prod.norm_def])
  have h4 := h2 (0, 1) (by simp [Prod.norm_def])
  nlinarith [Real.pi_lt_d2, norm_nonneg (windingForm w A p)]

end IsVortexSection

/-- **The zeros of a vortex section** are a thick curve. -/
theorem exists_isThickCurve_of_isVortexSection (K : ℝ) : ∃ K', ∀ J r U w A, K' ≤ r → IsOpen U →
    IsNearlyStandard J K U → IsVortexSection J K r U w A →
      IsThickCurve J K' (1 / √r) U {p | ‖w p‖ ^ 2 < 3 / 4} (windingForm w A) := by
  set V := volume.real (ball (0 : ℂ × ℂ) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set δ : ℝ := 1 / (32 * |K| + 1)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ * (32 * |K| + 1) = 1 := one_div_mul_cancel (by positivity)
  have hδK : 0 ≤ δ * |K| := by positivity
  set K' := 160 * K ^ 2 + |K| + 64 * K ^ 4 + 2 + 60 * |K| / (δ ^ 4 * V)
  refine ⟨K', fun J r U w A hr hU hJ h => ?_⟩
  have hK0 : 0 ≤ 60 * |K| / (δ ^ 4 * V) := by positivity
  have hK1 : 160 * K ^ 2 + |K| + 64 * K ^ 4 + 2 ≤ K' := le_add_of_nonneg_right hK0
  have hKs := sq_nonneg K
  have hK4 : 0 ≤ K ^ 4 := by positivity
  have hKa := le_abs_self K
  have hr1 : 1 ≤ r := by linarith [abs_nonneg K]
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hK' : 96 * K ^ 2 + K ≤ K' := by linarith
  have hK'' : 32 * K ^ 2 + K ≤ K' := by linarith
  have hr' : (1 / √r) ^ 2 = 1 / r := by rw [div_pow, one_pow, Real.sq_sqrt hr0.le]
  refine ⟨?_, fun p hp => ?_, fun p hp hpZ => ?_, fun p hp => ?_, fun p hp x => ?_,
    fun p hp x y => ?_, fun p hp hpU => ?_, fun p L hL hLZ => ?_⟩
  · exact contDiffOn_windingForm hU h.contDiffOn h.contDiffOn_form
  · exact extDeriv_windingForm hU h.contDiffOn h.contDiffOn_form hp
  · exact windingForm_eq_zero hU h.contDiffOn h.contDiffOn_form hp (not_lt.1 hpZ)
  · refine (h.norm_windingForm_le hU hr0 hp).trans ?_
    rw [hr', div_div_eq_mul_div, div_one]
    gcongr
  · refine (neg_le_neg ?_).trans (h.neg_le_windingForm hU hr0 hp x)
    rw [div_div_eq_mul_div, div_one]
    gcongr
  · refine (h.abs_windingForm_sub_le hU hr1 hp x y).trans ?_
    rw [div_div_eq_mul_div, div_one, mul_assoc _ ‖x‖]
    gcongr
  · have hpU' : p ∈ U := hpU (mem_closedBall_self (by positivity))
    have hK := h.nonneg hr0 hpU'
    have hs : 0 < √r := Real.sqrt_pos.2 hr0
    obtain ⟨q, hq, hqw⟩ := h.exists_norm_sq_lt p ((closedBall_subset_closedBall (by
      rw [div_eq_mul_one_div]
      gcongr
      linarith)).trans hpU) hp
    have hB : ball q (δ / √r) ⊆ ball p (K' * (1 / √r)) := by
      refine ball_subset_ball' ((add_le_add_right (mem_closedBall.1 hq) _).trans ?_)
      rw [← add_div, div_eq_mul_one_div]
      gcongr
      linarith
    have hBU := hB.trans (ball_subset_closedBall.trans hpU)
    have h1 (x) (hx : x ∈ ball q (δ / √r)) : r / 4 ≤ 15 * K * ‖windingForm w A x‖ := by
      have h2 := h.abs_norm_sq_sub_le hU hr0 hBU hx
      have h3 : 4 * K * √r * ‖x - q‖ ≤ 1 / 8 :=
        calc _ ≤ 4 * K * √r * (δ / √r) := by gcongr; exact (mem_ball_iff_norm.1 hx).le
          _ = 4 * (δ * K) := by field_simp
          _ ≤ 1 / 8 := by
            rw [abs_of_nonneg hK] at hδ1
            linarith
      have h4 := h.le_norm_windingForm hJ hU hr0 (hBU hx) (by
        linarith [le_of_abs_le (h2.trans h3)])
      have h5 : 8 * K ^ 2 ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
      have h6 := mul_le_mul_of_nonneg_right h5 hs.le
      rw [Real.mul_self_sqrt hr0.le] at h6
      linarith
    have hi : IntegrableOn (fun x => ‖windingForm w A x‖) (ball p (K' * (1 / √r))) :=
      ((((contDiffOn_windingForm hU h.contDiffOn h.contDiffOn_form).continuousOn.mono
        hpU).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall).norm
    have h2 := setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne h1
      ((hi.mono_set hB).const_mul (15 * K))
    rw [integral_const_mul] at h2
    have h3 := setIntegral_mono_set hi (ae_of_all _ fun _ => norm_nonneg _) hB.eventuallyLE
    have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have h4 : volume.real (ball q (δ / √r)) = δ ^ 4 * V * (1 / r * (1 / r)) := by
      rw [Measure.real, Measure.addHaar_ball _ _ (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), Module.finrank_prod, finrank_real_complex, ← hr']
      change _ * V = _
      ring
    rw [h4] at h2
    rw [hr']
    have h5 : 60 * K / (δ ^ 4 * V) ≤ K' := by
      rw [← abs_of_nonneg hK]
      linarith [abs_nonneg K]
    refine le_trans ?_ (mul_le_mul h5 h3 (integral_nonneg fun _ => norm_nonneg _)
      (by linarith [abs_nonneg K]))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = 4 * (r / 4 * (δ ^ 4 * V * (1 / r * (1 / r)))) := by field_simp
      _ ≤ 4 * _ := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  · obtain ⟨m, hm⟩ := exists_int_eq_integral_windingForm hU h.contDiffOn h.contDiffOn_form
      (D := fun z => p + L z) (contDiff_const.add L.contDiff)
      (fun z hz => hL z (mem_closedBall_zero_iff.1 hz)) fun z hz => not_lt.1 (hLZ z hz)
    refine ⟨m, hm ▸ integral_congr_ae (ae_of_all _ fun z => ?_)⟩
    have h1 : fderiv ℝ (fun z => p + L z) z = L := (L.hasFDerivAt.const_add p).fderiv
    simp only [h1]

end EmbeddedContact
