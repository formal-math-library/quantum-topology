/-
The supremum of a smooth function on the cylinder from square means over circles.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Slices
import Canon.Lemmas.FloerApplications.Taubes.PlaneRegularity

/-!
# The supremum from square means over circles

A smooth function on the cylinder is a path of loops.  In Cauchy's formula the kernel has a square
mean over the circles that is integrable in the height, so the value at a point is bounded by the
square means of the function and of its Cauchy-Riemann derivative over the circles near it.

## Main definition

* `FarFloer.Taubes.IsPeriodicField.loop`: the loops of a smooth function on the cylinder.

## Main result

* `FarFloer.Taubes.exists_norm_le_of_loop`: the bound.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory EmbeddedContact.Ends

noncomputable section

namespace FarFloer.Taubes

/-- The square mean of the kernel on a circle. -/
theorem integral_sq_norm_cauchyKernel_le {x : ℝ} (hx : x ≠ 0) :
    ∫ t in (0 : ℝ)..1, ‖cauchyKernel x t‖ ^ 2 ≤
      2 * (Real.exp (2 * Real.pi) * Real.exp (-(2 * Real.pi * |x|))) ^ 2 / min |x| 1 := by
  set m := min |x| 1
  set K := Real.exp (2 * Real.pi) * Real.exp (-(2 * Real.pi * |x|))
  have hm : 0 < m := lt_min (abs_pos.2 hx) one_pos
  have h1 : ∫ t in (0 : ℝ)..1, ((m + t) ^ 2)⁻¹ ≤ 1 / m := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => -(m + t)⁻¹) ((m + t) ^ 2)⁻¹ t :=
      fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have h0 : m + t ≠ 0 := by linarith [ht.1]
      exact (((hasDerivAt_id t).const_add m).inv h0).neg.congr_deriv (by simp [neg_div])
    have hc : ContinuousOn (fun t => ((m + t) ^ 2)⁻¹) (uIcc (0 : ℝ) 1) :=
      ContinuousOn.inv₀ (by fun_prop) fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        have : 0 < m + t := by linarith [ht.1]
        positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, add_zero, one_div]
    have : 0 ≤ (m + 1)⁻¹ := by positivity
    linarith
  have i1 : IntervalIntegrable (fun t => ((m + t) ^ 2)⁻¹) volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have : 0 < m + t := by linarith [ht.1]
      positivity)
  have h2 : ∫ t in (0 : ℝ)..1, ((m + (1 - t)) ^ 2)⁻¹ = ∫ t in (0 : ℝ)..1, ((m + t) ^ 2)⁻¹ := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => ((m + t) ^ 2)⁻¹)]
    norm_num
  have i2 : IntervalIntegrable (fun t => ((m + (1 - t)) ^ 2)⁻¹) volume 0 1 := by
    simpa using (i1.comp_sub_left 1).symm
  have h3 := intervalIntegral.integral_mono_on zero_le_one
    (((continuous_cauchyKernel hx).norm.pow 2).intervalIntegrable 0 1)
    ((i1.add i2).const_mul (K ^ 2)) (μ := volume) fun t ht => ?_
  · refine h3.trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2, h2, mul_comm 2,
      mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
    rw [show (2 : ℝ) / m = 1 / m + 1 / m by ring]
    exact add_le_add h1 h1
  · have h4 := norm_cauchyKernel_le hx ht
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    rw [div_pow, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
    have e1 : 0 ≤ ((m + t) ^ 2)⁻¹ := by positivity
    have e2 : 0 ≤ ((m + (1 - t)) ^ 2)⁻¹ := by positivity
    rcases le_total t (1 - t) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right e2
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left e1

/-- The kernel paired with a function bounded in the square mean. -/
theorem integral_norm_mul_cauchyKernel_le {g : ℝ → ℂ} (hg : Continuous g) {x D : ℝ} (hx : x ≠ 0)
    (hD : 0 < D) (h : ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 ≤ D ^ 2) :
    ∫ t in (0 : ℝ)..1, ‖g t‖ * ‖cauchyKernel x t‖ ≤ D * (4 * Real.exp (2 * Real.pi) *
      Real.exp (-(2 * Real.pi * |x|)) / Real.sqrt (min |x| 1)) := by
  have hm : 0 < min |x| 1 := lt_min (abs_pos.2 hx) one_pos
  set r := Real.sqrt (min |x| 1)
  have hr : 0 < r := Real.sqrt_pos.2 hm
  have hr2 : r ^ 2 = min |x| 1 := Real.sq_sqrt hm.le
  set K := Real.exp (2 * Real.pi) * Real.exp (-(2 * Real.pi * |x|))
  have hK : 0 < K := by positivity
  have hk := continuous_cauchyKernel hx
  have h1 := integral_sq_norm_cauchyKernel_le hx
  have i1 : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume 0 1 :=
    (hg.norm.pow 2).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun t => ‖cauchyKernel x t‖ ^ 2) volume 0 1 :=
    (hk.norm.pow 2).intervalIntegrable 0 1
  have h2 := intervalIntegral.integral_mono_on zero_le_one (μ := volume)
    ((hg.norm.mul hk.norm).intervalIntegrable 0 1)
    ((i1.const_mul (K / r / D)).add (i2.const_mul (D * r / K))) fun t _ => ?_
  · refine h2.trans ?_
    rw [intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have e1 := mul_le_mul_of_nonneg_left h (show 0 ≤ K / r / D by positivity)
    have e2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D * r / K by positivity)
    refine (add_le_add e1 e2).trans ?_
    rw [← hr2, show D * (4 * Real.exp (2 * Real.pi) * Real.exp (-(2 * Real.pi * |x|)) / r) =
      4 * (D * K / r) by simp only [K]; ring]
    have e3 : K / r / D * D ^ 2 = D * K / r := by field_simp
    have e4 : D * r / K * (2 * K ^ 2 / r ^ 2) = 2 * (D * K / r) := by field_simp
    rw [e3, e4]
    have : 0 ≤ D * K / r := by positivity
    linarith
  · simp only [Pi.mul_apply]
    set a := ‖g t‖
    set b := ‖cauchyKernel x t‖
    have e1 : K / r / D * a ^ 2 + D * r / K * b ^ 2 - 2 * (a * b) =
        (K / (r * D)) * (a - D * r / K * b) ^ 2 := by
      field_simp
      ring
    have e2 : 0 ≤ (K / (r * D)) * (a - D * r / K * b) ^ 2 := by positivity
    have : 0 ≤ a * b := by positivity
    linarith

/-! ### Loops of fields -/

section Loops

variable {u : ℝ → ℝ → ℂ}

/-- The loop of a smooth function on the cylinder over the height `s`. -/
def IsPeriodicField.loop (hu : IsPeriodicField u) (s : ℝ) : loops :=
  ⟨u s, hu.smooth.comp (contDiff_prodMk_right s), hu.periodic s⟩

theorem IsPeriodicField.norm_loop_sq (hu : IsPeriodicField u) (s : ℝ) :
    ‖hu.loop s‖ ^ 2 = ∫ t in (0 : ℝ)..1, ‖u s t‖ ^ 2 := norm_sq_eq_integral _

/-- The Cauchy-Riemann derivative of a smooth function on the cylinder is one. -/
theorem IsPeriodicField.dbar (hu : IsPeriodicField u) : IsPeriodicField (dbarField u) :=
  ⟨hu.timeDerivative.smooth.add (contDiff_const.mul hu.circleDerivative.smooth), fun s t => by
    simp only [dbarField]
    rw [hu.timeDerivative.periodic s t, hu.circleDerivative.periodic s t]⟩

/-- A turned function. -/
theorem IsPeriodicField.turn (hu : IsPeriodicField u) (τ : ℝ) :
    IsPeriodicField fun s t => u s (t + τ) :=
  ⟨hu.smooth.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)), fun s t => by
    simp only [add_right_comm t 1 τ, hu.periodic s _]⟩

theorem IsPeriodicField.norm_loop_turn (hu : IsPeriodicField u) (τ s : ℝ) :
    ‖(hu.turn τ).loop s‖ = ‖hu.loop s‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hp : Function.Periodic (fun t => ‖u s t‖ ^ 2) 1 := fun t => by
    dsimp only
    rw [hu.periodic s t]
  have h := hp.intervalIntegral_add_eq τ 0
  rw [norm_loop_sq, norm_loop_sq, intervalIntegral.integral_comp_add_right fun t => ‖u s t‖ ^ 2,
    zero_add, add_comm (1 : ℝ), h, zero_add]

theorem dbarField_turn (τ s t : ℝ) :
    dbarField (fun s t => u s (t + τ)) s t = dbarField u s (t + τ) := by
  simp only [dbarField, timeDerivative, circleDerivative]
  rw [deriv_comp_add_const]

end Loops

/-- **The supremum from the square means** of a smooth function and its Cauchy-Riemann derivative
over nearby circles. -/
theorem exists_norm_le_of_loop : ∃ K : ℝ, 0 < K ∧ ∀ {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u)
    {σ M : ℝ}, (∀ s, |s - σ| ≤ 1 → ‖hu.loop s‖ ≤ M ∧ ‖hu.dbar.loop s‖ ≤ M) →
      ∀ t, ‖u σ t‖ ≤ K * M := by
  set β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hβ : ContDiff ℝ ∞ (β : ℝ → ℝ) := β.contDiff
  obtain ⟨L, hL⟩ : ∃ L, ∀ x, ‖deriv β x‖ ≤ L :=
    (β.hasCompactSupport.deriv).exists_bound_of_continuous (hβ.continuous_deriv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set E := Real.exp (2 * Real.pi)
  set K := 1 + 64 * E * (L + 1)
  have hK : 0 < K := by positivity
  -- the value at the angle zero, for positive bounds
  have key : ∀ {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) {σ M : ℝ}, 0 < M →
      (∀ s, |s - σ| ≤ 1 → ‖hu.loop s‖ ≤ M ∧ ‖hu.dbar.loop s‖ ≤ M) → ‖u σ 0‖ ≤ K * M := by
    intro u hu σ M hM hb
    set χ : ℝ → ℝ := fun s => β (s - σ)
    have hχ : ContDiff ℝ ∞ χ := hβ.comp (contDiff_id.sub contDiff_const)
    have hχσ : χ σ = 1 := by
      simp only [χ, sub_self]
      exact β.one_of_mem_closedBall (by simp [β])
    have hχ0 : ∀ s, 1 ≤ |s - σ| → χ s = 0 := fun s hs =>
      β.zero_of_le_dist (by simpa [β] using hs)
    have hχ1 : ∀ s, ‖χ s‖ ≤ 1 := fun s => by
      rw [Real.norm_of_nonneg β.nonneg]
      exact β.le_one
    have hχd : ∀ s, HasDerivAt χ (deriv β (s - σ)) s := fun s =>
      (hβ.differentiable (by simp) (s - σ)).hasDerivAt.comp_sub_const s σ
    set v : ℝ → ℝ → ℂ := fun s t => χ s • u s t
    have hv : IsPeriodicField v := ⟨(hχ.comp contDiff_fst).smul hu.smooth, fun s t => by
      simp only [v, hu.periodic s t]⟩
    have hd : ∀ s t, dbarField v s t = deriv β (s - σ) • u s t + χ s • dbarField u s t :=
      fun s t => by
      have h1 : timeDerivative v s t = _ :=
        ((hχd s).smul (hu.hasDerivAt_fst s t).differentiableAt.hasDerivAt).deriv
      have h2 : circleDerivative v s t = χ s • circleDerivative u s t :=
        ((hu.hasDerivAt_snd s t).differentiableAt.hasDerivAt.const_smul (χ s)).deriv
      rw [dbarField, h1, h2, dbarField, smul_add, mul_smul_comm]
      simp only [timeDerivative]
      abel
    set D := (L + 1) * M
    have hD : 0 < D := by positivity
    have hloop : ∀ s, |s - σ| ≤ 1 → ∫ t in (0 : ℝ)..1, ‖dbarField v s t‖ ^ 2 ≤ D ^ 2 :=
      fun s hs => by
      rw [← hv.dbar.norm_loop_sq]
      have e : hv.dbar.loop s = deriv β (s - σ) • hu.loop s + χ s • hu.dbar.loop s :=
        Subtype.ext (funext fun t => hd s t)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have h1 := mul_le_mul (hL (s - σ)) (hb s hs).1 (norm_nonneg _) hL0
      have h2 := mul_le_mul (hχ1 s) (hb s hs).2 (norm_nonneg _) zero_le_one
      simp only [D]
      linarith
    set φ := fun s => 32 * E * D * bandWeight 1 |s - σ|
    have hφ : ContinuousOn φ {s | s ≠ σ} := by
      refine continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun s hs => ?_)
      have : 0 < Real.sqrt |s - σ| := Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 hs))
      positivity
    have hN : ∀ x y, x ≤ y → σ ∉ Icc x y → ∫ s in x..y, φ s ≤ 32 * E * D := fun x y hxy hne => by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_of_le_one_right (by positivity)
        ((integral_bandWeight_le one_pos hxy hne).trans_eq Real.sqrt_one)
    have hφ' : ∀ s ∈ Icc (σ - 1) (σ + 1), s ≠ σ →
        ∫ t in (0 : ℝ)..1, ‖dbarField v s t‖ * ‖cauchyKernel (s - σ) t‖ ≤ φ s := fun s hs hne => by
      have hy : 0 < |s - σ| := abs_pos.2 (sub_ne_zero.2 hne)
      refine (integral_norm_mul_cauchyKernel_le (hv.dbar.continuous_right s) (sub_ne_zero.2 hne) hD
        (hloop s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩))).trans ?_
      have h1 : Real.exp (-(2 * Real.pi * |s - σ|)) / Real.sqrt (min |s - σ| 1) ≤
          8 * bandWeight 1 |s - σ| := by
        refine le_trans ?_ (PlaneRegularity.exp_div_sqrt_min_le hy)
        gcongr
        linarith [Real.pi_pos]
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
        hD.le).trans_eq ?_
      ring
    have hpair : ∀ s, |s - σ| = 1 → cauchyPairing v σ s = 0 := fun s hs => by
      simp [cauchyPairing, v, hχ0 s hs.ge]
    have h := norm_sub_mode_le hv (σ := σ) (a := σ - 1) (b := σ + 1) (by linarith) (by linarith) hφ
      hφ' fun x y _ hxy _ hne => hN x y hxy hne
    rw [hpair _ (by simp), hpair _ (by simp), norm_zero, zero_add, zero_add] at h
    have hv0 : v σ = u σ := funext fun t => by simp [v, hχσ]
    have hmean : ‖mode v 0 σ‖ ≤ M := by
      refine le_trans ?_ (hb σ (by simp)).1
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hu.norm_loop_sq, mode_zero, hv0]
      set x := ∫ t in (0 : ℝ)..1, ‖u σ t‖
      have hc := (hu.continuous_right σ).norm
      have h1 : ‖∫ t in (0 : ℝ)..1, u σ t‖ ≤ x :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      have h2 := intervalIntegral.integral_mono_on zero_le_one (μ := volume)
        ((continuous_const.mul ((continuous_const.mul hc).sub
          continuous_const)).intervalIntegrable 0 1) ((hc.pow 2).intervalIntegrable 0 1)
        (f := fun t => 1 * (2 * x * ‖u σ t‖ - x ^ 2)) fun t _ => by
          simp only [Pi.pow_apply]
          nlinarith [sq_nonneg (‖u σ t‖ - x)]
      simp only [one_mul] at h2
      rw [intervalIntegral.integral_sub ((hc.intervalIntegrable _ _).const_mul _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const] at h2
      simp only [sub_zero, one_smul, Pi.pow_apply] at h2
      nlinarith
    rw [hv0] at h
    have h3 := norm_le_norm_sub_add (u σ 0) (mode v 0 σ)
    have h4 : K * M = M + 2 * (32 * E * D) := by simp only [K, D]; ring
    linarith
  refine ⟨K, hK, fun {u} hu {σ M} hb t => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb σ (by simp)).1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := key (hu.turn t) (σ := σ) (M := M + ε / K) (by positivity) fun s hs => ?_
  · rw [zero_add, mul_add, mul_div_cancel₀ _ hK.ne'] at h
    exact h
  · have hle : M ≤ M + ε / K := le_add_of_nonneg_right (by positivity)
    rw [hu.norm_loop_turn]
    refine ⟨(hb s hs).1.trans hle, le_trans (le_of_eq ?_) ((hb s hs).2.trans hle)⟩
    rw [← hu.dbar.norm_loop_turn t]
    exact congrArg norm (Subtype.ext (funext fun r => dbarField_turn t s r))

end FarFloer.Taubes
