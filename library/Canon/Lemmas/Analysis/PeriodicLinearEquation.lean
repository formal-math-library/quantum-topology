/-
Linear differential equations with periodic coefficients and no periodic solution.
-/
import Canon.Lemmas.Analysis.BoundedLinearEquation
import Canon.Lemmas.Analysis.LinearEquationLine
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Periodic linear equations without periodic solutions

Let `ω` be a continuous periodic family of endomorphisms of a finite-dimensional space. If the
equation `w' = ω w` has no periodic solution but zero, then a periodic curve `w` and its derivative
are bounded by the mean square of `w' - ω w` over a period.

## Main result

* `PeriodicLinearEquation.exists_bound`: the estimate.
-/

open Set MeasureTheory

namespace PeriodicLinearEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ω : ℝ → E →L[ℝ] E} {l : ℝ}

/-- The square of the integral of a function is at most the length times the integral of its
square. -/
theorem sq_integral_le {f : ℝ → ℝ} (hf : Continuous f) (hl : 0 < l) :
    (∫ s in 0..l, f s) ^ 2 ≤ l * ∫ s in 0..l, f s ^ 2 := by
  set m := (∫ s in 0..l, f s) / l with hm
  have h : 0 ≤ ∫ s in 0..l, (f s - m) ^ 2 :=
    intervalIntegral.integral_nonneg hl.le fun _ _ => sq_nonneg _
  have e : ∫ s in 0..l, (f s - m) ^ 2 =
      (∫ s in 0..l, f s ^ 2) - 2 * m * (∫ s in 0..l, f s) + m ^ 2 * l := by
    have h1 : ∀ s, (f s - m) ^ 2 = f s ^ 2 - 2 * m * f s + m ^ 2 := fun s => by ring
    simp_rw [h1]
    have h2 : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume 0 l := fun hg =>
      hg.intervalIntegrable _ _
    rw [intervalIntegral.integral_add (h2 (by fun_prop)) (h2 (by fun_prop)),
      intervalIntegral.integral_sub (h2 (by fun_prop)) (h2 (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_comm l]
  have e' : l * ((∫ s in 0..l, f s ^ 2) - 2 * m * (∫ s in 0..l, f s) + m ^ 2 * l) =
      l * (∫ s in 0..l, f s ^ 2) - (∫ s in 0..l, f s) ^ 2 := by
    rw [hm]; field_simp; ring
  have := mul_nonneg hl.le (e ▸ h)
  linarith

variable [FiniteDimensional ℝ E]

/-- The fundamental solution of a periodic linear equation and its inverse. -/
theorem exists_fundamental (hω : Continuous ω) (hp : Function.Periodic ω l) (hl : 0 < l) :
    ∃ Φ Ψ : ℝ → E →L[ℝ] E, Φ 0 = 1 ∧ Ψ 0 = 1 ∧ (∀ t, HasDerivAt Φ (ω t * Φ t) t) ∧
      (∀ t, HasDerivAt Ψ (-(Ψ t * ω t)) t) ∧ (∀ t, Ψ t * Φ t = 1) ∧ ∀ t, Φ t * Ψ t = 1 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨M, hM⟩ := (hp.isBounded_of_continuous hl.ne' hω).exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (ω 0) (mem_range_self 0))
  obtain ⟨Φ, hΦ0, hΦ⟩ := LinearEquationLine.exists_solution hω
  obtain ⟨Ψ, ⟨hΨ0, hΨ⟩, -⟩ := BoundedLinearEquation.existsUnique_solution (a := fun t => -ω t)
    (M := ⟨M, hM0⟩) hω.neg (fun t => by
      rw [norm_neg]; exact hM _ (mem_range_self t)) 1
  have hΨ' : ∀ t, HasDerivAt Ψ (-(Ψ t * ω t)) t := fun t => (hΨ t).congr_deriv (mul_neg _ _)
  have h1 : ∀ t, Ψ t * Φ t = 1 := fun t => by
    have hc : ∀ t, HasDerivAt (fun t => Ψ t * Φ t) 0 t := fun t =>
      ((hΨ' t).mul (hΦ t)).congr_deriv (by rw [neg_mul, mul_assoc, neg_add_cancel])
    have := is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt) (fun t => (hc t).deriv) t 0
    simpa [hΦ0, hΨ0] using this
  refine ⟨Φ, Ψ, hΦ0, hΨ0, hΦ, hΨ', h1, fun t => ?_⟩
  have h2 : (Ψ t : E →ₗ[ℝ] E) * (Φ t : E →ₗ[ℝ] E) = 1 := by
    ext v
    exact DFunLike.congr_fun (h1 t) v
  have h3 := mul_eq_one_comm.1 h2
  ext v
  exact DFunLike.congr_fun h3 v

/-- If a periodic linear equation has no periodic solution but zero, then a periodic curve and its
derivative are bounded by the mean square of the error in the equation. -/
theorem exists_bound (hω : Continuous ω) (hp : Function.Periodic ω l) (hl : 0 < l)
    (hnd : ∀ w : ℝ → E, (∀ t, HasDerivAt w (ω t (w t)) t) → Function.Periodic w l → ∀ t, w t = 0) :
    ∃ c, 0 < c ∧ ∀ w : ℝ → E, ContDiff ℝ 1 w → Function.Periodic w l →
      (∀ t, c * ‖w t‖ ^ 2 ≤ ∫ s in 0..l, ‖deriv w s - ω s (w s)‖ ^ 2) ∧
      c * ∫ s in 0..l, ‖deriv w s‖ ^ 2 ≤ ∫ s in 0..l, ‖deriv w s - ω s (w s)‖ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨Φ, Ψ, hΦ0, hΨ0, hΦ, hΨ, hΨΦ, hΦΨ⟩ := exists_fundamental hω hp hl
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun t => (hΨ t).continuousAt
  obtain ⟨M, hM⟩ := (hp.isBounded_of_continuous hl.ne' hω).exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (ω 0) (mem_range_self 0))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 l)
    (f := fun t => ‖Φ t‖ + ‖Ψ t‖) (by fun_prop)
  have hBΦ : ∀ t ∈ Icc 0 l, ‖Φ t‖ ≤ B := fun t ht => by
    have := (le_abs_self _).trans (hB t ht)
    linarith [norm_nonneg (Ψ t)]
  have hBΨ : ∀ t ∈ Icc 0 l, ‖Ψ t‖ ≤ B := fun t ht => by
    have := (le_abs_self _).trans (hB t ht)
    linarith [norm_nonneg (Φ t)]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hBΦ 0 ⟨le_rfl, hl.le⟩)
  -- the monodromy has no fixed vector
  have hinj : Function.Injective (Ψ l - 1 : E →L[ℝ] E) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : Ψ l v = v := sub_eq_zero.1 hv
    have hl' : Φ l v = v := by
      conv_lhs => rw [← hv']
      exact DFunLike.congr_fun (hΦΨ l) v
    have hs : ∀ t, HasDerivAt (fun t => Φ t v) (ω t (Φ t v)) t := fun t =>
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t (hΦ t)
    have hs' : ∀ t, HasDerivAt (fun t => Φ (t + l) v) (ω t (Φ (t + l) v)) t := fun t => by
      have := (hs (t + l)).comp_add_const t l
      rwa [hp t] at this
    have heq : (fun t => Φ (t + l) v) = fun t => Φ t v := by
      refine LipschitzFlow.IsSol.eq_of_eq (K := ⟨M, hM0⟩) (v := fun t x => ω t x) (fun t => ?_)
        hs' hs (s := 0) (by simp [hl', hΦ0])
      exact (ω t).lipschitz.weaken (hM _ (mem_range_self t))
    have := hnd _ hs (fun t => congrFun heq t) 0
    simpa [hΦ0] using this
  obtain ⟨K, -, hK⟩ := (Ψ l - 1 : E →L[ℝ] E).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hK' : ∀ v, ‖v‖ ≤ K * ‖Ψ l v - v‖ := fun v => by
    simpa using hK.le_mul_dist v 0
  set C : ℝ := B * (K * B + B) with hC
  have hC0 : 0 ≤ C := by positivity
  -- the bound by the mean of the error
  have key : ∀ w : ℝ → E, ContDiff ℝ 1 w → Function.Periodic w l → ∀ t,
      ‖w t‖ ≤ C * ∫ s in 0..l, ‖deriv w s - ω s (w s)‖ := by
    intro w hw hwl t
    obtain ⟨t', ht', htt'⟩ := hwl.exists_mem_Ico₀ hl t
    rw [htt']
    clear htt' t
    have hwc : Continuous (deriv w) := hw.continuous_deriv le_rfl
    have hh : Continuous fun s => deriv w s - ω s (w s) :=
      hwc.sub (hω.clm_apply hw.continuous)
    have hi : ∀ t ∈ Icc 0 l, ‖Ψ t (w t) - w 0‖ ≤ B * ∫ s in 0..l, ‖deriv w s - ω s (w s)‖ := by
      intro t ht
      have hd : ∀ s, HasDerivAt (fun s => Ψ s (w s)) (Ψ s (deriv w s - ω s (w s))) s := fun s => by
        refine ((hΨ s).clm_apply (hw.differentiable (by simp) s).hasDerivAt).congr_deriv ?_
        simp [sub_eq_neg_add]
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ => hd s) ((hΨc.clm_apply hh).intervalIntegrable _ _)
      rw [hΨ0, one_apply_eq_self] at hint
      rw [← hint]
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.integral_mono_on ht.1
        ((hΨc.clm_apply hh).norm.intervalIntegrable _ _)
        ((hh.norm.const_mul B).intervalIntegrable _ _) fun s hs => ?_).trans ?_
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hBΨ s ⟨hs.1, hs.2.trans ht.2⟩) (norm_nonneg _))
      · exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall fun s => by positivity)
          ((hh.norm.const_mul B).intervalIntegrable _ _)
    have hwl0 : w l = w 0 := by simpa using hwl 0
    have h0 : ‖w 0‖ ≤ K * (B * ∫ s in 0..l, ‖deriv w s - ω s (w s)‖) :=
      (hK' (w 0)).trans (mul_le_mul_of_nonneg_left (hwl0 ▸ hi l ⟨hl.le, le_rfl⟩) K.2)
    have h1 := hi t' (Ico_subset_Icc_self ht')
    have h2 : ‖Ψ t' (w t')‖ ≤ ‖Ψ t' (w t') - w 0‖ + ‖w 0‖ := by
      simpa using norm_add_le (Ψ t' (w t') - w 0) (w 0)
    have h3 : Φ t' (Ψ t' (w t')) = w t' := DFunLike.congr_fun (hΦΨ t') (w t')
    rw [← h3]
    refine ((Φ t').le_of_opNorm_le (hBΦ t' (Ico_subset_Icc_self ht')) _).trans ?_
    rw [hC, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hB0
  set D : ℝ := C ^ 2 * l + 2 + 2 * M ^ 2 * l * (C ^ 2 * l) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D⁻¹, inv_pos.2 hD0, fun w hw hwl => ?_⟩
  have hwc : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hww : Continuous w := hw.continuous
  have hh : Continuous fun s => deriv w s - ω s (w s) := hwc.sub (hω.clm_apply hww)
  set F := ∫ s in 0..l, ‖deriv w s - ω s (w s)‖ ^ 2 with hF
  have hF0 : 0 ≤ F := intervalIntegral.integral_nonneg hl.le fun _ _ => by positivity
  have h1 : ∀ t, ‖w t‖ ^ 2 ≤ C ^ 2 * l * F := fun t => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (key w hw hwl t) 2).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sq_integral_le hh.norm hl) (sq_nonneg C)
  have h2 : ∫ s in 0..l, ‖deriv w s‖ ^ 2 ≤ 2 * F + 2 * M ^ 2 * l * (C ^ 2 * l) * F := by
    have hle : ∀ s, ‖deriv w s‖ ^ 2 ≤
        2 * ‖deriv w s - ω s (w s)‖ ^ 2 + 2 * M ^ 2 * (C ^ 2 * l * F) := fun s => by
      have ha : ‖deriv w s‖ ≤ ‖deriv w s - ω s (w s)‖ + ‖ω s (w s)‖ := by
        simpa using norm_add_le (deriv w s - ω s (w s)) (ω s (w s))
      have hb : ‖ω s (w s)‖ ^ 2 ≤ M ^ 2 * (C ^ 2 * l * F) := by
        refine (pow_le_pow_left₀ (norm_nonneg _)
          ((ω s).le_of_opNorm_le (hM _ (mem_range_self s)) _) 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (h1 s) (sq_nonneg M)
      have hc := pow_le_pow_left₀ (norm_nonneg _) ha 2
      nlinarith [sq_nonneg (‖deriv w s - ω s (w s)‖ - ‖ω s (w s)‖)]
    refine (intervalIntegral.integral_mono_on hl.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => hle s).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hpos : 0 ≤ 2 * M ^ 2 * l * (C ^ 2 * l) * F := by positivity
  have hpos' : 0 ≤ C ^ 2 * l * F := by positivity
  refine ⟨fun t => ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hD0, hD]
    linarith [h1 t]
  · rw [inv_mul_le_iff₀ hD0, hD]
    linarith

end PeriodicLinearEquation
