/-
The energy of weak curves in small discs.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.WeightedEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Decay of the energy

By Stokes' theorem and the isoperimetric inequality the energy of a weak curve in a disc is at most
a constant times the energy in the annulus around it, up to the area. So it decays like a power of
the radius.

## Main results

* `EmbeddedContact.exists_energy_le`: discs and annuli.
* `EmbeddedContact.IsWeakCurve.exists_integral_le`: decay of the energy.
-/

open Complex MeasureTheory Metric Real Set
open scoped ContDiff

namespace EmbeddedContact

/-- The energy of a weak curve in a disc is at most a constant times the energy in the annulus
around it, up to the area. -/
theorem exists_energy_le (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ}
    {y : ℂ → Fin N → ℂ} {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}, IsWeakCurve J R y y' → 1 < R →
      IsNearlyStandard J K (ball 0 2 ×ˢ ball 0 R) →
        (∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, ∀ z, J p (0, z) = (0, I * z)) →
          ∀ (x₀ : ℂ) (s : ℝ), 0 < s → closedBall x₀ (2 * s) ⊆ ball 0 2 →
            ∫ x in ball x₀ s, ∑ i, ‖y' x i‖ ^ 2 ≤
              C * ((∫ x in ball x₀ (2 * s), ∑ i, ‖y' x i‖ ^ 2) -
                ∫ x in ball x₀ s, ∑ i, ‖y' x i‖ ^ 2) + C * s ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := exists_abs_setIntegral_le N
  obtain ⟨B, hB0, hB⟩ := exists_radial_cutoff
  refine ⟨9 * (A * B) + 9 * (B * N * (4 * π)), by positivity,
    fun {J K R y y'} h hR hK hv x₀ s hs h2 => ?_⟩
  obtain ⟨ζ, w, hζ, hζ0, hζ1, hζs, hw, hd1, hdI, hw1, hw2, hwB⟩ := hB x₀ s hs
  have hc : HasCompactSupport ζ :=
    (isCompact_closedBall x₀ (2 * s)).of_isClosed_subset (isClosed_tsupport ζ) hζs
  have h3 := h.setIntegral_mul_sum_le hR hK hv hζ hc (hζs.trans h2) hζ0 x₀
  have h4 : ball x₀ (2 * s) ⊆ ball 0 2 := ball_subset_closedBall.trans h2
  have h5 : ball x₀ s ⊆ ball x₀ (2 * s) := ball_subset_ball (by linarith)
  have hE := h.integrableOn.mono_set h4
  have hbdd {f : ℂ → ℝ} {χ : ℂ → ℝ} (hf : IntegrableOn f (ball x₀ (2 * s))) (hχ : Continuous χ) :
      IntegrableOn (fun x => χ x * f x) (ball x₀ (2 * s)) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ (2 * s)).exists_bound_of_continuousOn hχ.continuousOn
    refine hf.bdd_mul hχ.aestronglyMeasurable (c := C) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx)
  -- the left side
  have h6 : ∫ x in ball x₀ s, ∑ i, ‖y' x i‖ ^ 2 ≤ ∫ x in ball 0 2, ζ x * ∑ i, ‖y' x i‖ ^ 2 := by
    obtain ⟨D, hD⟩ := hζ.continuous.bounded_above_of_compact_support hc
    rw [setIntegral_congr_fun (g := fun x => ζ x * ∑ i, ‖y' x i‖ ^ 2) measurableSet_ball
      fun x hx => by simp only [hζ1 x hx, one_mul]]
    exact setIntegral_mono_set (h.integrableOn.bdd_mul hζ.continuous.aestronglyMeasurable
      (.of_forall hD)) (.of_forall fun x => mul_nonneg (hζ0 x) (by positivity))
      (h5.trans h4).eventuallyLE
  -- the right side
  have h7 : ∫ x in ball 0 2, ∑ i, (fderiv ℝ ζ x I * ((y x i).re * (y' x i 1).im) -
        fderiv ℝ ζ x 1 * ((y x i).re * (y' x i I).im + (x - x₀).re)) =
      (∫ x in ball x₀ (2 * s), w ‖x - x₀‖ * ∑ i, (y x i).re * (y' x i ((x - x₀) * I)).im) +
        ∫ x in ball x₀ (2 * s), w ‖x - x₀‖ * (N * (x - x₀).re ^ 2) := by
    have e1 := hbdd ((h.integrableOn_sum_apply_mul (G := fun z => z.re • imCLM)
      (by fun_prop) x₀).mono_set h4) (χ := fun x => w ‖x - x₀‖) (by fun_prop)
    simp only [smul_apply, imCLM_apply, smul_eq_mul] at e1
    have e2 : IntegrableOn (fun x => w ‖x - x₀‖ * (N * (x - x₀).re ^ 2)) (ball x₀ (2 * s)) :=
      ((by fun_prop : Continuous fun x => w ‖x - x₀‖ * (N * (x - x₀).re ^ 2)).continuousOn
        |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    rw [← integral_add e1 e2,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball h4]
    · congr with x
      have e3 : (x - x₀) * I = (-(x - x₀).im) • (1 : ℂ) + (x - x₀).re • I := by
        apply Complex.ext <;> simp
      have e4 (i : Fin N) : (y' x i ((x - x₀) * I)).im =
          -(x - x₀).im * (y' x i 1).im + (x - x₀).re * (y' x i I).im := by
        rw [e3, map_add, map_smul, map_smul]
        simp
      have e5 : (N : ℝ) * (x - x₀).re ^ 2 = ∑ _i : Fin N, (x - x₀).re ^ 2 := by simp
      rw [e5, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e4, hd1, hdI]
      ring
    · intro x hx
      have e3 : w ‖x - x₀‖ = 0 := hw2 _ (by
        have e4 := hx.2
        rwa [mem_ball, dist_eq_norm, not_lt] at e4)
      simp [hd1, hdI, e3]
  have h8 : ∫ x in ball x₀ (2 * s), |w ‖x - x₀‖| * ‖x - x₀‖ ^ 2 * ∑ i, ‖y' x i‖ ^ 2 ≤
      B * ((∫ x in ball x₀ (2 * s), ∑ i, ‖y' x i‖ ^ 2) -
        ∫ x in ball x₀ s, ∑ i, ‖y' x i‖ ^ 2) := by
    have e1 : IntegrableOn ((ball x₀ s).indicator fun x => ∑ i, ‖y' x i‖ ^ 2) (ball x₀ (2 * s)) :=
      hE.indicator measurableSet_ball
    have e2 : ∫ x in ball x₀ (2 * s), (ball x₀ s).indicator (fun x => ∑ i, ‖y' x i‖ ^ 2) x =
        ∫ x in ball x₀ s, ∑ i, ‖y' x i‖ ^ 2 := by
      rw [setIntegral_indicator measurableSet_ball, inter_eq_right.2 h5]
    rw [← e2, ← integral_sub hE e1, ← integral_const_mul]
    refine setIntegral_mono (hbdd hE (by fun_prop)) ((hE.sub e1).const_mul B) fun x => ?_
    by_cases hx : x ∈ ball x₀ s
    · rw [mem_ball, dist_eq_norm] at hx
      simp [hx, dist_eq_norm, hw1 _ (norm_nonneg _) hx]
    · simp only [indicator_of_notMem hx, sub_zero]
      gcongr
      exact hwB _
  have h9 : ∫ x in ball x₀ (2 * s), w ‖x - x₀‖ * (N * (x - x₀).re ^ 2) ≤
      B * N * (4 * π) * s ^ 2 := by
    refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := B * N)
      measure_ball_lt_top fun x _ => ?_).trans ?_)
    · rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        Nat.abs_cast]
      have e1 := abs_re_le_norm (x - x₀)
      calc |w ‖x - x₀‖| * (N * |(x - x₀).re| ^ 2) ≤ |w ‖x - x₀‖| * (N * ‖x - x₀‖ ^ 2) := by gcongr
        _ = |w ‖x - x₀‖| * ‖x - x₀‖ ^ 2 * N := by ring
        _ ≤ B * N := by
            gcongr
            exact hwB _
    · rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity)]
      refine le_of_eq ?_
      simp
      ring
  have h10 := (le_abs_self _).trans (hA h h4 w hw)
  have h11 : 0 ≤ (∫ x in ball x₀ (2 * s), ∑ i, ‖y' x i‖ ^ 2) -
      ∫ x in ball x₀ s, ∑ i, ‖y' x i‖ ^ 2 :=
    sub_nonneg.2 (setIntegral_mono_set hE (.of_forall fun x => by positivity) h5.eventuallyLE)
  rw [h7] at h3
  have h12 := mul_le_mul_of_nonneg_left h8 hA0
  have h13 : 0 ≤ 9 * (B * N * (4 * π)) := by positivity
  have h14 : 0 ≤ 9 * (A * B) * s ^ 2 := by positivity
  nlinarith [mul_nonneg h13 h11]

/-- Functions that decay by a factor when the radius is halved are bounded by a power. -/
theorem exists_le_rpow {C : ℝ} (hC : 0 ≤ C) : ∃ δ : ℝ, 0 < δ ∧ ∀ r M : ℝ, 0 < r → 0 ≤ M →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : ℝ → ℝ, (∀ s, 0 < s → s < r → f s ≤ M) →
      (∀ s, 0 < s → 2 * s < r → f s ≤ C * (f (2 * s) - f s) + C * s ^ 2) →
        ∀ s, 0 < s → s < r → f s ≤ D * s ^ δ := by
  have h1 : 0 < 1 + C := by positivity
  set δ : ℝ := 1 / (1 + C) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one h1]
    linarith
  refine ⟨δ, hδ0, fun r M hr hM => ?_⟩
  set D : ℝ := M * (2 / r) ^ δ + (1 + C) ^ 2 * (C * r ^ (2 - δ)) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D, hD0, fun f hf hfs => ?_⟩
  have h2 (s : ℝ) (hs : 0 < s) (hsr : s < r) (h3 : r ≤ 2 * s) : f s ≤ D * s ^ δ := by
    have h4 : 1 ≤ (2 / r) ^ δ * s ^ δ := by
      rw [← Real.mul_rpow (by positivity) hs.le]
      refine Real.one_le_rpow ?_ hδ0.le
      rw [div_mul_eq_mul_div, one_le_div hr]
      exact h3
    calc f s ≤ M := hf s hs hsr
      _ ≤ M * ((2 / r) ^ δ * s ^ δ) := le_mul_of_one_le_right hM h4
      _ = M * (2 / r) ^ δ * s ^ δ := by ring
      _ ≤ D * s ^ δ := by
          gcongr
          rw [hD]
          exact le_add_of_nonneg_right (by positivity)
  have h3 (n : ℕ) : ∀ s, 0 < s → s < r → r ≤ 2 ^ (n + 1) * s → f s ≤ D * s ^ δ := by
    induction n with
    | zero => exact fun s hs hsr h3 => h2 s hs hsr (by simpa using h3)
    | succ n ih =>
      intro s hs hsr h3
      rcases le_or_gt r (2 * s) with h4 | h4
      · exact h2 s hs hsr h4
      · have h5 := ih (2 * s) (by positivity) h4 (by rw [pow_succ] at h3; linarith)
        have h6 := hfs s hs h4
        have h7 : (2 * s) ^ δ ≤ (1 + δ) * s ^ δ := by
          rw [Real.mul_rpow two_pos.le hs.le]
          gcongr
          have h8 := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) hδ0.le hδ1
          rw [mul_one] at h8
          exact (by norm_num : (2 : ℝ) = 1 + 1) ▸ h8
        have h8 : s ^ 2 ≤ r ^ (2 - δ) * s ^ δ := by
          calc s ^ 2 = s ^ (2 - δ) * s ^ δ := by
                rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_two]
            _ ≤ r ^ (2 - δ) * s ^ δ := by
                gcongr
                linarith
        have h9 : 0 < s ^ δ := by positivity
        have h10 : C * δ = 1 - δ := by
          rw [hδ]
          field_simp
          ring
        have h11 : C * r ^ (2 - δ) ≤ D * δ := by
          have h12 : (1 + C) * δ = 1 := by
            rw [hδ]
            field_simp
          have h13 : 0 ≤ C * r ^ (2 - δ) := by positivity
          calc C * r ^ (2 - δ) ≤ (1 + C) * (C * r ^ (2 - δ)) := by nlinarith
            _ = (1 + C) ^ 2 * (C * r ^ (2 - δ)) * δ := by
                linear_combination (-(1 + C) * (C * r ^ (2 - δ))) * h12
            _ ≤ D * δ := by
                gcongr
                rw [hD]
                exact le_add_of_nonneg_left (by positivity)
        have h12 : (1 + C) * f s ≤ (1 + C) * (D * s ^ δ) := by
          calc (1 + C) * f s ≤ C * f (2 * s) + C * s ^ 2 := by linarith
            _ ≤ C * (D * ((1 + δ) * s ^ δ)) + C * (r ^ (2 - δ) * s ^ δ) := by
                gcongr
                exact h5.trans (by gcongr)
            _ = (C * D + D * (C * δ) + C * r ^ (2 - δ)) * s ^ δ := by ring
            _ ≤ (C * D + D * (C * δ) + D * δ) * s ^ δ := by gcongr
            _ = (1 + C) * (D * s ^ δ) := by
                rw [h10]
                ring
        exact le_of_mul_le_mul_left h12 h1
  intro s hs hsr
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / s) one_lt_two
  refine h3 n s hs hsr ?_
  rw [div_lt_iff₀ hs] at hn
  rw [pow_succ]
  nlinarith [pow_pos (two_pos (α := ℝ)) n]

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {N : ℕ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

/-- **Decay of the energy** of weak curves, in discs that stay away from the boundary. -/
theorem IsWeakCurve.exists_integral_le_of_closedBall_subset (h : IsWeakCurve J R y y') (hR : 1 < R)
    (hK : IsNearlyStandard J K (ball 0 2 ×ˢ ball 0 R))
    (hv : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, ∀ z, J p (0, z) = (0, I * z)) {r : ℝ}
    (hr : 0 < r) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ x s, closedBall x r ⊆ ball 0 2 → 0 < s → s < r →
      ∫ w in ball x s, ∑ i, ‖y' w i‖ ^ 2 ≤ C * s ^ δ := by
  obtain ⟨C, hC0, hC⟩ := exists_energy_le N
  obtain ⟨δ, hδ0, hδ⟩ := exists_le_rpow hC0
  obtain ⟨D, hD0, hD⟩ := hδ r (∫ w in ball 0 2, ∑ i, ‖y' w i‖ ^ 2) hr
    (integral_nonneg fun x => by positivity)
  refine ⟨D, δ, hD0, hδ0, fun x s hx hs hsr => hD (fun s => ∫ w in ball x s, ∑ i, ‖y' w i‖ ^ 2)
    (fun s _ hsr => ?_) (fun s hs hsr => ?_) s hs hsr⟩
  · exact setIntegral_mono_set h.integrableOn (.of_forall fun x => by positivity)
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall hsr.le)).trans hx).eventuallyLE
  · exact hC h hR hK hv x s hs ((closedBall_subset_closedBall hsr.le).trans hx)

/-- **Decay of the energy** of weak curves in small discs. -/
theorem IsWeakCurve.exists_integral_le (h : IsWeakCurve J R y y') (hR : 1 < R)
    (hK : IsNearlyStandard J K (ball 0 2 ×ˢ ball 0 R))
    (hv : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, ∀ z, J p (0, z) = (0, I * z)) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ x s, ‖x‖ < 1 → 0 < s → s < 1 →
      ∫ w in ball x s, ∑ i, ‖y' w i‖ ^ 2 ≤ C * s ^ δ := by
  obtain ⟨C, δ, -, hδ, hC⟩ := h.exists_integral_le_of_closedBall_subset hR hK hv one_pos
  refine ⟨C, δ, hδ, fun x s hx hs hs1 => hC x s (fun w hw => ?_) hs hs1⟩
  rw [mem_closedBall, dist_eq_norm] at hw
  rw [mem_ball_zero_iff]
  calc ‖w‖ = ‖w - x + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖w - x‖ + ‖x‖ := norm_add_le _ _
    _ < 2 := by linarith

end EmbeddedContact
