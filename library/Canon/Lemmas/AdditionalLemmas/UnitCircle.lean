/-
Integrals over the unit circle with a double pole in a parameter.
-/
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Integrals of `Λ(q) dq / (p - q)²` over the unit circle

## Main results

* `AdditionalLemmas.UnitCircle.integral_eq_circleIntegral`: the integral over `t ↦ e^{2πit}`,
  `t ∈ [0, 1]`, is the circle integral.
* `AdditionalLemmas.UnitCircle.circleIntegral_polar`: outside the circle the integral for
  `Λ = Σ c_n / (2πi n q^n)` is `Σ c_n / p^(n+1)`.
* `AdditionalLemmas.UnitCircle.exists_norm_integral_le`: near the centre it is bounded, for every
  continuous `Λ`.
* `AdditionalLemmas.UnitCircle.not_eventually_eq_integral`: so near the centre it is not `1 / p⁵`.
-/

open Complex Filter Metric Set
open scoped Topology Real

namespace AdditionalLemmas.UnitCircle

/-- The unit circle `t ↦ e^{2πit}` has the velocity `2πi e^{2πit}`. -/
theorem hasDerivAt_loop (t : ℝ) :
    HasDerivAt (fun t : ℝ => circleMap 0 1 (2 * π * t))
      (2 * π * (circleMap 0 1 (2 * π * t) * I)) t := by
  have h := (hasDerivAt_circleMap 0 1 (2 * π * t)).scomp t ((hasDerivAt_id t).const_mul (2 * π))
  exact h.congr_deriv (by rw [mul_one, real_smul]; push_cast; ring)

/-- The integral over `t ↦ e^{2πit}`, `t ∈ [0, 1]`, is the circle integral. -/
theorem integral_eq_circleIntegral (f : ℂ → ℂ) :
    ∫ t in (0 : ℝ)..1, f (circleMap 0 1 (2 * π * t)) *
      (2 * π * (circleMap 0 1 (2 * π * t) * I)) = ∮ z in C(0, 1), f z := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun θ => deriv (circleMap 0 1) θ • f (circleMap 0 1 θ)) (2 * π)
  rw [mul_zero, mul_one] at h
  rw [circleIntegral, ← h, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [deriv_circleMap, smul_eq_mul, real_smul]
  push_cast
  ring

/-- The loop `t ↦ e^{2πit}`, `t ∈ [0, 1]`, runs through the unit circle. -/
theorem image_loop : (fun t : ℝ => circleMap 0 1 (2 * π * t)) '' Icc 0 1 = sphere 0 1 := by
  refine Subset.antisymm (image_subset_iff.2 fun t _ => circleMap_mem_sphere 0 zero_le_one _) ?_
  intro z hz
  rw [← abs_one, ← image_circleMap_Ioc] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  refine ⟨θ / (2 * π), ⟨div_nonneg hθ.1.le Real.two_pi_pos.le,
    (div_le_one Real.two_pi_pos).2 hθ.2⟩, ?_⟩
  simp only [mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- The loop `t ↦ e^{2πit}` is continuously differentiable. -/
theorem contDiff_loop : ContDiff ℝ 1 fun t : ℝ => circleMap 0 1 (2 * π * t) :=
  (contDiff_circleMap 0 1).comp (contDiff_const.mul contDiff_id)

private theorem ne_zero_of_mem_sphere {q : ℂ} (hq : q ∈ sphere (0 : ℂ) 1) : q ≠ 0 := by
  rintro rfl
  simp at hq

private theorem sub_ne_zero_of_mem_closedBall {p q : ℂ} (hp : 1 < ‖p‖)
    (hq : q ∈ closedBall (0 : ℂ) 1) : p - q ≠ 0 := fun h => by
  rw [sub_eq_zero.1 h] at hp
  exact absurd (mem_closedBall_zero_iff.1 hq) (not_le.2 hp)

/-- `dq / (q^n (p - q)^m)` is integrable over the unit circle for `|p| > 1`. -/
theorem circleIntegrable_poles {p : ℂ} (hp : 1 < ‖p‖) (n m : ℕ) :
    CircleIntegrable (fun q => (q ^ n)⁻¹ * ((p - q) ^ m)⁻¹) 0 1 :=
  ContinuousOn.circleIntegrable zero_le_one <|
    .mul (.inv₀ (by fun_prop) fun q hq => pow_ne_zero _ (ne_zero_of_mem_sphere hq))
      (.inv₀ (by fun_prop) fun q hq => pow_ne_zero _
        (sub_ne_zero_of_mem_closedBall hp (sphere_subset_closedBall hq)))

/-- For `|p| > 1`, `∮ dq / (p - q)^m = 0` over the unit circle. -/
theorem circleIntegral_outside {p : ℂ} (hp : 1 < ‖p‖) (m : ℕ) :
    ∮ q in C(0, 1), ((p - q) ^ m)⁻¹ = 0 :=
  circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one countable_empty
    (.inv₀ (by fun_prop) fun q hq => pow_ne_zero _ (sub_ne_zero_of_mem_closedBall hp hq))
    fun q hq => .inv (by fun_prop)
      (pow_ne_zero _ (sub_ne_zero_of_mem_closedBall hp (ball_subset_closedBall hq.1)))

/-- For `|p| > 1`, `1/(q^(n+1) (p - q)^(m+1)) = (1/(q^(n+1) (p - q)^m) + 1/(q^n (p - q)^(m+1))) / p`
under the integral. -/
theorem circleIntegral_poles_succ {p : ℂ} (hp : 1 < ‖p‖) (n m : ℕ) :
    ∮ q in C(0, 1), (q ^ (n + 1))⁻¹ * ((p - q) ^ (m + 1))⁻¹ =
      p⁻¹ * ((∮ q in C(0, 1), (q ^ (n + 1))⁻¹ * ((p - q) ^ m)⁻¹) +
        ∮ q in C(0, 1), (q ^ n)⁻¹ * ((p - q) ^ (m + 1))⁻¹) := by
  rw [← circleIntegral.integral_add (circleIntegrable_poles hp _ _)
    (circleIntegrable_poles hp _ _), ← circleIntegral.integral_const_mul]
  refine circleIntegral.integral_congr zero_le_one fun q hq => ?_
  have hq0 := ne_zero_of_mem_sphere hq
  have hpq := sub_ne_zero_of_mem_closedBall hp (sphere_subset_closedBall hq)
  have hp0 : p ≠ 0 := norm_pos_iff.1 (one_pos.trans hp)
  field_simp
  ring

/-- For `|p| > 1`, `∮ dq / (q^(n+1) (p - q)) = 2πi / p^(n+1)` over the unit circle. -/
theorem circleIntegral_simplePole {p : ℂ} (hp : 1 < ‖p‖) (n : ℕ) :
    ∮ q in C(0, 1), (q ^ (n + 1))⁻¹ * ((p - q) ^ 1)⁻¹ = 2 * π * I * (p ^ (n + 1))⁻¹ := by
  have hp0 : p ≠ 0 := norm_pos_iff.1 (one_pos.trans hp)
  induction n with
  | zero =>
    have h := circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self (x := (0 : ℂ)) one_pos)
    have h1 := circleIntegral_outside hp 1
    simp only [sub_zero] at h
    rw [circleIntegral_poles_succ hp 0 0]
    simp only [zero_add, pow_one, pow_zero, inv_one, mul_one, one_mul] at h1 ⊢
    rw [h, h1, add_zero, mul_comm]
  | succ n ih =>
    have h := circleIntegral.integral_sub_zpow_of_ne (n := -(n + 2 : ℤ)) (by omega) 0 0 1
    have h2 : ∮ q in C(0, 1), (q ^ (n + 1 + 1))⁻¹ * ((p - q) ^ 0)⁻¹ = 0 := by
      rw [← h]
      congr 1
      funext q
      rw [pow_zero, inv_one, mul_one, sub_zero, zpow_neg]
      norm_cast
    rw [circleIntegral_poles_succ hp (n + 1) 0, ih, h2, zero_add, pow_succ p (n + 1)]
    field_simp

/-- For `|p| > 1`, `∮ dq / (q^n (p - q)²) = 2πi n / p^(n+1)` over the unit circle. -/
theorem circleIntegral_doublePole {p : ℂ} (hp : 1 < ‖p‖) (n : ℕ) :
    ∮ q in C(0, 1), (q ^ n)⁻¹ * ((p - q) ^ 2)⁻¹ = 2 * π * I * n * (p ^ (n + 1))⁻¹ := by
  have hp0 : p ≠ 0 := norm_pos_iff.1 (one_pos.trans hp)
  induction n with
  | zero =>
    simpa only [pow_zero, inv_one, one_mul, Nat.cast_zero, mul_zero, zero_mul] using
      circleIntegral_outside hp 2
  | succ n ih =>
    rw [circleIntegral_poles_succ hp n 1, circleIntegral_simplePole hp, ih]
    push_cast
    field_simp
    ring

/-- Outside the unit circle, `∮ Λ(q) dq / (p - q)² = Σ c_n / p^(n+1)` for
`Λ = Σ c_n / (2πi n q^n)`, the sums over finitely many `n ≥ 1`. -/
theorem circleIntegral_polar {s : Finset ℕ} (hs : 0 ∉ s) (c : ℕ → ℂ) {p : ℂ} (hp : 1 < ‖p‖) :
    ∮ q in C(0, 1), ((p - q) ^ 2)⁻¹ * ∑ n ∈ s, c n / (2 * π * I * n) * (q ^ n)⁻¹ =
      ∑ n ∈ s, c n * (p ^ (n + 1))⁻¹ := by
  have h : ∀ q, ((p - q) ^ 2)⁻¹ * ∑ n ∈ s, c n / (2 * π * I * n) * (q ^ n)⁻¹ =
      ∑ n ∈ s, c n / (2 * π * I * n) * ((q ^ n)⁻¹ * ((p - q) ^ 2)⁻¹) := fun q => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hi : ∀ n ∈ s, CircleIntegrable
      (fun q => c n / (2 * π * I * n) * ((q ^ n)⁻¹ * ((p - q) ^ 2)⁻¹)) 0 1 := fun n _ =>
    (circleIntegrable_poles hp n 2).const_smul
  simp only [h]
  rw [circleIntegral.integral_fun_sum hi]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hs (h ▸ hn)
  rw [circleIntegral.integral_const_mul, circleIntegral_doublePole hp]
  field_simp [two_pi_I_ne_zero]

/-- Near the centre, `∫ Λ dq / (p - q)²` over the unit circle is bounded. -/
theorem exists_norm_integral_le {density : ℝ → ℂ} (h : ContinuousOn density (Icc 0 1)) :
    ∃ C, ∀ p : ℂ, ‖p‖ ≤ 1 / 2 → ‖∫ t in (0 : ℝ)..1, ((p - circleMap 0 1 (2 * π * t)) ^ 2)⁻¹ *
      density t * (2 * π * (circleMap 0 1 (2 * π * t) * I))‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine ⟨4 * C * (2 * π), fun p hp => ?_⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t => ((p - circleMap 0 1 (2 * π * t)) ^ 2)⁻¹ * density t *
      (2 * π * (circleMap 0 1 (2 * π * t) * I))) (C := 4 * C * (2 * π)) fun t ht => ?_
  · simpa using h
  rw [uIoc_of_le zero_le_one] at ht
  have hγ : ‖circleMap 0 1 (2 * π * t)‖ = 1 := by simp
  have h1 : 1 / 2 ≤ ‖p - circleMap 0 1 (2 * π * t)‖ := by
    have := norm_sub_norm_le (circleMap 0 1 (2 * π * t)) p
    rw [hγ, norm_sub_rev] at this
    linarith
  have h2 : ‖((p - circleMap 0 1 (2 * π * t)) ^ 2)⁻¹‖ ≤ 4 := by
    rw [norm_inv, norm_pow]
    refine inv_le_of_inv_le₀ (by norm_num) ?_
    nlinarith
  have h3 : ‖(2 * π * (circleMap 0 1 (2 * π * t) * I) : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [norm_mul, norm_mul, h3]
  gcongr
  exact hC t (Ioc_subset_Icc_self ht)

/-- Near the centre, the centre itself left out, `1 / p⁵` is no sum of integrals over the unit
circle. -/
theorem not_eventually_eq_integral {n : ℕ} {density : Fin n → ℝ → ℂ}
    (h : ∀ k, ContinuousOn (density k) (Icc 0 1)) :
    ¬ ∀ᶠ p in 𝓝[≠] (0 : ℂ), (p ^ 5)⁻¹ =
      ∑ k, ∫ t in (0 : ℝ)..1, ((p - circleMap 0 1 (2 * π * t)) ^ 2)⁻¹ * density k t *
        (2 * π * (circleMap 0 1 (2 * π * t) * I)) := by
  intro hp
  choose C hC using fun k => exists_norm_integral_le (h k)
  have ht : Tendsto (fun p : ℂ => ‖(p ^ 5)⁻¹‖) (𝓝[≠] 0) atTop :=
    tendsto_norm_cobounded_atTop.comp <| tendsto_inv₀_nhdsNE_zero.comp <| tendsto_nhdsWithin_iff.2
      ⟨((continuous_pow 5).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun p hp => pow_ne_zero 5 hp⟩
  have hb : ∀ᶠ p in 𝓝[≠] (0 : ℂ), ‖p‖ ≤ 1 / 2 := nhdsWithin_le_nhds <| by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) (half_pos one_pos)] with p hp
    simpa using hp
  obtain ⟨p, ⟨hp, hp'⟩, hp''⟩ := ((hp.and hb).and (ht.eventually_gt_atTop (∑ k, C k))).exists
  rw [hp] at hp''
  exact (norm_sum_le_of_le _ fun k _ => hC k p hp').not_gt hp''

end AdditionalLemmas.UnitCircle
