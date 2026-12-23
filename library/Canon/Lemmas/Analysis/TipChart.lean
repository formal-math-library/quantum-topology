/-
The Morse lemma with a parameter, in the form of a chart.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve
import Canon.Lemmas.Analysis.ImplicitSmooth

/-!
# The Morse lemma with a parameter

Let `H u` be a smooth family of functions of one real variable and let `τ u` be a critical point
of `H u` that moves smoothly with `u` and is non-degenerate at the time `u₀`.  Then near `u₀`
the function `H u` is, in a coordinate `v` about `τ u` that depends smoothly on `u`, the
quadratic function `H u (τ u) ± v ^ 2`.

## Main statements

* `ParametricMorse.add_sq_mul_tipRemainder`: Taylor's formula of second order at a critical
  point, with a remainder that is jointly smooth.
* `ParametricMorse.exists_tipChart`: the Morse lemma with a parameter.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace ParametricMorse

variable {H : ℝ → ℝ → ℝ} {τ : ℝ → ℝ}

/-- The second derivative in the second variable of a jointly smooth function is jointly
smooth. -/
theorem contDiff_deriv_deriv (hH : ContDiff ℝ ∞ (Function.uncurry H)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (deriv (H p.1)) p.2 :=
  Reidemeister.Smooth.contDiff_deriv_moving (γ := fun u x => deriv (H u) x)
    (Reidemeister.Smooth.contDiff_deriv_moving hH)

/-- The remainder of second order of `H u` about the point `τ u`, in integral form. -/
def tipRemainder (H : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (u y : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, (1 - r) * deriv (deriv (H u)) (τ u + r * y)

/-- The remainder of second order is jointly smooth. -/
theorem contDiff_tipRemainder (hH : ContDiff ℝ ∞ (Function.uncurry H)) (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => tipRemainder H τ p.1 p.2 := by
  have h2 := contDiff_deriv_deriv hH
  refine contDiff_intervalIntegral_of_contDiff
    (ψ := fun (p : ℝ × ℝ) (r : ℝ) => (1 - r) * deriv (deriv (H p.1)) (τ p.1 + r * p.2)) ?_
  have h3 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.1.1, τ q.1.1 + q.2 * q.1.2) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((hτ.comp (contDiff_fst.comp contDiff_fst)).add
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
  exact (contDiff_const.sub contDiff_snd).mul (h2.comp h3)

/-- The remainder of second order at the point itself is half of the second derivative. -/
theorem tipRemainder_zero (H : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (u : ℝ) :
    tipRemainder H τ u 0 = deriv (deriv (H u)) (τ u) / 2 := by
  unfold tipRemainder
  simp only [mul_zero, add_zero]
  have h : ∫ r in (0 : ℝ)..1, (1 - r) = 1 / 2 := by
    have h1 : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => r - r ^ 2 / 2) (1 - r) r := by
      intro r _
      have h2 := (hasDerivAt_id r).sub (((hasDerivAt_id r).pow 2).div_const 2)
      refine h2.congr_deriv ?_
      simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  rw [intervalIntegral.integral_mul_const, h]
  ring

/-- Taylor's formula of second order at a critical point, with the remainder in integral
form. -/
theorem add_sq_mul_tipRemainder (hH : ContDiff ℝ ∞ (Function.uncurry H)) {u : ℝ}
    (hc : deriv (H u) (τ u) = 0) (y : ℝ) :
    H u (τ u + y) = H u (τ u) + y ^ 2 * tipRemainder H τ u y := by
  have hHu : ContDiff ℝ ∞ (H u) := Reidemeister.Smooth.contDiff_moving_right hH u
  have hH1 : ∀ x, HasDerivAt (H u) (deriv (H u) x) x := fun x =>
    (hHu.differentiable (by simp) x).hasDerivAt
  have hdHu : ContDiff ℝ ∞ (deriv (H u)) := (contDiff_infty_iff_deriv.mp hHu).2
  have hH2 : ∀ x, HasDerivAt (deriv (H u)) (deriv (deriv (H u)) x) x := fun x =>
    (hdHu.differentiable (by simp) x).hasDerivAt
  have hddHu : Continuous (deriv (deriv (H u))) := (contDiff_infty_iff_deriv.mp hdHu).2.continuous
  have hline : ∀ r : ℝ, HasDerivAt (fun r : ℝ => τ u + r * y) y r := fun r => by
    simpa using ((hasDerivAt_id r).mul_const y).const_add (τ u)
  -- the function whose derivative is the integrand
  have hF : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => (1 - r) * (deriv (H u) (τ u + r * y) * y) + H u (τ u + r * y))
        (y ^ 2 * ((1 - r) * deriv (deriv (H u)) (τ u + r * y))) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => H u (τ u + r * y)) (deriv (H u) (τ u + r * y) * y) r :=
      (hH1 _).comp r (hline r)
    have h2 : HasDerivAt (fun r : ℝ => deriv (H u) (τ u + r * y) * y)
        (deriv (deriv (H u)) (τ u + r * y) * y * y) r :=
      ((hH2 _).comp r (hline r)).mul_const y
    have h3 : HasDerivAt (fun r : ℝ => 1 - r) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub 1
    refine ((h3.mul h2).add h1).congr_deriv ?_
    ring
  have hint : IntervalIntegrable
      (fun r : ℝ => y ^ 2 * ((1 - r) * deriv (deriv (H u)) (τ u + r * y))) MeasureTheory.volume
      0 1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.mul ((continuous_const.sub continuous_id).mul
      (hddHu.comp (continuous_const.add (continuous_id.mul continuous_const))))
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [intervalIntegral.integral_const_mul] at key
  unfold tipRemainder
  rw [key]
  simp only [one_mul, zero_mul, add_zero, sub_self, sub_zero, hc]
  ring

/-- The Morse lemma with a parameter, in the form of a chart: near a moving non-degenerate
critical point `τ u` of `H u` there is a jointly smooth positive function `w` with
`H u (τ u + v * w u v) = H u (τ u) + κ * v ^ 2`, where `κ` is the sign of the second
derivative. -/
theorem exists_tipChart {H : ℝ → ℝ → ℝ} (hH : ContDiff ℝ ∞ (Function.uncurry H))
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) {u₀ : ℝ}
    (hcrit : ∀ᶠ u in 𝓝 u₀, deriv (H u) (τ u) = 0)
    (hnd : deriv (deriv (H u₀)) (τ u₀) ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (κ : ℝ) (w : ℝ → ℝ → ℝ) (ε δ : ℝ), (κ = 1 ∨ κ = -1) ∧ 0 < ε ∧ 0 < δ ∧
      ContDiff ℝ ∞ (Function.uncurry w) ∧
      ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), ∀ v ∈ Ioo (-δ) δ,
        0 < w u v ∧ |v * w u v| < ρ ∧ H u (τ u + v * w u v) = H u (τ u) + κ * v ^ 2 := by
  set g : ℝ → ℝ → ℝ := tipRemainder H τ with hg
  have hgs : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2 := contDiff_tipRemainder hH hτ
  have hg0 : g u₀ 0 ≠ 0 := by
    rw [hg, tipRemainder_zero]
    exact div_ne_zero hnd two_ne_zero
  -- the sign of the second derivative
  obtain ⟨κ, hκ, hκg⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ 0 < κ * g u₀ 0 := by
    rcases lt_or_gt_of_ne hg0 with h | h
    · exact ⟨-1, Or.inr rfl, mul_pos_of_neg_of_neg (by norm_num) h⟩
    · exact ⟨1, Or.inl rfl, mul_pos zero_lt_one h⟩
  have hκ2 : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  set a : ℝ := κ * g u₀ 0 with ha
  set w₀ : ℝ := (Real.sqrt a)⁻¹ with hw₀
  have hw₀pos : 0 < w₀ := inv_pos.mpr (Real.sqrt_pos.mpr hκg)
  have hw₀a : w₀ ^ 2 * a = 1 := by
    rw [hw₀, inv_pow, Real.sq_sqrt hκg.le]
    exact inv_mul_cancel₀ hκg.ne'
  -- the equation of the chart
  set Φ : (ℝ × ℝ) × ℝ → ℝ := fun q => κ * q.2 ^ 2 * g q.1.1 (q.1.2 * q.2) - 1 with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := by
    have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2 * q.2) :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)
    exact ((contDiff_const.mul (contDiff_snd.pow 2)).mul (hgs.comp h1)).sub contDiff_const
  have hΦ0 : Φ ((u₀, 0), w₀) = 0 := by
    simp only [hΦ, zero_mul]
    linear_combination hw₀a
  have hΦd : deriv (fun y => Φ ((u₀, 0), y)) w₀ ≠ 0 := by
    have h1 : HasDerivAt (fun y : ℝ => Φ ((u₀, 0), y)) (2 * w₀ * a) w₀ := by
      have h2 : HasDerivAt (fun y : ℝ => a * y ^ 2 - 1) (a * (2 * w₀)) w₀ := by
        simpa using (((hasDerivAt_id w₀).pow 2).const_mul a).sub_const 1
      refine (h2.congr_deriv (mul_comm _ _)).congr_of_eventuallyEq
          (Eventually.of_forall fun y => ?_)
      simp only [hΦ, zero_mul, ha]
      ring
    rw [h1.deriv]
    exact (mul_pos (mul_pos two_pos hw₀pos) hκg).ne'
  obtain ⟨ψ, ε', δ', hε', hδ', hδ'le, hψ, -, hψz⟩ :=
    exists_contDiff_implicit hΦs hΦ0 hΦd (half_pos hw₀pos)
  obtain ⟨ε₁, hε₁, hcrit'⟩ := Metric.eventually_nhds_iff.mp hcrit
  refine ⟨κ, fun u v => ψ (u, v), min ε' ε₁, min ε' (ρ / (2 * w₀)), hκ, lt_min hε' hε₁,
    lt_min hε' (div_pos hρ (mul_pos two_pos hw₀pos)), hψ, ?_⟩
  intro u hu v hv
  have hu1 : |u - u₀| < min ε' ε₁ := abs_lt.mpr
      ⟨lt_sub_iff_add_lt'.2 hu.1, sub_lt_iff_lt_add'.2 hu.2⟩
  have hv1 : |v| < min ε' (ρ / (2 * w₀)) := abs_lt.mpr ⟨hv.1, hv.2⟩
  have hdist : dist (u, v) (u₀, (0 : ℝ)) < ε' := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (hu1.trans_le (min_le_left _ _)) (hv1.trans_le (min_le_left _ _))
  obtain ⟨hclose, hzero, -⟩ := hψz (u, v) hdist
  have hc : deriv (H u) (τ u) = 0 :=
    hcrit' (by rw [Real.dist_eq]; exact hu1.trans_le (min_le_right _ _))
  have hlo : w₀ / 2 < ψ (u, v) := by linarith [(abs_lt.mp hclose).1]
  have hhi : ψ (u, v) < 3 * w₀ / 2 := by linarith [(abs_lt.mp hclose).2]
  have hpos : 0 < ψ (u, v) := hδ'.trans_le (hδ'le.trans hlo.le)
  refine ⟨hpos, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hpos]
    have hv2 : |v| < ρ / (2 * w₀) := hv1.trans_le (min_le_right _ _)
    have h1 : |v| * ψ (u, v) ≤ |v| * (3 * w₀ / 2) :=
      mul_le_mul_of_nonneg_left hhi.le (abs_nonneg v)
    have h2 : |v| * (3 * w₀ / 2) < ρ / (2 * w₀) * (3 * w₀ / 2) :=
      mul_lt_mul_of_pos_right hv2 (by linarith)
    have h3 : ρ / (2 * w₀) * (3 * w₀ / 2) = 3 / 4 * ρ := by
      field_simp
      ring
    linarith
  · have hz : κ * ψ (u, v) ^ 2 * g u (v * ψ (u, v)) = 1 := by
      have := hzero
      simp only [hΦ] at this
      exact sub_eq_zero.1 hzero
    rw [add_sq_mul_tipRemainder hH hc]
    have : (v * ψ (u, v)) ^ 2 * g u (v * ψ (u, v)) = κ * v ^ 2 := by
      linear_combination (κ * v ^ 2) * hz - (v * ψ (u, v)) ^ 2 * g u (v * ψ (u, v)) * hκ2
    rw [← hg, this]

end ParametricMorse
