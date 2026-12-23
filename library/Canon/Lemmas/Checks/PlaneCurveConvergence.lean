import Canon.Lemmas.PlaneCurve.Branches.Series

/-!
# Convergence of power series in two variables

A formal power series in two variables satisfies the bound on its coefficients that defines the
convergent ones exactly when its sum exists at all points near the origin.

## Main results

* `Checks.isConvergent_iff_eventually_summable`.
-/

open Filter Topology MvPowerSeries

namespace Checks

/-- **A series is convergent exactly when it converges on a neighbourhood of the origin.** -/
theorem isConvergent_iff_eventually_summable (f : MvPowerSeries (Fin 2) ℂ) :
    PlaneCurve.IsConvergent f ↔
      ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), Summable fun d : Fin 2 →₀ ℕ => coeff d f * p.1 ^ d 0 * p.2 ^ d 1 := by
  constructor
  · rintro ⟨r, hr, C, hC⟩
    let e : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) :=
      { toFun := fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2
        invFun := fun d => (d 0, d 1)
        left_inv := fun p => by simp
        right_inv := fun d => Finsupp.ext fun i => by fin_cases i <;> simp }
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) (half_pos hr)] with p hp
    have hp' := mem_ball_zero_iff.1 hp
    refine e.summable_iff.1 ((PlaneCurve.summable_geometric_prod C).of_norm_bounded fun q => ?_)
    have h := PlaneCurve.norm_term_le (c := fun q => coeff (e q) f) hr.le
      (fun q => by simpa [e] using hC (e q)) ((norm_fst_le p).trans hp'.le)
      ((norm_snd_le p).trans hp'.le) q
    simpa [e] using h
  · intro h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
    have hmem : (((ε / 2 : ℝ) : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ × ℂ) ε := by
      rw [mem_ball_zero_iff, Prod.norm_mk, max_self, Complex.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
    obtain ⟨C, hC⟩ := (hball _ hmem).norm.tendsto_cofinite_zero.bddAbove_range_of_cofinite
    refine ⟨ε / 2, half_pos hε, C, fun d => ?_⟩
    have hd : ‖coeff d f * ((ε / 2 : ℝ) : ℂ) ^ d 0 * ((ε / 2 : ℝ) : ℂ) ^ d 1‖ ≤ C := hC ⟨d, rfl⟩
    rwa [mul_assoc, ← pow_add, norm_mul, norm_pow, Complex.norm_of_nonneg (half_pos hε).le] at hd

end Checks
