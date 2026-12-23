/-
Sectional curvatures of the warped metric that joins a hyperbolic tube to a cusp.
-/
import Canon.Lemmas.Riemannian.TubeWarp
import Canon.Riemannian.Witnesses

/-!
# Pinching of the tube metric

The metric `dr² + (c F(r))² dμ² + (c H(r))² dλ²` with the warping functions `F = tubeF ρ`,
`H = tubeH ρ` of `Canon/Lemmas/Riemannian/TubeWarp.lean` is hyperbolic for `r ≤ ρ` (a tube around
a geodesic) and for `r ≥ ρ + 1` (a cusp). Every sectional curvature of a warped metric is a convex
combination of `-F''/F`, `-H''/H` and `-F'H'/(FH)`, so the estimates of that file give:

* `Riemannian.Warped.sectionalCurvature_mem_of_convex`: the sectional curvatures of a warped
  metric lie in every convex set containing the three quantities;
* `Riemannian.exists_sectionalCurvature_tube_mem`: for every `ε > 0` all sectional curvatures of
  the tube metric lie in `[-1 - ε, -1 + ε]` on `r > 0`, once `ρ` is large enough.
-/

open scoped ContDiff Topology

namespace Riemannian

section Curvature

/-- The sectional curvatures of a warped metric lie in every convex set that contains the three
quantities `-f''/f`, `-h''/h` and `-f'h'/(fh)` at the point. -/
theorem Warped.sectionalCurvature_mem_of_convex {f h : ℝ → ℝ} {y : E3}
    (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) {K : Set ℝ} (hK : Convex ℝ K)
    (h1 : -deriv (deriv f) (y 0) / f (y 0) ∈ K) (h2 : -deriv (deriv h) (y 0) / h (y 0) ∈ K)
    (h3 : -(deriv f (y 0) * deriv h (y 0)) / (f (y 0) * h (y 0)) ∈ K)
    {u v : E3} (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (warpedMetric f h) y u v ∈ K := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, heq⟩ :=
    Warped.sectionalCurvature_convex (y := y) hf hh hf0 hh0 huv
  rw [heq]
  have hβγ : 0 ≤ β + γ := add_nonneg hβ hγ
  rcases eq_or_lt_of_le hβγ with h0 | hpos
  · have hβ0 : β = 0 := by linarith
    have hγ0 : γ = 0 := by linarith
    have hα1 : α = 1 := by linarith
    rw [hβ0, hγ0, hα1]
    simpa using h1
  · have hin : β / (β + γ) * (-deriv (deriv h) (y 0) / h (y 0))
        + γ / (β + γ) * (-(deriv f (y 0) * deriv h (y 0)) / (f (y 0) * h (y 0))) ∈ K :=
      hK h2 h3 (div_nonneg hβ hβγ) (div_nonneg hγ hβγ) (by
        field_simp)
    have := hK h1 hin hα hβγ (by linarith)
    convert this using 1
    simp only [smul_eq_mul]
    field_simp
    ring

/-- For every `ε > 0`, if the window `[ρ, ρ + 1]` starts far enough, the metric
`dr² + (a F(r))² dμ² + (b H(r))² dλ²` built from the two warping functions `F = tubeF ρ` and
`H = tubeH ρ` has all its sectional curvatures in `[-1 - ε, -1 + ε]` on the half space `r > 0`,
whatever the non-zero constants `a` and `b`. -/
theorem exists_sectionalCurvature_tube_mem_of_ne {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → ∀ y : E3, 0 < y 0 →
      ∀ u v : E3, LinearIndependent ℝ ![u, v] →
        sectionalCurvature (warpedMetric (fun r => a * tubeF ρ r) fun r => b * tubeH ρ r)
          y u v ∈ Set.Icc (-1 - ε) (-1 + ε) := by
  obtain ⟨ρ₀, hρ₀, h⟩ := exists_forall_tube_pinched hε
  refine ⟨ρ₀, hρ₀, fun ρ hρ a b ha hb y hy u v huv => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h ρ hρ (y 0) hy
  have hF := (tubeF_pos (ρ := ρ) hy).ne'
  have hH := (tubeH_pos ρ (y 0)).ne'
  have hdF : deriv (fun r => a * tubeF ρ r) = fun r => a * deriv (tubeF ρ) r :=
    funext fun r => deriv_const_mul_field a
  have hdH : deriv (fun r => b * tubeH ρ r) = fun r => b * deriv (tubeH ρ) r :=
    funext fun r => deriv_const_mul_field b
  have hddF : deriv (fun r => a * deriv (tubeF ρ) r) (y 0) = a * deriv (deriv (tubeF ρ)) (y 0) :=
    deriv_const_mul_field a
  have hddH : deriv (fun r => b * deriv (tubeH ρ) r) (y 0) = b * deriv (deriv (tubeH ρ)) (y 0) :=
    deriv_const_mul_field b
  refine Warped.sectionalCurvature_mem_of_convex
    ((contDiff_const.mul (contDiff_tubeF ρ)).contDiffAt.of_le (by norm_cast))
    ((contDiff_const.mul (contDiff_tubeH ρ)).contDiffAt.of_le (by norm_cast))
    (mul_ne_zero ha hF) (mul_ne_zero hb hH) (convex_Icc _ _) ?_ ?_ ?_ huv
  · rw [hdF, hddF, ← mul_neg, mul_div_mul_left _ _ ha]
    exact h1
  · rw [hdH, hddH, ← mul_neg, mul_div_mul_left _ _ hb]
    exact h2
  · rw [hdF, hdH]
    have e : -(a * deriv (tubeF ρ) (y 0) * (b * deriv (tubeH ρ) (y 0))) /
        (a * tubeF ρ (y 0) * (b * tubeH ρ (y 0))) =
        -(deriv (tubeF ρ) (y 0) * deriv (tubeH ρ) (y 0)) / (tubeF ρ (y 0) * tubeH ρ (y 0)) := by
      field_simp
    rw [e]
    exact h3

/-- Pinching of the tube metric: for every `ε > 0` there is `ρ₀ > 0` such that for `ρ ≥ ρ₀` and
every non-zero constant `c` the metric `dr² + c² F(r)² dμ² + c² H(r)² dλ²`, with `F = tubeF ρ`
and `H = tubeH ρ`, has all its sectional curvatures in `[-1 - ε, -1 + ε]` on the half space
`r > 0`. -/
theorem exists_sectionalCurvature_tube_mem {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ c : ℝ, c ≠ 0 → ∀ y : E3, 0 < y 0 → ∀ u v : E3,
      LinearIndependent ℝ ![u, v] →
      sectionalCurvature (warpedMetric (fun r => c * tubeF ρ r) (fun r => c * tubeH ρ r)) y u v
        ∈ Set.Icc (-1 - ε) (-1 + ε) := by
  obtain ⟨ρ₀, hρ₀, h⟩ := exists_sectionalCurvature_tube_mem_of_ne hε
  exact ⟨ρ₀, hρ₀, fun ρ hρ c hc y hy u v huv => h ρ hρ c c hc hc y hy u v huv⟩

end Curvature

end Riemannian
