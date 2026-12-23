/-
The Chern–Simons partition function of the 3-sphere as an eigenvalue integral.
-/
import Canon.ChernSimons.UnitaryMatrixModel
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The 3-sphere matrix model

The sinh-Gaussian integral, the Stieltjes–Wigert ensemble and the `U(N)` partition function of the
3-sphere.
-/

open MeasureTheory
open scoped Real

namespace ChernSimons

/-- For `N ≥ 1` and a level `k ≥ 0`, with `I_N(g) = (2π)^N Z_sinh` and `W_N(g) = (2πg)^(N/2) Z_sw`
the integrals for Lebesgue measure and the unnormalised weight: both converge absolutely for
`0 < Re g` and satisfy `I_N(g) = exp (-N³ g / 2) W_N(g)`; `I_N` is holomorphic there and has
exactly one holomorphic extension to `ℂ ∖ (-∞, 0]`; its value at `g_s = 2πi / (k + N)` gives the
partition function of the 3-sphere in the canonical framing, the entry `S₀₀`:
`S₀₀ = exp (-g_s N (N² - 1) / 12) I_N(g_s) / (N! (2π)^N exp (iπN²/4))`.

Catalogue: qt-thm-w-u-n-chernsimons-partition-function-of-s-3-as-a-s
First proved or stated (we believe): Mariño (2002), Chern-Simons theory, matrix integrals, and perturbative three-manifold invariants (sinh integral); Tierz (2002), Soft matrix models and Chern-Simons partition functions (Stieltjes–Wigert form). -/
theorem unitaryPartitionFunctionS3_eq_sinhGaussianIntegral (N k : ℕ) (hN : 1 ≤ N) :
    (∀ g : ℂ, 0 < g.re →
      Integrable (fun β : Fin N → ℝ => sinhGaussianIntegrand g β) ∧
      IntegrableOn (fun x : Fin N → ℝ => stieltjesWigertIntegrand g x)
        (Set.univ.pi fun _ : Fin N => Set.Ioi (0 : ℝ)) ∧
      (2 * π : ℂ) ^ N * sinhGaussianIntegral N g =
        Complex.exp (-(N : ℂ) ^ 3 * g / 2) *
          (((2 * π * g) ^ (1 / 2 : ℂ)) ^ N * stieltjesWigertPartitionFunction N g)) ∧
    DifferentiableOn ℂ (fun g => (2 * π : ℂ) ^ N * sinhGaussianIntegral N g)
      {g : ℂ | 0 < g.re} ∧
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F Complex.slitPlane ∧
      Set.EqOn F (fun g => (2 * π : ℂ) ^ N * sinhGaussianIntegral N g) {g : ℂ | 0 < g.re} ∧
      (∀ G : ℂ → ℂ, DifferentiableOn ℂ G Complex.slitPlane →
        Set.EqOn G (fun g => (2 * π : ℂ) ^ N * sinhGaussianIntegral N g) {g : ℂ | 0 < g.re} →
        Set.EqOn G F Complex.slitPlane) ∧
      (unitaryVacuumEntry N k : ℂ) =
        Complex.exp (-(2 * π * Complex.I / (k + N : ℂ)) * (N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12) *
          F (2 * π * Complex.I / (k + N : ℂ)) /
          ((N.factorial : ℂ) * (2 * π : ℂ) ^ N *
            Complex.exp (Complex.I * π * (N : ℂ) ^ 2 / 4)) := sorry

end ChernSimons
