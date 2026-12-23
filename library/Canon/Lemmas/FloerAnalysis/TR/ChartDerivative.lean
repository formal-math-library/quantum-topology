/-
The derivative of the equation in a chart along a family of conjugate paths.
-/
import Canon.Lemmas.FloerAnalysis.TR.Augmented
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# The derivative in the parameter

In a chart family `Φ` the expression of the equation at a section `ξ`, for a family of paths with
derivative `Σ a_i [Y_i, J]` at `0`, has the derivative `Σ a_i chartPerturbation Φ J (Y i)`.

## Main results

* `FloerAnalysis.TR.hasDerivAt_jetExpr_conjugate`: the derivative at a point of the strip.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open HeegaardFloer.PathCoefficients (coefficients coefficients_self)
open FloerAnalysis.GLUB (fibreDeriv flatPath flatDeriv)

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {ι : Type*} [Fintype ι]

/-- At a point of the strip the derivative along `a` of the expression of the equation, for a
family of paths whose coefficients have the derivative `Σ a_i [Y_i, J]`, is the combination of the
perturbation terms. -/
theorem hasDerivAt_jetExpr_conjugate {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {Y : ι → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {Jt : (ι → ℝ) → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {a : ι → ℝ}
    {u : ℝ × ℝ → X} {ξ : ℝ × ℝ → Fin d → ℂ} {x : ℝ × ℝ}
    (hder : HasDerivAt (fun r : ℝ => coefficients (Jt (r • a)) (u x)
        (x.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u x) (u x)))
      (∑ i, a i • ((coefficients (Y i) (u x) (x.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u x) (u x))).comp
          (coefficients J (u x) (x.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u x) (u x))) -
        (coefficients J (u x) (x.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u x) (u x))).comp
          (coefficients (Y i) (u x) (x.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u x) (u x))))) 0)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (x, ξ x))
    (hξ : DifferentiableAt ℝ ξ x) (hu : ∀ᶠ q in 𝓝 x, Φ (q, ξ q) = u q) :
    HasDerivAt
      (fun r : ℝ => jetExpr (chartLead Φ Jt) (chartZero Φ Jt) x
        (r • a, (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1))))
      (∑ i, a i • chartPerturbation Φ J (Y i) u ξ x) 0 := by
  set q : (ℝ × ℝ) × (Fin d → ℂ) := (x, ξ x) with hq
  set V : Fin d → ℂ := flatDeriv u x (0, 1) with hV
  have hux : Φ q = u x := hu.self_of_nhds
  have hsec : GLUB.baseDeriv Φ q (0, 1) + fibreDeriv Φ q (fderiv ℝ ξ x (0, 1)) = V := by
    rw [← GLUB.mfderiv_chart_section hΦ hξ, hV, flatDeriv, flatDeriv,
      Filter.EventuallyEq.mfderiv_eq (show (fun q => Φ (q, ξ q)) =ᶠ[𝓝 x] u from hu)]
  have hflat : ∀ A : HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      coefficients A (u x) (x.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u x) (u x)) =
        flatPath A x.1 (Φ q) := fun A => by
    refine (coefficients_self (X := X) A x.1 (u x)).trans ?_
    rw [hux]
    rfl
  simp only [hflat] at hder
  have hexp : ∀ c : ι → ℝ, jetExpr (chartLead Φ Jt) (chartZero Φ Jt) x
      (c, (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1))) =
      fderiv ℝ ξ x (1, 0) + (fibreDeriv Φ q).inverse (GLUB.baseDeriv Φ q (1, 0)) +
        (fibreDeriv Φ q).inverse (flatPath (Jt c) x.1 (Φ q) V) := fun c => by
    simp only [jetExpr, chartLead, chartZero, GLUB.chartA, GLUB.chartB,
      ContinuousLinearMap.comp_apply, ← hsec, map_add]
    abel
  simp only [hexp]
  refine (((fibreDeriv Φ q).inverse.hasFDerivAt.comp_hasDerivAt 0
    (hder.clm_apply (hasDerivAt_const (0 : ℝ) V))).const_add _).congr_deriv ?_
  simp only [chartPerturbation, ← hux, ← hV, map_zero, add_zero,
    sum_apply, smul_apply, map_sum, map_smul, sub_apply,
    ContinuousLinearMap.comp_apply]
  rfl

end FloerAnalysis.TR
