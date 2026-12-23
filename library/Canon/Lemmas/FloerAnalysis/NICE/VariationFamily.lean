/-
Families of variations of a disc of the product structure.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints

/-!
# Families of variations

To show that a disc `u` for the complex structure of a manifold is regular we use a family `W ζ z`
of variations, holomorphic in the point `ζ` of the open strip and in `z`.  The hypotheses on it
are stated without a chart family along the disc.

## Main definitions

* `FloerAnalysis.NICE.IsVariationFamily Tα Tβ x y u W`: the hypotheses on the family.
-/

open Set Metric Filter Complex
open HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

namespace NICE

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Bookkeeping for this folder: the point of the plane with coordinates `(s, t)`. -/
abbrev planePoint (q : ℝ × ℝ) : ℂ := q.1 + q.2 * I

/-- Bookkeeping for this folder: a family `W` of variations of a disc `u` from `x` to `y`.  It is
holomorphic over the open strip and independent there; near a point of an edge its derivative
extends smoothly, and real vectors there are velocities in the torus of the edge; at the ends its
derivative grows at most like `1 + exp (-π t)`. -/
structure IsVariationFamily (Tα Tβ : Set X) (x y : X) (u : C(closedBall (0 : ℂ) 1, X))
    (W : ℂ → (Fin d → ℂ) → X) : Prop where
  holomorphic : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 →
    ContMDiffAt 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin d → ℂ) ω (fun a => W a.1 a.2) (ζ, 0)
  value : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 → W ζ 0 = stripForm u (ζ.re, ζ.im)
  injective : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 →
    Function.Injective (GLUB.flatDeriv (W ζ) 0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
  edge : ∀ q ∈ strip, q ∉ openStrip → ∃ N ∈ 𝓝[strip] q, ∃ r > 0,
    ∃ Q : ℝ × ℝ → (Fin d → ℂ) → X,
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (fun a => Q a.1 a.2)
        (N ×ˢ ball 0 r) ∧
      (∀ q' ∈ N, Q q' 0 = stripForm u q') ∧
      (∀ q' ∈ N ∩ openStrip,
        (GLUB.flatDeriv (Q q') 0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
          GLUB.flatDeriv (W (planePoint q')) 0) ∧
      ∀ v ∈ realVectors d, ∃ γ : ℝ → X, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) γ 0 ∧
        γ 0 = stripForm u q ∧ (∀ᶠ ε in 𝓝 0, (q.1 = 0 → γ ε ∈ Tβ) ∧ (q.1 = 1 → γ ε ∈ Tα)) ∧
        (GLUB.flatDeriv γ 0 1 : Fin d → ℂ) = GLUB.flatDeriv (Q q) 0 v
  end_top : ∃ R₁ C : ℝ, ∀ q ∈ openStrip, R₁ ≤ q.2 →
    ‖fderiv ℝ (fun z => extChartAt 𝓘(ℝ, Fin d → ℂ) y (W (planePoint q) z)) 0‖ ≤
      C * (1 + Real.exp (-(π * q.2)))
  end_bottom : ∃ R₁ C : ℝ, ∀ q ∈ openStrip, q.2 ≤ R₁ →
    ‖fderiv ℝ (fun z => extChartAt 𝓘(ℝ, Fin d → ℂ) x (W (planePoint q) z)) 0‖ ≤
      C * (1 + Real.exp (-(π * q.2)))

end NICE

end FloerAnalysis
