/-
Transversality for holomorphic strips of families of almost complex structures over the strip.
-/
import Canon.FloerAnalysis.Continuation
import Canon.HeegaardFloer.Holomorphic.StripOperator

/-!
# Transversality over the strip

When the almost complex structure depends on both coordinates of the strip, the equation of the
strips is linearised with the structure of each point of the strip, and the moduli spaces are cut
out transversally when these linear operators are onto.

## Main definitions

* `FloerAnalysis.IsTransverseStripFamily K Tα Tβ`: all moduli spaces of time-dependent strips
  between intersection points are smoothly cut out.
-/

open scoped Manifold ContDiff

open HeegaardFloer Set

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The Cauchy–Riemann operator of a representative for a family over the strip: at the point
`(s, t)` the structure `K_{s,t}` is the coefficient of `∂/∂t`. -/
def familyOperator (r : StripRep d X)
    (K : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (ξ : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) : Fin d → ℂ :=
  r.operator (fun s => K s p.2) ξ p

/-- In the interior of the strip the operator of the representative is the derivative at its map
of the equation `∂u/∂s + K_{s,t} ∂u/∂t = 0`, in the chart at each point. -/
def IsFamilyLinearization (r : StripRep d X)
    (K : ℝ → ℝ → ∀ x : X,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : Prop :=
  ∀ ξ ∈ stripSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    r.frame p (familyOperator r K ξ p) =
      fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (1, 0) +
        (show Fin d → ℂ from K p.1 p.2 (r.map p)
          (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (0, 1))) +
        fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) (fun s => K s p.2) (r.map p) (p.1, z))
            (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p)) (r.frame p (ξ p))
          (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) p (0, 1))

/-- The family `K = K_{s,t}` over the strip *has transversally cut out moduli spaces* between
`Tα` and `Tβ`: at every strip that is holomorphic for `K`, in every class of Whitney disks between
two points of `Tα ∩ Tβ`, the linearised equation is onto, between sections that decay
exponentially with all derivatives.

See more: ozsvath-szabo-holomorphic-disks p.48 ; ozsvath-szabo-holomorphic-disks p.21
Convention: asked of every class, whatever its index, and vacuous where there is no strip, so for a `K` that is no family of almost complex structures; exponentially decaying smooth sections, real on the edges in a frame of the tangent spaces of the tori, replace the weighted Sobolev spaces. -/
def IsTransverseStripFamily [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (K : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (Tα Tβ : Set X) : Prop :=
  ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, ∀ (φ : WhitneyClass Tα Tβ x y),
    ∀ u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y φ,
      ∃ r : StripRep d X, r.IsOver φ ∧ (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧
        IsFamilyLinearization r K ∧ SurjOn (familyOperator r K) (stripSections d) (stripTargets d)

end FloerAnalysis

end
