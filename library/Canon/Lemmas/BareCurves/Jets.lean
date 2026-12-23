/-
Jets of the solutions of the linearised equation of a curve.
-/
import Canon.Lemmas.BareCurves.CurveCharts

/-!
# Jets

Curves with parameters move freely at finitely many points if all first-order jets that the equation
allows there come from solutions of the linearised equation.

## Main definitions

* `BareCurves.HasJets`: the linearised equation has solutions with all jets at given points.
-/

open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **Jets**: each field along the curve `u` that solves the linearised equation at the points of
`Q` agrees there, to first order, with a solution for a change of the parameters. -/
def HasJets (i : M → X) (J' : P → S → EndoField E X) (e : P) (u : S → X) (Q : Set S) : Prop :=
  ∀ ξ ∈ bundleSections i u fun _ => .id ℝ E, (∀ q ∈ Q, linearisedEquation (J' e q) u ξ q = 0) →
    ∃ c, ∃ ζ ∈ bundleSections i u fun _ => .id ℝ E, (∀ p b, sheetEquation J' e u c ζ p b = 0) ∧
      ∀ q ∈ Q, ζ q = ξ q ∧ alongDeriv u ζ q = alongDeriv u ξ q

end BareCurves
