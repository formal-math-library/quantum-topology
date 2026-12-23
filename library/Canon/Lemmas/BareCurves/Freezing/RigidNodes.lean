/-
Curves with a node that are rigid among the curves with a node.
-/
import Canon.Lemmas.BareCurves.Freezing.Peaks
import Canon.Lemmas.BareCurves.Position

/-!
# Rigid nodes

A path of almost complex structures, which may depend on the curve, has isolated curves with a node
if its linearised equation has no solution that keeps the node, for any change of the time.

## Main definition

* `BareCurves.IsNodeRigidFor`: rigid nodes for structures that depend on the time and the curve.
-/

open Manifold Set SkeinCount
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Rigid nodes** for structures `J'` whose parameter depends on the time and the curve, near `e`,
with the derivative `B`: if a solution of the linearised equation keeps the node, then the time does
not change, and the solution is tangent to the curve. -/
def IsNodeRigidFor (i : M → X) (J' : P → EndoField E X) (e : P) (u : S → X)
    (B : ℝ → (S → E) → P) : Prop :=
  ∀ ξ ∈ bundleSections i u fun _ => .id ℝ E, ∀ τ : ℝ, ¬ IsMovingNode i u ξ →
    (∀ p b, sheetEquation (fun e _ => J' e) e u (B τ ξ) ξ p b ∈
      range (curveDeriv (E := E) u p)) → τ = 0 ∧ ∀ p, ξ p ∈ range (curveDeriv (E := E) u p)

end BareCurves
