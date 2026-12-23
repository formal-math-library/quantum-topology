/-
Moves of a diagram lift to its free stabilisations.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.BP.AddPair
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.Manifold3.Handlebody
import Mathlib.Logic.Relation

/-!
# Moves lift to free stabilisations

A move of a pointed diagram that respects a finite set of further points lifts to the free
stabilisations at one of these points and at its image: the disc is chosen small enough to miss
the isotopy, the pair of pants or the point of the connected sum, and the two new circles are
carried along.  Since the free stabilisation does not depend on the disc, chains of moves lift to
chains of moves between the free stabilisations in any discs.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

variable {D D' D'' : PointedDiagram} {Z : Set D.Surface} {p : D.Surface} {Z' : Set D'.Surface}
  {p' : D'.Surface} {Z'' : Set D''.Surface} {p'' : D''.Surface}

/-- A biholomorphism preserves orientation. -/
theorem isOrientationPreservingOn_biholomorphism {S S' : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [TopologicalSpace S'] [ChartedSpace ℂ S']
    (e : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') : IsOrientationPreservingOn e univ := fun x _ =>
  det_mfderiv_pos_of_complex (e.contMDiff.mdifferentiable (by simp) x)
    (e.mfderivToContinuousLinearEquiv (by simp) x).injective

end FloerAnalysis.BP
