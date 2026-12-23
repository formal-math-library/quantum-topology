/-
Taut pieces without stages have isolated flows.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.NoChain
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.SphereBase

/-!
# The base of the induction on stages

A taut piece without stages in a closed oriented manifold embeds in the three-sphere with
connected edge, so it has an isolated flow.

## Main results

* `FarFloer.Sutured.TautFlow.hasIsolatedFlow_of_noChain`
-/

noncomputable section

open Set
open Canon Canon.Sutured Canon.Chartwise
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- A taut piece without stages, into which discs retreat from the closed manifold and with
sutures on every component of its edge, has an isolated flow. -/
theorem hasIsolatedFlow_of_noChain (o : Manifold.Orientation (𝓡 3) N) (P : Piece N)
    (hP : P.IsTaut) (hE : P.HasEdgeSutures) (hne : P.side ≠ univ)
    (hr : DiscsRetreat univ P.side) (hno : ∀ n, ¬ P.HasChain n) :
    HasIsolatedFlow o P.height P.sign := by
  obtain ⟨hemb, hc⟩ := embedsInSphereThree_of_noChain o.toOther hP hne hr hno
  refine hasIsolatedFlow_of_embedsInSphereThree o P hP hE hne hemb fun x hx => ?_
  rw [P.isConnected.isPreconnected.connectedComponentIn hx,
    inter_eq_right.2 (show {z | P.height z = 0} ⊆ {z | 0 ≤ P.height z} from fun z hz => hz.ge)]
  exact hc.isPreconnected

end FarFloer.Sutured.TautFlow

end
