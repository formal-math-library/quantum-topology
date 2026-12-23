/-
A taut balanced sutured manifold is a copy of a side with an isolated flow.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Base
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ClosedPiece
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ComponentPieces
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowUnion
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Induction

/-!
# Isolated flows on taut sutured manifolds

Each component of a taut balanced sutured manifold is a taut piece of a closed oriented manifold
with bounded chains of stages.  Isolated flows climb the hierarchy from the pieces without
stages, so each component has one, and together they are one flow on a copy of the manifold.

## Main results

* `FarFloer.Sutured.TautFlow.hasFlowModelOn_of_isTaut`
* `FarFloer.Sutured.TautFlow.exists_sideCopy_of_isTaut`
-/

noncomputable section

open Set Topology TopologicalSpace Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}

/-- A component of a taut balanced sutured manifold is a copy of a side of a closed oriented
manifold with an isolated flow. -/
theorem hasFlowModelOn_of_isTaut (ht : γ.IsTaut) (hb : γ.IsBalanced) (U : Opens M)
    [CompactSpace U] [ConnectedSpace U] (hU : IsClosed (U : Set M)) : HasFlowModelOn γ U := by
  have hbU := isBalanced_restrictPart hU ht hb
  obtain ⟨N, _, _, _, _, _, _, oN, P, e, hm, hP, hE, hne, hr, hL, ho⟩ :=
    exists_closedPiece hbU (isIrreducible_manifoldInterior_part hU ht)
      fun N _ _ _ _ _ oN P e hm => isTaut_of_isPieceModel_restrictPart hU ht hb oN hm
  exact hasFlowModelOn_of_pieceModel U hU
    ((isConnected_iff_connectedSpace (s := (U : Set M))).2 ‹_›).nonempty hm ho
    (hasIsolatedFlow_of_base hP hE hm.filled_eq hne hr hL
      fun Q hQ hQE _ hQne hQr hQno => hasIsolatedFlow_of_noChain oN Q hQ hQE hQne hQr hQno)

/-- **Taut gives an isolated flow.** A nonempty taut balanced sutured manifold is a copy of a
side of a closed oriented manifold with an isolated flow. -/
theorem exists_sideCopy_of_isTaut [Nonempty M] (ht : γ.IsTaut) (hb : γ.IsBalanced) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ) (e : M → N),
      Canon.Chartwise.IsCompactSide h ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧
        γ.IsSideCopy oN h s e ∧ HasIsolatedFlow oN h s := by
  refine exists_sideCopy_of_components hb.tori_eq_empty fun x => ?_
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  let U : Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  exact hasFlowModelOn_of_isTaut ht hb U isClosed_connectedComponent

end FarFloer.Sutured.TautFlow

end
