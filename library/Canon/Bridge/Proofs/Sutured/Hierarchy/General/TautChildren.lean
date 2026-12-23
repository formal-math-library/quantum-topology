/-
Children of step sheets in any three-manifold.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.TautChild

/-!
# The children of a step sheet are taut in any manifold

If every component of the edge of a taut piece has a suture and a step sheet has no coherent leaf,
its children are taut and every component of their edges has a suture again, whatever the manifold
and however many components the edge has.

## Main results

* `Canon.Sutured.Piece.IsStepSheet.isTaut_of_hasEdgeSutures`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {P Q : Piece N} {φ : N → ℂ} {ε : ℝ}

/-- A child of a step sheet without coherent leaf, in a taut piece with sutures on every component
of the edge, is taut with sutures on every component of its edge. -/
theorem IsStepSheet.isTaut_of_hasEdgeSutures (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (hE : P.HasEdgeSutures) (h : P.IsStepSheet φ) (hleaf : P.HasNoCoherentLeaf φ)
    (hc : P.IsChildOfWidth φ ε Q) : Q.IsTaut ∧ Q.HasEdgeSutures := by
  obtain ⟨hm, -, φ₀, δ, o, k, -, -, hφ, -⟩ := id h
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation O
  have hE' : ∀ Q, P.IsChildOfWidth φ ε Q → Q.HasEdgeSutures := fun Q hQ =>
    hQ.hasEdgeSutures hN hφ.isSheet hm hE hleaf
  exact ⟨h.isTaut_of_sphereFree O hP hc fun Q hQ => (hE' Q hQ).sphereFree, hE' Q hc⟩

end Canon.Sutured.Piece

end
