/-
Connected fillings of a surface joined by single surgeries.
-/
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Bridge.Proofs.Bordism.SurgeryGluing
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.SingleSurgery
import Canon.DGGPR.Proofs.StateSpace.UpperBound.SurgeryEquiv
import Canon.DGGPR.Proofs.StateSpace.UpperBound.SurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedConnected

/-!
# Connected fillings joined by single surgeries

Any two connected fillings of a non-empty surface are joined by a surgery along finitely many
tubes.  Done one tube at a time, it passes through connected fillings of the same surface, so a
property of connected fillings that equivalences and surgeries along one tube keep, and that one
connected filling has, holds for all of them.

## Main results

* `BordismB.induction_surgery`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace BordismB

/-- A bordism is connected when it is so in the other part of the library. -/
theorem connectedSpace_of_toOther {S T : ClosedOrientedManifold 2} (W : BordismB S T)
    [ConnectedSpace W.toOther.carrier] : ConnectedSpace W.carrier :=
  W.toOtherDiffeomorph.symm.surjective.connectedSpace W.toOtherDiffeomorph.symm.continuous

/-- A connected bordism is connected in the other part of the library. -/
theorem connectedSpace_toOther {S T : ClosedOrientedManifold 2} (W : BordismB S T)
    [ConnectedSpace W.carrier] : ConnectedSpace W.toOther.carrier :=
  W.toOtherDiffeomorph.surjective.connectedSpace W.toOtherDiffeomorph.continuous

/-- **Connected fillings are joined by single surgeries.** -/
theorem induction_surgery {S : ClosedOrientedManifold 2} [Nonempty S.carrier]
    {P : BordismB (ClosedOrientedManifold.empty 2) S → Prop}
    (H W : BordismB (ClosedOrientedManifold.empty 2) S) [ConnectedSpace H.carrier]
    [ConnectedSpace W.carrier]
    (hequiv : ∀ (V V' : BordismB (ClosedOrientedManifold.empty 2) S)
      (ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier), ConnectedSpace V.carrier →
      ConnectedSpace V'.carrier → CGP.IsBordismEquiv V V' ψ → P V → P V')
    (hstep : ∀ (V V' : BordismB (ClosedOrientedManifold.empty 2) S)
      (τ : Fin 1 → Circle × ℂ → V.toOther.carrier) (σ : Fin 1 → Circle × ℂ → V'.toOther.carrier)
      (f : V.toOther.carrier → V'.toOther.carrier), ConnectedSpace V.carrier →
      ConnectedSpace V'.carrier → V.toOther.IsSurgeryAlong V'.toOther τ σ f → P V → P V')
    (hH : P H) : P W := by
  have := H.connectedSpace_toOther
  have := W.connectedSpace_toOther
  have : Nonempty S.toOther.carrier := ‹Nonempty S.carrier›
  obtain ⟨n, τ, σ, f, h⟩ :=
    Canon.Bordism.exists_isSurgeryAlong_of_connected (S := S.toOther) H.toOther W.toOther
  induction n generalizing W with
  | zero =>
    obtain ⟨ψ, hψ⟩ := exists_isBordismEquiv_of_surgery h
    exact hequiv H W ψ ‹_› ‹_› hψ hH
  | succ n ih =>
    have hl : Canon.IsFramedLinkTubes H.toOther.orientation fun i : Fin n => τ i.castSucc :=
      ⟨fun i => h.gluing.link.tube _, fun i j hij =>
        h.gluing.link.disjoint ((Fin.castSucc_injective n).ne hij), inferInstance⟩
    obtain ⟨δ, hδ, hex⟩ := H.toOther.exists_isSurgeryAlong hl fun i => h.range_subset _
    obtain ⟨V₀, σ₀, f₀, h₀, -⟩ := hex δ ⟨hδ, le_rfl⟩
    let V : BordismB (ClosedOrientedManifold.empty 2) S := ofOther (S := .empty 2) (T := S) V₀
    have h₁ : H.toOther.IsSurgeryAlong V.toOther (fun i : Fin n => τ i.castSucc)
        (fun i => roundTrip V₀ ∘ σ₀ i) (roundTrip V₀ ∘ f₀) :=
      h₀.map (Diffeomorph.refl _ _ _) (roundTrip V₀)
        (fun p => Canon.preservesOrientationAt_id p) (isOrientationPreserving_roundTrip V₀)
        (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
        (fun _ => Eventually.of_forall fun _ => roundTrip_inCollar V₀ _)
        (fun _ => Eventually.of_forall fun _ => roundTrip_outCollar V₀ _)
    have : ConnectedSpace V.toOther.carrier := h₁.gluing.connectedSpace
    have := V.connectedSpace_of_toOther
    obtain ⟨φ, hφ⟩ := h₁.exists_last h
    exact hstep V W _ _ φ ‹_› ‹_› hφ (ih V ‹_› _ _ _ h₁)

end BordismB
