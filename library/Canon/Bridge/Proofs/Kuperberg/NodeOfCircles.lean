/-
The node of two cut systems whose circles bound discs on the sides of a Heegaard splitting.
-/
import Canon.Bridge.Proofs.Kuperberg.BoundingCircles
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.DefinesManifold

/-!
# The node of two systems of bounding circles

Two cut systems of a surface embedded as a Heegaard surface, whose circles bound discs on the two
sides, embedded or not, are the two systems of a node, and the manifold of the node is homeomorphic
to the split manifold so that surfaces and sides correspond: both sides are cut into balls along
discs on the circles, and so are the sides of the node.

## Main results

* `Canon.CutVertex.exists_node_zeros_of_boundingCircles`, `Canon.CutVertex.exists_node_of_boundingCircles`.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

open Floer.Heegaard

/-- Two maximal cut systems whose images bound discs on the sides of a Heegaard splitting are the
systems of the saddles of a node that is homeomorphic to the split manifold, surfaces and sides
corresponding. -/
theorem CutVertex.exists_node_zeros_of_boundingCircles {g : ℕ} {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] (a b : CutVertex g S.carrier) {T : ClosedOrientedManifold 3}
    {ι : S.carrier → T.carrier} (hι : IsEmbedding ι) {U V : Set T.carrier}
    (h : IsHeegaardSplitting g U V) (hr : range ι = U ∩ V)
    (ha : ∀ i, ∃ (α : Circle → T.carrier) (D : C(closedBall (0 : ℂ) 1, U)), IsEmbedding α ∧
      ι '' (a.curve i).range = range α ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = α u)
    (hb : ∀ i, ∃ (β : Circle → T.carrier) (D : C(closedBall (0 : ℂ) 1, V)), IsEmbedding β ∧
      ι '' (b.curve i).range = range β ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = β u) :
    ∃ (M : ClosedOrientedManifold 3) (N : SplittingNode M)
      (φ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier)
      (e : Fin g ≃ N.flow.zeros 1) (e' : Fin g ≃ N.flow.reverse.zeros 1)
      (Ψ : M.carrier ≃ₜ T.carrier),
      IsOrientationPreserving S.orientation N.middle.surface.orientation φ ∧
      (∀ i, N.middle.comingFrom (e i).1 = φ '' (a.curve i).range) ∧
      (∀ i, N.middle.reverse.comingFrom (e' i).1 = φ '' (b.curve i).range) ∧
      IsHeegaardSplitting g (closure N.middle.lowSide) N.middle.lowSideᶜ ∧
      BoundsDiscSystem (closure N.middle.lowSide)
        (closure N.middle.lowSide ∩ N.middle.lowSideᶜ)
        (fun i => (fun p => N.middle.collar (φ p, 0)) '' (a.curve i).range) ∧
      BoundsDiscSystem N.middle.lowSideᶜ (closure N.middle.lowSide ∩ N.middle.lowSideᶜ)
        (fun i => (fun p => N.middle.collar (φ p, 0)) '' (b.curve i).range) ∧
      (∀ p, Ψ (N.middle.collar (φ p, 0)) = ι p) ∧ Ψ '' closure N.middle.lowSide = U ∧
      Ψ '' N.middle.lowSideᶜ = V := by
  obtain ⟨PU⟩ := a.nonempty_cuttingMap_of_nullhomotopic h.isHandlebody_left
    h.inter_eq_boundary_left hι hr fun i => by
      obtain ⟨α, D, hα, hαr, hD⟩ := ha i
      obtain ⟨f, hf, hfi, hfα⟩ := exists_nullhomotopic_of_disc hα hD
      exact ⟨f, hf, hfi, (hαr.trans (congrArg range (funext hfα)).symm).subset⟩
  obtain ⟨PV⟩ := b.nonempty_cuttingMap_of_nullhomotopic h.isHandlebody_right
    h.inter_eq_boundary_right hι hr fun i => by
      obtain ⟨β, D, hβ, hβr, hD⟩ := hb i
      obtain ⟨f, hf, hfi, hfβ⟩ := exists_nullhomotopic_of_disc hβ hD
      exact ⟨f, hf, hfi, (hβr.trans (congrArg range (funext hfβ)).symm).subset⟩
  obtain ⟨M, N, φ, hφ, rfl, ⟨e, he⟩, ⟨e', he'⟩⟩ := a.exists_splittingNode b
  obtain ⟨B⟩ := N.middle.nonempty_saddleBands
  obtain ⟨B'⟩ := N.middle.reverse.nonempty_saddleBands
  obtain ⟨Ψ, hΨ⟩ := N.middle.exists_homeomorph_of_cutting φ B B' e e'
    (fun i => (he i).symm.trans (B.range_core (e i)).symm)
    (fun i => (he' i).symm.trans (B'.range_core (e' i)).symm) hι h.isClosed_left h.isClosed_right
    h.union_eq_univ hr PU PV
  have hU := N.middle.boundsDiscSystem_sideBelow e
  have hV := N.middle.boundsDiscSystem_sideBelow_reverse e'
  have hh := Bridge.reverse_sideBelow_zero N.middle
  rw [neg_zero] at hh
  rw [Bridge.sideBelow_zero N.middle, hh] at hU hV
  simp only [he, he', image_image] at hU hV ⊢
  exact ⟨M, N, φ, e, e', Ψ, hφ, he, he', N.isHeegaardSplitting_lowSide, hU, hV, hΨ⟩

/-- Two maximal cut systems whose images bound discs on the sides of a Heegaard splitting are the
systems of a node that is homeomorphic to the split manifold, surfaces and sides corresponding. -/
theorem CutVertex.exists_node_of_boundingCircles {g : ℕ} {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] (a b : CutVertex g S.carrier) {T : ClosedOrientedManifold 3}
    {ι : S.carrier → T.carrier} (hι : IsEmbedding ι) {U V : Set T.carrier}
    (h : IsHeegaardSplitting g U V) (hr : range ι = U ∩ V)
    (ha : ∀ i, ∃ (α : Circle → T.carrier) (D : C(closedBall (0 : ℂ) 1, U)), IsEmbedding α ∧
      ι '' (a.curve i).range = range α ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = α u)
    (hb : ∀ i, ∃ (β : Circle → T.carrier) (D : C(closedBall (0 : ℂ) 1, V)), IsEmbedding β ∧
      ι '' (b.curve i).range = range β ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = β u) :
    ∃ (M : ClosedOrientedManifold 3) (N : SplittingNode M)
      (φ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier) (Ψ : M.carrier ≃ₜ T.carrier),
      IsOrientationPreserving S.orientation N.middle.surface.orientation φ ∧
      IsHeegaardSplitting g (closure N.middle.lowSide) N.middle.lowSideᶜ ∧
      BoundsDiscSystem (closure N.middle.lowSide)
        (closure N.middle.lowSide ∩ N.middle.lowSideᶜ)
        (fun i => (fun p => N.middle.collar (φ p, 0)) '' (a.curve i).range) ∧
      BoundsDiscSystem N.middle.lowSideᶜ (closure N.middle.lowSide ∩ N.middle.lowSideᶜ)
        (fun i => (fun p => N.middle.collar (φ p, 0)) '' (b.curve i).range) ∧
      (∀ p, Ψ (N.middle.collar (φ p, 0)) = ι p) ∧ Ψ '' closure N.middle.lowSide = U ∧
      Ψ '' N.middle.lowSideᶜ = V := by
  obtain ⟨M, N, φ, _, _, Ψ, hφ, -, -, hnode⟩ :=
    a.exists_node_zeros_of_boundingCircles b hι h hr ha hb
  exact ⟨M, N, φ, Ψ, hφ, hnode⟩

end Canon

end
