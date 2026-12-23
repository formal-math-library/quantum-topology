/-
Admissible diagrams are connected by admissible moves.
-/
import Canon.Bridge.Proofs.Sutured.Moves.RealiseChain
import Canon.Bridge.Proofs.Sutured.Moves.Slides.OneSurface

/-!
# Moves connect admissible diagrams

The chain of isotopies and handleslides between two diagrams on one surface ends at a renumbering
of the second, which is carried to it by the constant isotopy.

## Main results

* `Sutured.Moves.isJoinedTo_of_range_eq`: diagrams on one surface are joined.
* `Sutured.Moves.exists_admissibleMoves`: moves connect admissible diagrams.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open BalancedDiagram

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- Two diagrams with one surface are joined. -/
theorem isJoinedTo_of_range_eq (D D' : BalancedDiagram γ)
    (h : range D'.inclusion = range D.inclusion) : D.IsJoinedTo D' := by
  obtain ⟨D'', hchain, hr, σ, τ, hc⟩ := exists_joined_of_range_eq h
  refine ⟨D'', ?_, fun _ => Diffeomorph.refl (𝓡∂ 3) M ∞, contMDiff_snd, fun _ => rfl,
    fun _ _ _ => rfl, σ, τ, ?_, fun i => ⟨?_, ?_⟩⟩
  · clear hc hr σ τ
    induction hchain with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (hstep.imp id Or.inl)
  · exact hr.symm.trans (image_id _).symm
  · exact (congrArg range (hc i).1).symm.trans (image_id _).symm
  · exact (congrArg range (hc i).2).symm.trans (image_id _).symm

/-- **Moves connect admissible diagrams**: a chain of moves through admissible diagrams and then
a diffeomorphism compatible up to isotopy lead from one to the other. -/
theorem exists_admissibleMoves (D D' : BalancedDiagram γ) (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) :
    ∃ D'' : BalancedDiagram γ, Relation.ReflTransGen IsAdmissibleMove D D'' ∧
      D''.AreDiffeomorphic D' :=
  exists_admissibleMoves_of_oneSurface isJoinedTo_of_range_eq D D' hD hD'

end Sutured.Moves

end
