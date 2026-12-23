/-
The deck group of a universal covering of a punctured surface has no torsion.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.FlatCover.DeckLift
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Surface.Punctured
import Mathlib.Topology.Homotopy.Lifting

/-!
# Deck groups of punctured surfaces are torsion-free

A punctured surface is homeomorphic to an open part of a standard closed surface, whose
fundamental group is torsion-free, and the group of a simply connected quotient covering is
anti-isomorphic to this group.  So the deck transformation of an essential curve has infinite
order.

* `Surface.IsPuncturedSurface.isMulTorsionFree_deck`.
* `Surface.IsDeckLift.not_isOfFinOrder`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {G X S Sbar : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace S]
  [TopologicalSpace Sbar] [SimplyConnectedSpace X] {p : X → S} {ι : S → Sbar} {g n : ℕ}

/-- A punctured surface is an open part of the standard closed surface of its genus. -/
theorem IsPuncturedSurface.exists_homeomorph_opens (hS : IsPuncturedSurface ι g n) :
    ∃ U : TopologicalSpace.Opens (standard g), Nonempty (S ≃ₜ U) := by
  obtain ⟨h⟩ := hS.1.nonempty_homeomorph_standard
  exact ⟨⟨range (h ∘ ι), (h.isOpenEmbedding.comp hS.2.1).isOpen_range⟩,
    ⟨(h.isOpenEmbedding.comp hS.2.1).toHomeomorph⟩⟩

/-- **The deck group of a punctured surface is torsion-free.** -/
theorem IsPuncturedSurface.isMulTorsionFree_deck (hS : IsPuncturedSurface ι g n)
    (hp : IsQuotientCoveringMap p G) : IsMulTorsionFree G := by
  obtain ⟨U, ⟨e⟩⟩ := hS.exists_homeomorph_opens
  have hq : IsQuotientCoveringMap (e ∘ p) G := hp.homeomorph_comp e
  have : ConnectedSpace U := hq.surjective.connectedSpace hq.continuous
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨htf, -⟩ := Canon.isMulTorsionFree_and_noncommutingPairsFree_of_surface (I := 𝓡 2)
    (by simp) (fun _ => BoundarylessManifold.isInteriorPoint)
    ((standardOrientation g).restrictOpens U).toOther (e (p x₀))
  let E := hq.fundamentalGroupEquiv (x := e (p x₀)) ⟨x₀, rfl⟩
  refine ⟨fun k hk a b hab => ?_⟩
  have : E.symm (MulOpposite.op a) = E.symm (MulOpposite.op b) :=
    pow_left_injective hk (by
      simp only [← map_pow, ← MulOpposite.op_pow]
      exact congrArg (fun y => E.symm (MulOpposite.op y)) hab)
  exact MulOpposite.op_injective (E.symm.injective this)

/-- **The deck transformation of an essential curve has infinite order.** -/
theorem IsDeckLift.not_isOfFinOrder {C : Set S} {L : ℝ → X} {γ : G}
    (h : IsDeckLift G p C L γ) (hp : IsQuotientCoveringMap p G) (hS : IsPuncturedSurface ι g n)
    (hC : IsEssentialCurve C) : ¬ IsOfFinOrder γ := by
  have := hS.isMulTorsionFree_deck hp
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  obtain ⟨U, ⟨e⟩⟩ := hS.exists_homeomorph_opens
  let := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 2))
  exact not_isOfFinOrder_of_isMulTorsionFree (h.ne_one hp hC)

end Surface
