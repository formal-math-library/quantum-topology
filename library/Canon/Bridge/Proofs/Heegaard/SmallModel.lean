/-
A model in the lowest universe of a closed oriented three-manifold.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Other.Proofs.Manifold.Oriented

/-!
# A small model of a closed oriented manifold

A compact manifold with charts in `EuclideanSpace ℝ (Fin n)` is small, so a closed oriented
manifold in any universe is diffeomorphic to a closed oriented manifold of the other part of the library,
which lives in the lowest universe.

## Main results

* `Bridge.exists_closedOrientedManifold_diffeomorph`.
-/

open Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bridge

universe u

/-- A closed oriented manifold in any universe is diffeomorphic to one of the other part of the library. -/
theorem exists_closedOrientedManifold_diffeomorph {n : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (o : Manifold.Orientation (𝓡 n) M) :
    ∃ N : Canon.ClosedOrientedManifold n, Nonempty (N.carrier ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) := by
  have : Small.{0} M :=
    Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin n)) M
  let h : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Shrink.{0} M) :=
    h.isLocalHomeomorph.chartedSpace h.surjective
  have hman : IsManifold (𝓡 n) ∞ (Shrink.{0} M) :=
    isManifold_chartedSpace h.isLocalHomeomorph h.surjective
      (hasContMDiffTransitions_of_injective h.injective)
  have hld : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ h :=
    isLocalDiffeomorph_chartedSpace h.isLocalHomeomorph h.surjective
      (hasContMDiffTransitions_of_injective h.injective)
  obtain ⟨o', -⟩ := (Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (n := ∞) (by simp) o hld h.surjective fun x y hxy =>
      ⟨id, h.injective hxy, Filter.Eventually.of_forall fun _ => rfl,
        mdifferentiableAt_id, o.preservesAt_id x⟩).exists
  have : T2Space (Shrink.{0} M) := h.t2Space
  have : CompactSpace (Shrink.{0} M) := h.compactSpace
  exact ⟨⟨Shrink.{0} M, o'.toOther⟩, ⟨(hld.diffeomorphOfBijective h.bijective).symm⟩⟩

end Bridge

end
