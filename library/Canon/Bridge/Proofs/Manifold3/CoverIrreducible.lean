/-
Coverings of irreducible 3-manifolds with boundary are irreducible.
-/
import Canon.Bridge.Proofs.Covering.IrreducibleBallExhausted
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Other.Proofs.Lemmas.Manifold.Aspherical.Hierarchy
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Termination
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel

/-!
# Covers of irreducible manifolds with boundary

A compact orientable irreducible 3-manifold with non-empty boundary is a compact side in an
oriented manifold where spheres bound balls, so it has a hierarchy and its universal cover is
exhausted by balls.  Hence each of its covering spaces is irreducible, in particular the finite
cover to which the proof of hyperbolisation passes.

## Main results

* `Manifold3.isBallExhausted_of_simplyConnected_covering`
* `Manifold3.isIrreducible_cover_of_boundary_nonempty`
-/

open Set Topology
open scoped Manifold

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]

/-- The simply connected covering space of a compact connected orientable irreducible 3-manifold
with non-empty boundary is exhausted by balls. -/
theorem isBallExhausted_of_simplyConnected_covering (hM : TopManifold.IsTopologicalManifold 3 M)
    (hor : Canon.IsOrientableManifold 3 M) (hirr : IsIrreducible M)
    (hbd : (TopManifold.boundary 3 M).Nonempty) {V : Type} [TopologicalSpace V]
    [SimplyConnectedSpace V] {q : V → M} (hq : IsCoveringMap q) (hqs : Function.Surjective q) :
    Canon.IsBallExhausted 3 (univ : Set V) := by
  obtain ⟨P, _, _, _, _, _, _, o, h, hh, hb, hP, hr, hne, e, -⟩ :=
    (hirr.toOther hM).exists_sideModel hor
      (hM.boundary_eq_other ▸ hbd)
  have hcut : ∀ k, Canon.Chartwise.IsStage univ k → Canon.Chartwise.HasSurfaceCut k := fun k hk =>
    have ⟨_, hg, hno⟩ := hk.isCompactSide.exists_circleMap_no_lift_edge o hk.isConnected
      hk.nonempty_edge hk.not_sphere
    hk.hasSurfaceCut_of_circleMap hg hno
  have hball := Canon.Chartwise.hasBallCovers_of_cut_of_chains hcut
    (Canon.Chartwise.not_forall_isStageChain_univ hP) hh hb (subset_univ _) hr hne
  have : ConnectedSpace {x | 0 ≤ h x} := e.surjective.connectedSpace e.continuous
  have hc : IsConnected {x | 0 ≤ h x} := isConnected_iff_connectedSpace.2 ‹_›
  obtain ⟨x, hx⟩ := hc.nonempty
  let k := e.trans (Homeomorph.setCongr ((hc.isPreconnected.subset_connectedComponentIn hx
    subset_rfl).antisymm (connectedComponentIn_subset _ _)))
  exact hball x hx V (k ∘ q)
    (Canon.Chartwise.isUniversalCover_homeomorph_comp ⟨hq, hqs, inferInstance⟩ k)

/-- **Covers of irreducible manifolds.**  Every path-connected covering space of a compact
connected orientable irreducible 3-manifold with non-empty boundary is irreducible. -/
theorem isIrreducible_cover_of_boundary_nonempty [ChartedSpace (EuclideanHalfSpace 3) M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hor : Canon.IsOrientableManifold 3 M)
    (hirr : IsIrreducible M) (hbd : (TopManifold.boundary 3 M).Nonempty)
    {M' : Type*} [TopologicalSpace M'] [PathConnectedSpace M'] {p : M' → M}
    (hp : IsCoveringMap p) : IsIrreducible M' := by
  have := hM.t2Space
  have := IsCoveringMap.t2Space hp
  have := hM.locallyPathConnectedSpace
  have := hM.pathConnectedSpace
  obtain ⟨V, _, q, hq, hqs, _⟩ :=
    hM.semilocallySimplyConnected.exists_isCoveringMap_simplyConnectedSpace
  have := IsCoveringMap.t2Space hq
  have := hq.locallyPathConnectedSpace
  exact isIrreducible_of_isBallExhausted hp hq hqs
    (isBallExhausted_of_simplyConnected_covering hM hor hirr hbd hq hqs)

end Manifold3
