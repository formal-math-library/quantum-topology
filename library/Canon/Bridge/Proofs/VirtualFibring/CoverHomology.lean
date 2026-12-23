import Canon.Bridge.Proofs.Manifold3.PiTwo
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Fillers
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# Low-degree cycles of the universal cover of an irreducible 3-manifold

The sphere theorem gives trivial second homotopy of a compact orientable irreducible 3-manifold,
so in its simply connected covering spaces the singular one- and two-cycles bound.

## Main results

* `Manifold3.IsIrreducible.exists_boundary_eq_cover`
* `Manifold3.IsIrreducible.exists_simplyConnected_covering_acyclic`
-/

open scoped Manifold ContDiff Topology

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The one- and two-cycles of a simply connected covering space of a compact orientable
irreducible 3-manifold bound. -/
theorem IsIrreducible.exists_boundary_eq_cover (hirr : IsIrreducible M)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) {E : Type} [TopologicalSpace E]
    [SimplyConnectedSpace E] {p : E → M} (hp : IsCoveringMap p) :
    (∀ z, Canon.singularBoundary E 0 z = 0 → ∃ w, Canon.singularBoundary E 1 w = z) ∧
      ∀ z, Canon.singularBoundary E 1 z = 0 → ∃ w, Canon.singularBoundary E 2 w = z :=
  let ⟨e⟩ : Nonempty E := inferInstance
  NormalSurfaces.Haken.exists_boundary_eq_of_piTwo (hirr.subsingleton_piTwo_cover hor hp e)

/-- A compact connected orientable irreducible 3-manifold has a simply connected covering in which
the singular cycles of degrees one and two bound. -/
theorem IsIrreducible.exists_simplyConnected_covering_acyclic [ConnectedSpace M]
    (hirr : IsIrreducible M) (hor : Manifold.IsOrientableB (𝓡∂ 3) M) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → M), IsCoveringMap p ∧ Function.Surjective p ∧
      SimplyConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
      (∀ z, Canon.singularBoundary E 0 z = 0 → ∃ w, Canon.singularBoundary E 1 w = z) ∧
      ∀ z, Canon.singularBoundary E 1 z = 0 → ∃ w, Canon.singularBoundary E 2 w = z := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p, hp, hs, hsc, hlpc⟩ := Canon.exists_simplyConnected_covering
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M))
  exact ⟨E, inferInstance, p, hp, hs, hsc, hlpc, hirr.exists_boundary_eq_cover hor hp⟩

end Manifold3
