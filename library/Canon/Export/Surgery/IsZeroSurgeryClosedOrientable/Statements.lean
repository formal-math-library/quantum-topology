/-
Zero surgery on a tame knot is a closed connected orientable 3-manifold.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Knot.Peripheral
import Canon.Manifold3.DehnSurgeryAlong
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation

/-!
# Zero surgery on a knot
-/

open Metric

namespace Export

/-- Let `K` be a tame knot in the 3-sphere with a tubular neighbourhood `ν`, framed so that the
curve `u ↦ ν (u, 1)` on the boundary torus is a Seifert longitude: null-homologous in the
complement of `K`.  Let `W` be the result of removing the open tube and gluing back a solid torus
with its meridian on that longitude, and let `N` be a space homeomorphic to `W`.  Then `N` is a
closed (compact, with empty boundary), connected, orientable topological 3-manifold.

Catalogue: qt-thm-w-export-iszerosurgery-closedorientable
Convention: tame means having a tubular neighbourhood; null-homologous means that the map on first integral singular homology induced by the curve is zero; orientable means that some `TopManifold.Orientation` exists. -/
theorem isZeroSurgery_closedOrientable (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : Knot.IsTube K ν)
    (hlong : (AlgebraicTopology.singularHomologyB ℤ 1).map (TopCat.ofHom
      (hν.boundaryTorus.comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1)))) =
        0)
    (W : Type) [TopologicalSpace W] (hW : Manifold3.IsDehnSurgeryAlong ν 0 1 W)
    (N : Type) [TopologicalSpace N] (h : Nonempty (N ≃ₜ W)) :
    TopManifold.IsClosedManifold 3 N ∧ ConnectedSpace N ∧
      Nonempty (TopManifold.Orientation 3 N) :=
  sorry

end Export
