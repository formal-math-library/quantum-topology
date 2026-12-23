/-
Haken manifolds have no spherical boundary components: statement.
-/
import Canon.Manifold3.TopologicalHaken

/-!
# Boundary components of Haken manifolds
-/

open Metric

namespace Export

/-- A Haken 3-manifold, that is, a compact connected orientable irreducible one with a properly
embedded two-sided incompressible surface, has no boundary component homeomorphic to the
2-sphere: for each boundary point `a`, the component of `a` in the boundary is not homeomorphic
to the unit sphere of `ℝ³`.

Catalogue: qt-thm-w-export-ishaken-isempty-connectedcomponent-homeomorph-sphere
Convention: a Haken manifold is connected, as is usual; a Haken manifold beside a ball would refute the text otherwise. -/
theorem isEmpty_connectedComponent_homeomorph_sphere {M : Type} [TopologicalSpace M]
    (hM : Manifold3.IsTopologicalHaken M) (a : TopManifold.boundary 3 M) :
    IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  sorry

end Export
