/-
Haken manifolds have no spherical boundary components: proof.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.HakenBoundary
import Canon.Export.Waldhausen.HakenBoundarySpheres.Statements

/-!
# Boundary components of Haken manifolds
-/

open Metric

namespace Export

/-- No boundary component of a Haken manifold is a 2-sphere.

Route: as in `Canon.IsHaken.isEmpty_connectedComponent_homeomorph_sphere` of the older part of the library,
with two departures, as its Haken manifolds also ask boundary incompressibility and a connected
surface: that a ball has no incompressible surface is redone for a surface with several
components (`Export.isEmpty_homeomorph_closedBall_of_isTopologicalHaken`, by the loop theorem,
`Canon.isLoopIncompressible_iff_isPi1Injective_proved`, and `Canon.isBoundaryParallel_of_disc`),
and the side model is taken without orientation (`KneserMilnor.exists_compactSideModel`); an
irreducible manifold with a boundary sphere is a ball by
`Canon.IsIrreducible.isEmpty_boundaryComponent_homeomorph_sphere`. -/
theorem isEmpty_connectedComponent_homeomorph_sphere_proved {M : Type} [TopologicalSpace M]
    (hM : Manifold3.IsTopologicalHaken M) (a : TopManifold.boundary 3 M) :
    IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isEmpty_boundaryComponent_homeomorph_sphere hM a

end Export
