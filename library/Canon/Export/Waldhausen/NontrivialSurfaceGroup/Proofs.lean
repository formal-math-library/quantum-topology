/-
Closed surfaces other than the sphere have nontrivial fundamental group: proof.
-/
import Canon.Export.Waldhausen.NontrivialSurfaceGroup.Statements
import Canon.Bridge.Proofs.Export.Waldhausen.BoundarySurface

/-!
# Proof that a closed surface other than the sphere is not simply connected
-/

open Metric

namespace Export

/-- A compact connected topological 2-manifold without boundary that is not homeomorphic to the
sphere has nontrivial fundamental group at every base point.

Route: the classification of closed surfaces, as the citation has it, enters through the lemma
`Canon.nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere` of the older part of the library, which is
translated by `Export.nontrivial_fundamentalGroup_of_closedSurface`; the only departure is that
the surface is first recognised by the homomorphisms from its group to a group of two elements. -/
theorem nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere_proved {X : Type}
    [TopologicalSpace X] [ConnectedSpace X] (hX : TopManifold.IsClosedManifold 2 X)
    (hns : IsEmpty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : X) :
    Nontrivial (FundamentalGroup X x) :=
  nontrivial_fundamentalGroup_of_closedSurface hX hns x

end Export
