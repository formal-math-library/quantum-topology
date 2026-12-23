/-
Closed surfaces other than the sphere have nontrivial fundamental group: statement.
-/
import Canon.TopManifold.Closed
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The fundamental group of a closed surface that is not a sphere
-/

open Metric

namespace Export

/-- A compact connected topological 2-manifold without boundary that is not homeomorphic to the
unit sphere of `ℝ³` has nontrivial fundamental group at every base point.

Catalogue: qt-thm-w-export-nontrivial-fundamentalgroup-of-isempty-homeomorph-sphere -/
theorem nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere {X : Type} [TopologicalSpace X]
    [ConnectedSpace X] (hX : TopManifold.IsClosedManifold 2 X)
    (hns : IsEmpty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : X) :
    Nontrivial (FundamentalGroup X x) :=
  sorry

end Export
