import Canon.Geometry.Manifold.Topological
import Canon.AlgebraicTopology.Manifold.Orientation

open CategoryTheory Limits Opposite Simplicial Topology

universe u v

namespace TopCat

variable (R : Type u) [CommRing R]

abbrev ROrientationWithBoundary (M : TopCat.{u}) (n : ℕ) : Type u :=
  ROrientation R (TopCat.of (Topology.manifoldInterior n M)) n

def IsROrientableWithBoundary (M : TopCat.{u}) (n : ℕ) : Prop :=
  Nonempty (ROrientationWithBoundary R M n)

end TopCat
