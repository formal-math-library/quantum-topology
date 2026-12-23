/-
Additivity of the genus of knots under connected sum: statement.
-/
import Canon.Knot.Seifert
import Canon.Knot.SphereConnectedSum

/-!
# The genus of a connected sum

The genus of a connected sum of two knots of the 3-sphere is the sum of their genera.
-/

open scoped Manifold
open Metric

namespace Knot

/-- **Additivity of the genus**.  If the knot `K` of the 3-sphere is a connected sum of the knots
`K₁` and `K₂` of the 3-sphere, then the genus of `K` is the sum of the genera of `K₁` and `K₂`.
Here the genus of a knot is the least genus of its Seifert surfaces in the 3-sphere.

Catalogue: qt-thm-additivity-of-knot-genus-under-connected-sum
First proved or stated (we believe): Schubert (1949), Die eindeutige Zerlegbarkeit eines Knotens in Primknoten. -/
theorem genus_eq_add_of_isSphereConnectedSum
    (K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsSphereConnectedSum K₁ K₂ K) :
    genus K = genus K₁ + genus K₂ :=
  sorry

end Knot
