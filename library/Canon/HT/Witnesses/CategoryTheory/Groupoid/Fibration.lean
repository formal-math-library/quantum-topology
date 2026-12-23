import Canon.CategoryTheory.Groupoid.Fibration
import Canon.CategoryTheory.Groupoid.Fibration.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

open CategoryTheory Simplicial

namespace HT.Witnesses.CategoryTheory.Groupoid.Fibration

/-- The identity of the free-living isomorphism `J = N(WalkingIso)` (an ∞-category, the nerve of
a category) is an isofibration: it is an inner fibration, and every invertible edge out of a
vertex `x₀` of `J` (for instance the non-degenerate edge `x₀ ⟶ x₁`) lifts to itself.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.15.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
6.2.7.
Catalogue: ht-def-isofibration. -/
theorem idJ : SSet.Isofibration (𝟙 SSet.coherentIso.{0}) :=
  SSet.isofibration_id SSet.coherentIso

end HT.Witnesses.CategoryTheory.Groupoid.Fibration

