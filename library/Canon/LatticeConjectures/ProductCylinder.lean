/-
Product cylinders over a triangulation.
-/
import Canon.FiniteGauge.Cylinder

/-!
# Product cylinders

* `LatticeConjectures.IsProductCylinder`: a triangulated cylinder that is the product of the
  triangulation with the interval, each prism over a simplex cut into staircases.
-/

namespace LatticeConjectures

open TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- A triangulated cylinder is the **product cylinder** over `T` if it has no vertices but those
of its two ends, the bottom ones first, and its simplices are the sets
`{v₀⁰, …, vᵢ⁰, wⱼ¹, …, w_d¹}` whose vertices span a simplex of `T` and have `v ≤ w` for every
bottom `v` and top `w`: the prism (staircase) triangulation of the product of an ordered
simplicial complex with the interval, as in Eilenberg–Steenrod.

See more: standard textbooks
Convention: bottom vertices are numbered before top ones, and a prism is cut into the simplices that step up once, as for the homotopy invariance of singular homology; only the ordered complex and its ends are fixed, which is all that a state sum sees; inside, any homeomorphism with the product. -/
def IsProductCylinder (Z : T.Cylinder) : Prop :=
  (∀ x, (∃ a, Z.bottom a = x) ∨ ∃ a, Z.top a = x) ∧ (∀ a b, Z.bottom a < Z.top b) ∧
    ∀ s t : Finset (Fin T.numVertices),
      s.map Z.bottom.toEmbedding ∪ t.map Z.top.toEmbedding ∈ Z.toTriangulationB.faces ↔
        s ∪ t ∈ T.faces ∧ ∀ a ∈ s, ∀ b ∈ t, a ≤ b

end LatticeConjectures
