/-
The annulus triangulated by the prism over the boundary of a triangle.
-/
import Canon.Lemmas.EulerStructure.SphereCanonical
import Canon.Lemmas.EulerStructure.TriangulatedCircleChain
import Canon.Lemmas.Triangulation.PrismTriangulation

/-!
# The triangulated annulus

* `AbstractSimplicialComplex.hollowTriangleAnnulus`: the triangulation of the annulus, with six
  vertices, twelve edges and six triangles.
* `AbstractSimplicialComplex.signedCellSum_one_hollowTriangleAnnulus`: its Euler characteristic.
-/

open Set
open scoped Manifold

noncomputable section

namespace AbstractSimplicialComplex

open TriangulationB

/-- The annulus `ℝ / ℤ × [0, 1]` triangulated by the prism over the boundary of a triangle: the
three squares over the edges of the triangle are cut along diagonals. -/
abbrev hollowTriangleAnnulus : TriangulationB (Manifold.FlatTorus 1 × unitInterval) :=
  TriangulationB.ofHomeomorph hollowTriangleCircle.prismComplex
    (hollowTriangleCircle.prismHomeomorph.trans
      (hollowTriangleHomeomorph.prodCongr (Homeomorph.refl unitInterval)))

/-- The CW structure of the triangulated annulus. -/
@[reducible] def hollowTriangleAnnulusCW :
    Topology.CWComplex (univ : Set (Manifold.FlatTorus 1 × unitInterval)) :=
  hollowTriangleAnnulus.cwComplex

attribute [local instance] hollowTriangleAnnulusCW

/-- The CW structure of the triangulated annulus is finite. -/
theorem finite_hollowTriangleAnnulusCW :
    Topology.RelCWComplex.Finite (univ : Set (Manifold.FlatTorus 1 × unitInterval)) :=
  hollowTriangleAnnulus.finite_cwComplex

/-- Membership in the prism over the boundary of a triangle is decidable. -/
instance decidablePredMemHollowTrianglePrism :
    DecidablePred (· ∈ hollowTriangleCircle.prismComplex.faces) := fun s =>
  inferInstanceAs (Decidable (((s.image (prismProj 3)).Nonempty ∧
    s.image (prismProj 3) ≠ Finset.univ) ∧ ∀ a b : Fin 3, Fin.natAdd 3 a ∈ s →
      Fin.castAdd 3 b ∈ s → b ≤ a))

set_option maxRecDepth 100000 in
/-- The triangulation of the annulus has as many simplices of even as of odd dimension: six
vertices and six triangles, twelve edges. -/
theorem signedCellSum_one_hollowTriangleAnnulus :
    Topology.CWComplex.signedCellSum (fun _ : Σ n, Topology.RelCWComplex.cell
      (univ : Set (Manifold.FlatTorus 1 × unitInterval)) n => (1 : ℤ)) = 0 := by
  rw [TriangulationB.signedCellSum_eq_finsum_faces]
  show ∑ᶠ s : {s : Finset (Fin (3 + 3)) // s ∈ hollowTriangleCircle.prismComplex.faces},
    (-1 : ℤ) ^ (s.1.card - 1) • (1 : ℤ) = 0
  rw [finsum_eq_sum_of_fintype]
  decide

end AbstractSimplicialComplex
