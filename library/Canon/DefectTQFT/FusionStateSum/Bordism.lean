import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.DefectTQFT.RelativeStateSum
import Canon.TensorCat.SemisimpleSpherical

/-!
# The Turaev–Viro state sum of a triangulated bordism

A spherical fusion category gives a triangulated bordism between triangulated closed oriented
surfaces a linear map from the space with the colourings of the incoming surface as a basis to that
of the outgoing one.  A colouring puts a simple object on every edge and a vector of a basis on
every triangle.

## Main definitions

* `DefectTQFT.OrderedTriangulation.Colouring`: the colourings of a triangulated surface.
* `DefectTQFT.BordismTriangulation.Colouring`: the colourings of a triangulated bordism.
* `DefectTQFT.BordismTriangulation.stateSum`: the linear map, as a matrix.
-/

open CategoryTheory MonoidalCategory

universe u v₁ u₁

noncomputable section

namespace DefectTQFT

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} (S : Fin N → {Y : C // IsSimpleObject k Y})

/-- The colourings of a triangulated closed surface by the objects `S`: one of them on every edge
and, on every triangle, an index of a basis of its state space. -/
abbrev OrderedTriangulation.Colouring {X : BordismB.ClosedOrientedManifold 2}
    (τ : OrderedTriangulation X) : Type :=
  DefectTQFT.Colouring k S τ.toTriangulation.complex.toPreAbstractSimplicialComplex
    fun _ => (Finset.univ : Finset (Fin N))

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- The colourings of a triangulated bordism by the objects `S`. -/
abbrev BordismTriangulation.Colouring (t : BordismTriangulation W τ₁ τ₂) : Type :=
  DefectTQFT.Colouring k S t.toTriangulation.complex.toPreAbstractSimplicialComplex
    fun _ => (Finset.univ : Finset (Fin N))

variable {k}

open Classical in
/-- The **Turaev–Viro state sum** of a triangulated bordism for a spherical fusion category with the
simple objects `S`: the linear map from the colourings of the incoming surface to those of the
outgoing one, as a matrix.

The entry at `c₂` and `c₁` is a sum over the colourings of the bordism that restrict to them.  Each
gives the product of the dimensions of its objects over all edges and of the coefficients of the
tetrahedra, and every vertex divides the sum by the dimension of the category.  The outgoing surface
multiplies it by the dimension of the category for each of its vertices and divides it by the
dimensions of the objects of `c₂` on its edges.

See more: crs-orbifolds-reshetikhin-turaev p.68
Convention: the polyhedron is dual to a C¹ triangulation; bases are Mathlib's of the spaces `Hom(b, a ⊗ c)` of the triangles and, where the bordism has the dual space, their dual bases; the tetrahedra ordered against the orientation are the positive ones of Barrett and Westbury's model; any field; zero unless the category is finite semisimple and `S` has one object of each simple class; `0⁻¹` is `0`. -/
def BordismTriangulation.stateSum (t : BordismTriangulation W τ₁ τ₂) :
    Matrix (τ₂.Colouring k S) (τ₁.Colouring k S) k := fun c₂ c₁ =>
  if IsFiniteSemisimpleSpherical k C ∧
      ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)) then
    IsAdditiveSpherical.categoryDim k C ^ τ₂.toTriangulation.numVertices /
        (∏ᶠ e, StateSum.sphericalTrace k (S (c₂.1 e).1 : C) (𝟙 _)) *
      ((IsAdditiveSpherical.categoryDim k C)⁻¹ ^ t.toTriangulation.numVertices *
        ∑ c : t.Colouring k S, if Restricts t.inVertex c c₁ ∧ Restricts t.outVertex c c₂ then
          (∏ᶠ e, StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)) *
            ∏ᶠ σ, (StateSum.categoryModel k C).tetrahedronWeight
              (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d))
              (t.toTriangulation.signedOrderings fun s => -t.sign s) (fun e => S (c.1 e).1) c.2 σ
        else 0)
  else 0

end DefectTQFT

end
