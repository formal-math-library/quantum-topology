import Canon.DefectTQFT.RelativeStateSum
import Canon.TensorCat.Graded
import Canon.TensorCat.SemisimpleSpherical

/-!
# The state sum of a graded fusion category on a cobordism

The state sum of Turaev and Viro, in the form of Turaev and Virelizier for a spherical fusion
category graded by a group, of a triangulated 3-manifold whose edges are labelled by elements of
the group.  Each edge is coloured by a simple object of the degree of its label, and every vertex
weighs the inverse of the dimension of the component of degree one.  A category without a grading
is one graded by the trivial group.

## Main definitions

* `FurtherTheory.IsGradedColours`: a family of objects, sorted by degrees, represents the simple
  objects of a graded semisimple spherical category.
* `FurtherTheory.fusionStateSum`: the state sum relative to the two ends of a cobordism, as a
  matrix.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex DefectTQFT

universe u v u₁ v' w'

noncomputable section

namespace FurtherTheory

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {G : Type v'} [Group G] {J : Type w'} (S : J → {X : C // IsSimpleObject k X})
  (I : G → Finset J)

/-- The objects `S j` represent the simple objects of a semisimple spherical category, one for each
isomorphism class, and for a grading of the category by the group `G` the finite sets `I g` consist
of the indices of the objects of degree `g`. -/
def IsGradedColours : Prop :=
  IsSemisimpleSpherical k C ∧
    (∀ X : C, IsSimpleObject k X → ∃! j, Nonempty (X ≅ (S j : C))) ∧
    ∃ γ : TensorCat.Grading G C, ∀ g j, j ∈ I g ↔ γ.component g (S j)

variable {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀] [LinearOrder U₁]
  [Fintype U₁]

open Classical in
/-- The state sum of a triangulated 3-cobordism relative to its ends, for the skeleton dual to
the triangulation and a spherical fusion category graded by `G`: `K` is the ordered complex on the
vertices `V`, `P` the positive orderings of its tetrahedra, and the ends `K₀`, `K₁`, on the
vertices `U₀`, `U₁`, are carried in by `ι₀`, `ι₁`.  The edges have labels `ℓ`, `ℓ₀`, `ℓ₁` in `G`,
and a colouring gives an edge one of the chosen simple objects of the degree of its label.  The
entry at `(c₁, c₀)` is, over the colourings of `K` restricting to `c₀` and `c₁`, the sum of the
products of the coefficients of the tetrahedra in the model, times the dimension on each edge
outside the outgoing end, and times the inverse of the dimension of the component of degree one for
each vertex outside the outgoing end.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.54
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.55
See more: crs-orbifolds-reshetikhin-turaev p.68
Convention: dual of a triangulation `K`, ends `K₀`, `K₁`, in bases; meant: `P` the orderings negative in `M`, `ι₀`, `ι₁` injective, order-keeping, disjoint, all of `V`, `U₁` vertices; any `K`, `P`: a default; any field, any group with finitely many simples in each degree; zero unless `S`, `I` are as in `IsGradedColours`; `0⁻¹` is `0`. -/
def fusionStateSum (K : PreAbstractSimplicialComplex V) (ℓ : K.OrdEdge → G) (P : Set (Fin 4 → V))
    (K₀ : PreAbstractSimplicialComplex U₀) (ℓ₀ : K₀.OrdEdge → G) (ι₀ : U₀ → V)
    (K₁ : PreAbstractSimplicialComplex U₁) (ℓ₁ : K₁.OrdEdge → G) (ι₁ : U₁ → V) :
    Matrix (Colouring k S K₁ fun e => I (ℓ₁ e)) (Colouring k S K₀ fun e => I (ℓ₀ e)) k :=
  fun c₁ c₀ =>
    if IsGradedColours k S I then
      (colourDim k S (I 1))⁻¹ ^ (Fintype.card V - Fintype.card U₁) *
        ∑ c : Colouring k S K fun e => I (ℓ e),
          if Restricts ι₀ c c₀ ∧ Restricts ι₁ c c₁ then
            (∏ᶠ σ : K.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight
              (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d)) P
              (fun e => S (c.1 e).1) c.2 σ) *
              ∏ᶠ e : K.OrdEdge, if ∃ e₁ : K₁.OrdEdge, e.1 = (ι₁ e₁.1.1, ι₁ e₁.1.2) then 1
                else StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)
          else 0
    else 0

end FurtherTheory

end
