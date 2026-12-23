/-
The dimension of the neutral component of a graded fusion category.
-/
import Canon.TensorCat.GFusion
import Canon.TensorCat.SemisimpleSpherical

/-!
# The dimension of the neutral component

## Main definitions

* `FurtherTheorems.GraphHQFT.neutralDim`: the dimension `dim C₁`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable (k : Type w) [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- The **dimension** `dim C₁` of the neutral component of a `G`-fusion category with the grading
`γ`: the sum of `dim_l(i) dim_r(i)` over the isomorphism classes of the simple objects `i` of degree
`1`.

See more: turaev-virelizier-3-dimensional-homotopy p.7
Convention: the ground ring is a field; the dimensions of objects, endomorphisms of the unit object, are read as scalars; the representatives `i` are chosen by `Quotient.out`, which the products do not see; outside `G`-fusion categories a sum with infinitely many non-zero terms counts as `0`, and so does a dimension that is not a scalar. -/
def neutralDim (γ : Grading G C) : k :=
  ∑ᶠ c ∈ Quotient.mk (isIsomorphicSetoid C) '' {i | γ.component 1 i ∧ IsSimpleObject k i},
    endScalar k (PivotalCategoryB.leftTrace (𝟙 c.out)) *
      endScalar k (PivotalCategoryB.rightTrace (𝟙 c.out))

end FurtherTheorems.GraphHQFT
