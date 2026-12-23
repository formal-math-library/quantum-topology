/-
The groupoid of finite-dimensional complex inner product spaces and unitary maps, with the
topology of the operator norm on each set of morphisms.
-/
import Canon.Lemmas.Analysis.IsometryEquivTopology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.CategoryTheory.Groupoid
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The topological groupoid of finite-dimensional Hilbert spaces and unitary maps

The groupoid `fVect_ℂ^pos` has for objects the finite-dimensional complex vector spaces with a
positive definite Hermitian inner product and for morphisms the unitary maps, the linear
bijections that preserve the inner products.  Each set of morphisms `V ⟶ W` is a subset of the
finite-dimensional space of linear maps from `V` to `W` and is given the subspace topology, for
which composition is continuous: the groupoid is a topological category.

## Main definitions

* `CategoryTheory.TopologicalCategory`: a topology on each set of morphisms of a category for
  which composition is continuous.
* `FVectPos`: the type of the objects, the finite-dimensional complex inner product spaces.
* `FVectPos.topologicalCategory`: the groupoid `fVect_ℂ^pos` with its topology.
-/

universe v u

open CategoryTheory

namespace CategoryTheory

/-- A topological category: a topology on each set of morphisms `X ⟶ Y` of the category `C`
for which the composition `(f, g) ↦ f ≫ g` is continuous on the product
`(X ⟶ Y) × (Y ⟶ Z)`.  The objects carry no topology.

See more: standard textbooks
See more: dugger-hocolim-primer p.108 -/
class TopologicalCategory (C : Type u) [Category.{v} C] where
  /-- The topology on the set of morphisms from `X` to `Y`. -/
  [topHom (X Y : C) : TopologicalSpace (X ⟶ Y)]
  /-- Composition is continuous on the product of the two spaces of morphisms. -/
  continuous_comp (X Y Z : C) : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2

attribute [reducible] TopologicalCategory.topHom

end CategoryTheory

/-- The objects of `fVect_ℂ^pos`: a finite-dimensional complex vector space with a positive
definite Hermitian inner product, given as a type together with the structure of an inner
product space over `ℂ` and the fact that its dimension is finite. -/
def FVectPos : Type (u + 1) :=
  Σ V : Type u, Σ' (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V), FiniteDimensional ℂ V

namespace FVectPos

/-- The underlying vector space of an object. -/
def carrier (V : FVectPos.{u}) : Type u := V.1

instance : CoeSort FVectPos.{u} (Type u) := ⟨carrier⟩

instance instNormedAddCommGroup (V : FVectPos.{u}) : NormedAddCommGroup V := V.2.1

instance instInnerProductSpace (V : FVectPos.{u}) : InnerProductSpace ℂ V := V.2.2.1

instance instFiniteDimensional (V : FVectPos.{u}) : FiniteDimensional ℂ V := V.2.2.2

/-- A unitary map from `V` to `W`, as a linear isometric equivalence: a complex-linear bijection
that preserves the norm. -/
abbrev Hom (V W : FVectPos.{u}) : Type u := V ≃ₗᵢ[ℂ] W

/-- The groupoid that `topologicalCategory` gives a topology: the morphisms of `fVect_ℂ^pos`
are the unitary maps, the identity is the identity map, `f ≫ g` is the map `g ∘ f`, and the
inverse of a morphism is the inverse map. -/
noncomputable instance topologicalCategory.groupoid : Groupoid FVectPos.{u} where
  Hom := Hom
  id V := .refl _ V
  comp f g := f.trans g
  inv f := f.symm
  inv_comp f := by
    ext x
    exact f.apply_symm_apply x
  comp_inv f := by
    ext x
    exact f.symm_apply_apply x

/-- The topological groupoid `fVect_ℂ^pos` of finite-dimensional complex vector spaces with a
positive definite Hermitian inner product and unitary maps: the groupoid of these spaces and
their linear isometric equivalences, made a topological category by giving the set of morphisms
from `V` to `W` the topology induced by its inclusion in the space `V →L[ℂ] W` of linear maps
with the operator norm.

See more: freed-hopkins-reflection-positivity-invertible-phases p.51
See more: freed-hopkins-reflection-positivity-invertible-phases p.51
Convention: the topology is one on each set of morphisms, with none on the objects, which are the spaces of one universe; the inner product is conjugate-linear in its first argument. -/
noncomputable instance topologicalCategory : TopologicalCategory FVectPos.{u} where
  topHom V W :=
    TopologicalSpace.induced (fun f : V ⟶ W => f.toLinearIsometry.toContinuousLinearMap)
      inferInstance
  continuous_comp _ _ _ := LinearIsometryEquiv.continuous_trans_induced

/-- A morphism of `fVect_ℂ^pos` is applied to vectors as the map that it is. -/
instance instFunLike (V W : FVectPos.{u}) : FunLike (V ⟶ W) V W :=
  inferInstanceAs (FunLike (Hom V W) V W)

end FVectPos
