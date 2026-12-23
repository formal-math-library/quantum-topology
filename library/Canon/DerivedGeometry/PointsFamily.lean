import Canon.DerivedGeometry.DeRham
import Canon.InfinityCat.DiagramMappingSimplex

/-!
# The dg points of a family of prestacks

A functor `F` from a category to prestacks has a family of dg points over the nerve of the
opposite category: a simplex is a chain of objects with a simplex of dg points of the prestack
at its last object, which the maps of the chain carry to the others.  A family of modules over it
is the same as quasi-coherent sheaves on each `F c`, coherently compatible with pullback.

## Main definitions

* `DerivedGeometry.Prestack.pointsFamily F`, with `pointsFamily.algebra`.
* `DerivedGeometry.Prestack.deRhamFunctor k`: the de Rham prestack as a functor.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The functor that takes a prestack `Y` to its dg points, the pairs of an affine scheme `S` and a
map `y : S ⟶ Y`, and a map `f` of prestacks to composition with `f`.

See more: gaitsgory-rozenblyum-vol1 p.178
Convention: `S` is given by a semifree connective commutative dg algebra; if `k` contains `ℚ`, as the source's fields of characteristic zero do, these present all affine schemes; over other rings `k` the functor is a default outside the source's domain. -/
def dgPointsFunctor (k : Type u) [CommRing k] : Prestack k ⥤ SSet.{u + 1} where
  obj Y := dgPoints Y
  map f := dgPointsMap f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The de Rham prestack, as a functor.  Here `k` may be any commutative ring; the source has a
field of characteristic zero.

See more: gaitsgory-outline-gl2 p.28 -/
def deRhamFunctor (k : Type u) [CommRing k] : Prestack k ⥤ Prestack k where
  obj := deRham
  map := deRhamMap
  map_id _ := rfl
  map_comp _ _ := rfl

variable {C : Type (u + 1)} [Category.{u} C] (F : C ⥤ Prestack k)

/-- The family of dg points of a functor `F` to prestacks over the nerve of the opposite
category: an `n`-simplex is a chain and an `n`-simplex of dg points of the value at its last
object.  A map of it into the family of modules over the dg algebras is a family of modules at
the points of each value, compatible with pullback along the maps of the category.

See more: standard textbooks -/
abbrev pointsFamily : SSet.{u + 1} :=
  InfinityCat.diagramMappingSimplex (F ⋙ dgPointsFunctor k)

/-- The dg algebra of a simplex of the family.

See more: standard textbooks -/
def pointsFamily.algebra : pointsFamily F ⟶ DGAlgebra k where
  app d := ↾fun x => (dgPoints.algebra (F.obj (x.1.obj (Fin.last _)).unop)).app d x.2
  naturality {d d'} θ := by
    ext x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra _) d') _).trans
      (NatTrans.naturality_apply (dgPoints.algebra _) θ x.2)

end DerivedGeometry.Prestack

end
