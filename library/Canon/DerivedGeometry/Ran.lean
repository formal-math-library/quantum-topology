import Canon.DerivedGeometry.SchemePoints
import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.RanFunctor
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.NerveHomotopy
import Mathlib.CategoryTheory.Category.ULift

/-!
# The Ran space of a scheme

The Ran space of a scheme `X` over `k` is the prestack whose points over an animated algebra `A`
are the non-empty finite subsets of the points of `X` over the reduced quotient of `π₀ A`.  The
de Rham prestacks of the powers of `X` form a diagram over the opposite of non-empty finite sets
and surjections, and the sets of entries of tuples form a cocone on it with vertex the Ran space.

## Main definitions

* `DerivedGeometry.Prestack.ranSpace X`: the Ran space.
* `DerivedGeometry.Prestack.RanIndex`: non-empty finite sets and surjections, reversed.
* `DerivedGeometry.Prestack.deRhamPowers X`: the diagram `I ↦ (X^I)_dR`.
* `DerivedGeometry.Prestack.ranCocone X`, `DerivedGeometry.Prestack.ranVertex X`: the cocone in
  the infinity-category of prestacks and its vertex.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory Opposite SSet AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A functor of sets on commutative algebras, evaluated at the reduced quotient of `π₀` of
animated algebras: a prestack with discrete spaces of points. -/
def deRhamOfFunctor : (CommAlgCat.{u} k ⥤ Type u) ⥤ Prestack k where
  obj F := ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor F)
  map α := ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α)
  map_id F := rfl
  map_comp α β := rfl

namespace Prestack

/-- The index category of the powers: the opposite of the category of non-empty finite sets and
surjections.  A morphism from `I` to `J` is a surjection from the set of `J` to the set of `I`.

See more: gaitsgory-outline-gl2 p.31
Convention: all non-empty finite types of a universe are taken, not a skeleton; they and their maps are lifted to the universe of prestacks. -/
def RanIndex : Cat.{u + 1, u + 2} :=
  Cat.of (ULiftHom.{u + 1} (InducedCategory FiniteSurjections.{u}ᵒᵖ
    (ULift.down : ULift.{u + 2} FiniteSurjections.{u}ᵒᵖ → FiniteSurjections.{u}ᵒᵖ)))

/-- The finite set of an index, and the surjection of a map of indices. -/
def ranIndexForget : RanIndex.{u} ⥤ FiniteSurjections.{u}ᵒᵖ :=
  ULiftHom.down (C := InducedCategory FiniteSurjections.{u}ᵒᵖ ULift.down.{u + 2}) ⋙
    inducedFunctor ULift.down

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- The functor of points of `X` on commutative algebras. -/
abbrev algebraPoints : CommAlgCat.{u} k ⥤ Type u :=
  (Scheme.schemePoints (CommRingCat.of k)).obj X

/-- The *Ran space* `Ran(X)`: over an animated algebra `A` its points are the non-empty finite
subsets of `X((π₀ A)_red)`, a discrete space.  Here `X` is any scheme over any commutative ring `k`;
in the source it is a smooth complete curve over an algebraically closed field of characteristic
zero.

See more: gaitsgory-outline-gl2 p.31
Convention: a functor to discrete spaces is given by the left fibration of its category of elements, pulled back along A ↦ (π₀ A)_red. -/
def ranSpace : Prestack k :=
  deRhamOfFunctor.obj (finiteSubsets (algebraPoints X))

/-- The diagram of the de Rham prestacks `(X^I)_dR` of the powers of `X`: over an animated
algebra `A` the points are the `I`-tuples of points of `X` over `(π₀ A)_red`, and a surjection
of index sets gives the diagonal.  Here `X` is any scheme over any commutative ring `k`; in the
source it is a smooth complete curve over an algebraically closed field of characteristic zero.

See more: gaitsgory-outline-gl2 p.31
Convention: a point of X^I is written as an I-tuple of points of X; the de Rham prestack of a classical prestack depends only on its points over reduced algebras. -/
def deRhamPowers : RanIndex.{u} ⥤ Prestack k :=
  ranIndexForget ⋙ powers (algebraPoints X) ⋙ deRhamOfFunctor

/-- The cocone of prestacks on the `(X^I)_dR` with vertex the Ran space, given by the sets of
entries of tuples. -/
def ranPrestackCocone : Cocone (deRhamPowers X) :=
  (deRhamOfFunctor.mapCocone (powersCocone (algebraPoints X))).whisker ranIndexForget

/-- The Ran space as an object of the infinity-category of prestacks.

See more: gaitsgory-outline-gl2 p.31 -/
def ranVertex : (prestacks k) _⦋0⦌ :=
  (CoherentNerve.ofNerve (Prestack k)).app (op ⦋0⦌) (ComposableArrows.mk₀ (ranSpace X))

/-- The natural cocone in the infinity-category of prestacks on the diagram `I ↦ (X^I)_dR` of
the powers of `X` and their diagonals, with vertex the Ran space: a tuple goes to its set of
entries.  Here `X` is any scheme over any commutative ring `k`; in the source it is a smooth
complete curve over an algebraically closed field of characteristic zero.

See more: gaitsgory-outline-gl2 p.31
Convention: a strict diagram and cocone of left fibrations are read in the infinity-category of prestacks through the comparison of the nerve with the coherent nerve. -/
def ranCocone : nerve RanIndex.{u} ⊗ Δ[1] ⟶ prestacks k :=
  InfinityCat.nerveCocone (ranPrestackCocone X) ≫ CoherentNerve.ofNerve (Prestack k)

end Prestack

end DerivedGeometry

end
