import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.Prestack
import Canon.InfinityCat.LinearFunctors

/-!
# The restriction of a prestack and its spaces of points

Precomposition of a prestack with a diagram of algebras is the pullback of its left fibration,
and its value at one algebra, the space of points, is the fibre.

## Main definitions

* `DerivedGeometry.Prestack.restrictedPoints Y g`, with `restrictedPoints.base` and
  `restrictedPoints.point`: the restriction of `Y` along `g`;
* `DerivedGeometry.Prestack.pointsAt Y A` and `DerivedGeometry.Prestack.pointsAtMap f A`: the
  space `Y(A)` and the map a map of prestacks gives.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k) {N : SSet.{u + 1}}
  (g : N ⟶ animatedAlgebras k)

/-- The restriction of a prestack along a diagram `g` of animated algebras: the pairs of a simplex
`x` of `N` and points of `Y` over `g x`.

See more: gaitsgory-rozenblyum-vol1 p.139
Convention: the restriction of a functor to spaces is the strict pullback of its left fibration, along any diagram of algebras. -/
def restrictedPoints : (Y.points ⊗ N).Subcomplex :=
  fibreProduct Y.proj g

/-- The left fibration of a restricted prestack, to the index of the diagram.

See more: standard textbooks -/
abbrev restrictedPoints.base : (restrictedPoints Y g : SSet.{u + 1}) ⟶ N :=
  (restrictedPoints Y g).ι ≫ snd _ _

/-- The point of `Y` of a simplex of a restriction.

See more: standard textbooks -/
abbrev restrictedPoints.point : (restrictedPoints Y g : SSet.{u + 1}) ⟶ Y.points :=
  (restrictedPoints Y g).ι ≫ fst _ _

/-- A restricted point lies over the algebra of its index. -/
theorem restrictedPoints.point_proj :
    restrictedPoints.point Y g ≫ Y.proj = restrictedPoints.base Y g ≫ g := by
  ext d ⟨x, hx⟩
  exact hx

/-- The space `Y(A)` of the points of a prestack over an animated algebra `A`.

See more: gaitsgory-rozenblyum-vol1 p.136
Convention: the value of a functor given by a left fibration is its fibre. -/
abbrev pointsAt (A : (animatedAlgebras k) _⦋0⦌) : Y.points.Subcomplex :=
  InfinityCat.fibre Y.proj A

/-- The map `Y(A) → Z(A)` of spaces of points of a map of prestacks.

See more: gaitsgory-rozenblyum-vol1 p.136 -/
abbrev pointsAtMap {Y Z : Prestack k} (f : Y ⟶ Z) (A : (animatedAlgebras k) _⦋0⦌) :
    (pointsAt Y A : SSet.{u + 1}) ⟶ pointsAt Z A :=
  InfinityCat.fibreMap f.hom.left (Over.w f.hom) A

end DerivedGeometry.Prestack

end
