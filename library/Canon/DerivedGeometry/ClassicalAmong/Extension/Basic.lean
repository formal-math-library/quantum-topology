import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.InfinityCat.LeftAnodyneFactorisation

/-!
# Prestacks on ordinary algebras as prestacks

A prestack in groupoids on ordinary algebras gives a prestack on animated algebras, its left Kan
extension.  Maps from it to a prestack are maps from the given points to those of the prestack over
ordinary algebras.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.toPrestack Y`: the left Kan extension of `Y`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

/-- Maps of simplicial sets as left anodyne maps followed by left fibrations, functorially. -/
def leftFactorization : MorphismProperty.FunctorialFactorizationData
    SSet.leftHornInclusions.{u}.rlp.llp SSet.leftHornInclusions.{u}.rlp :=
  MorphismProperty.functorialFactorizationData _ _

/-- A prestack in groupoids `Y` on ordinary algebras **as a prestack**: the left Kan extension of
`Y` to animated algebras, which is the left fibration that the points of `Y` generate.

See more: gaitsgory-rozenblyum-vol1 p.139
Convention: the source's left Kan extension for n = 0, for Y with values in groupoids; a functor to spaces is given by its left fibration, chosen here functorially, as any two are equivalent; k is any commutative ring. -/
def toPrestack {k : Type u} [CommRing k] (Y : ClassicalPrestack k) : Prestack k :=
  ⟨Over.mk (leftFactorization.p.app (Arrow.mk Y.animatedPoints.hom)), leftFactorization.hp _⟩

end DerivedGeometry.ClassicalPrestack

end
