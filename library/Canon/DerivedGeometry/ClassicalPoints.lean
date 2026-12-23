import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.ClassicalStack
import Canon.DerivedGeometry.DiscreteAlgebras
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Points over discrete algebras

Along the embedding of commutative algebras as discrete animated algebras a prestack in groupoids
gives a simplicial set of points over animated algebras, and a simplicial set over animated
algebras restricts to its points over discrete algebras.  Extending either back to all animated
algebras is a universal map out of these simplicial sets.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.animatedPoints`: the points of a prestack in groupoids over
  animated algebras.
* `DerivedGeometry.classicalPoints`: the points over discrete algebras, with their inclusion
  `DerivedGeometry.classicalPointsInclusion`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The points of a prestack in groupoids on commutative algebras, as a simplicial set over
animated algebras: the left fibration of nerves of the prestack, extended along the embedding of
algebras as discrete animated algebras by composition with it.  A point over `R` lies over the
discrete animated algebra of `R`.

See more: standard textbooks
See more: lurie-htt p.75 (the left fibration of nerves of a category cofibred in groupoids)
See more: lurie-htt p.89 (extension along a map of simplicial sets is composition with it) -/
noncomputable def ClassicalPrestack.animatedPoints (X : ClassicalPrestack k) :
    Over (animatedAlgebras k) :=
  Over.mk (X.pointsProjection ≫ animatedAlgebras.ofAlgebraFunctor k)

/-- The map over animated algebras of a morphism of prestacks in groupoids: the map of nerves.

See more: standard textbooks
See more: lurie-htt p.89 (extension along a map of simplicial sets is composition with it) -/
noncomputable def ClassicalPrestack.animatedPointsMap {X Y : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) : X.animatedPoints ⟶ Y.animatedPoints :=
  Over.homMk (ClassicalPrestack.pointsMap F) <| by
    change nerveMap F.toFunctor ≫ nerveMap Y.p ≫ _ = nerveMap X.p ≫ _
    rw [← Category.assoc]
    congr 1
    change nerveMap (F.toFunctor ⋙ Y.p) = _
    rw [F.w]

/-- The points over discrete algebras of a simplicial set over animated algebras: the pairs of a
simplex and a chain of commutative algebras with the same image, as a simplicial set over
animated algebras.

See more: gaitsgory-rozenblyum-vol1 p.139
See more: lurie-htt p.89 (restriction along a map is the fibre product with it)
Convention: for the left fibration of a prestack this is the left fibration of its restriction to ordinary algebras, composed with the discrete embedding; for maps that are no left fibrations the fibre product is a default. -/
noncomputable def classicalPoints (Y : Over (animatedAlgebras k)) : Over (animatedAlgebras k) :=
  Over.mk ((fibreProduct Y.hom (animatedAlgebras.ofAlgebraFunctor k)).ι ≫ fst _ _ ≫ Y.hom)

/-- The inclusion of the points over discrete algebras. -/
noncomputable def classicalPointsInclusion (Y : Over (animatedAlgebras k)) :
    classicalPoints Y ⟶ Y :=
  Over.homMk ((fibreProduct Y.hom (animatedAlgebras.ofAlgebraFunctor k)).ι ≫ fst _ _) rfl

end DerivedGeometry
