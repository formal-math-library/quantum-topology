import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.Prestack
import Canon.DerivedGeometry.SchemePoints

/-!
# The points of schemes on ordinary algebras, over animated algebras

The functor of points of a scheme, placed over animated algebras along the discrete embedding.  A
natural map from it to derived stacks, universal among such maps, gives the derived stacks of the
schemes.

## Main definitions

* `DerivedGeometry.schemeOrdinaryPoints k`: the functor taking a scheme over `k` to its points on
  ordinary algebras, as a simplicial set over animated algebras.
* `DerivedGeometry.schemeOnClassicalPoints η`: a map out of these points, read on ordinary
  algebras.
* `DerivedGeometry.specOrdinaryPoint R`: the identity point of `Spec R`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The functor taking a scheme `X` over `k` to its points on ordinary algebras, placed over
animated algebras: a vertex is an algebra `R` with a map `Spec R ⟶ X` over `k`, lying over the
discrete animated algebra of `R`. -/
noncomputable def schemeOrdinaryPoints :
    Over (Spec (CommRingCat.of k)) ⥤ Over (animatedAlgebras k) where
  obj X :=
    (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj X)).animatedPoints
  map f := ClassicalPrestack.animatedPointsMap
    (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f))
  map_id _ := by rw [CategoryTheory.Functor.map_id]; rfl
  map_comp _ _ := by rw [CategoryTheory.Functor.map_comp]; rfl

variable {k}

/-- A map `η` over animated algebras out of the points of a scheme `X` on ordinary algebras, read
on ordinary algebras: it sends a map `Spec R ⟶ X` to its image, as a point of the target over the
discrete algebra of `R`. -/
noncomputable def schemeOnClassicalPoints {X : Over (Spec (CommRingCat.of k))}
    {Y : Over (animatedAlgebras k)} (η : (schemeOrdinaryPoints k).obj X ⟶ Y) :
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ⟶ (classicalPoints Y).left :=
  SSet.Subcomplex.lift (lift η.left
      (nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X))))
    (by
      rintro d _ ⟨x, rfl⟩
      change Y.hom.app d (η.left.app d x) = ((schemeOrdinaryPoints k).obj X).hom.app d x
      rw [← NatTrans.comp_app_apply, Over.w η])

/-- The identity of `Spec R`, as a point of the scheme `Spec R` on the algebra `R`. -/
noncomputable def specOrdinaryPoint (R : CommAlgCat.{u} k) :
    ((schemeOrdinaryPoints k).obj
      ((algSpec (CommRingCat.of k)).obj (Opposite.op R))).left _⦋0⦌ :=
  ComposableArrows.mk₀ (Functor.elementsMk
    ((Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (Opposite.op R))) R
    (𝟙 ((algSpec (CommRingCat.of k)).obj (Opposite.op R))))

end DerivedGeometry
