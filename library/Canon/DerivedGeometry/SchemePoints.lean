import Canon.AlgebraicGeometry.Scheme.FunctorOfPoints
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The functor of points of a scheme on commutative algebras

## Main definitions

* `AlgebraicGeometry.Scheme.schemePoints k`: the functor sending a scheme `X` over `Spec k` to the
  functor `R ↦ X(R)` on commutative `k`-algebras.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (k : CommRingCat.{u})

/-- The *functor of points on commutative `k`-algebras*: a scheme `X` over `Spec k` goes to the
functor that sends a `k`-algebra `R` to the set of morphisms `Spec R ⟶ X` over `Spec k` and an
algebra map `R ⟶ R'` to composition with `Spec R' ⟶ Spec R`; a morphism of schemes over `Spec k`
acts by composition. On each algebra it is the functor of points `functorOfPointsOver` at the
spectrum.

See more: standard textbooks -/
noncomputable def schemePoints : Over (Spec k) ⥤ CommAlgCat.{u} k ⥤ Type u where
  obj X := (algSpec k).rightOp ⋙ functorOfPointsOver X
  map f := Functor.whiskerLeft (algSpec k).rightOp (yoneda.map f)

end AlgebraicGeometry.Scheme
