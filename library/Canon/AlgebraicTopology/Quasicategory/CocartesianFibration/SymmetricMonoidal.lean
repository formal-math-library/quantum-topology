import Canon.InfinityCat.SymmetricMonoidalFunctor
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Symmetric monoidal coCartesian fibrations

A symmetric monoidal functor between symmetric monoidal infinity-categories induces a functor
between the underlying infinity-categories.  It is a symmetric monoidal coCartesian fibration
if this functor is a coCartesian fibration and the coCartesian edges are closed under tensor
products.

## Main definitions

* `AdditionalLemmas.IsSymmetricMonoidalCoCartesianFibration`: a symmetric monoidal functor is a
  symmetric monoidal coCartesian fibration.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace AdditionalLemmas

open InfinityCat

/-- A map `F` from the total space of a symmetric monoidal infinity-category `C` to that of a
symmetric monoidal infinity-category `D` is a *symmetric monoidal coCartesian fibration* if it
is a symmetric monoidal functor, the functor `π` that it induces from the underlying
infinity-category of `C` to that of `D` is a coCartesian fibration, and the tensor product of
two `π`-coCartesian edges is `π`-coCartesian.

See more: lurie-classification-tft-cobordism-hypothesis p.64
See more: standard textbooks
Convention: infinity-categories are quasicategories, and a coCartesian fibration is an inner fibration in which edges lift exactly and not only up to equivalence; the tensor product is determined up to natural equivalence, so the last condition is asked of every choice of it. -/
structure IsSymmetricMonoidalCoCartesianFibration (C D : SymmetricMonoidalInfinityCategory.{u})
    (F : C.total ⟶ D.total) : Prop where
  /-- The map is a symmetric monoidal functor. -/
  isSymmetricMonoidalFunctor : C.IsSymmetricMonoidalFunctor D F
  /-- The induced functor between the underlying infinity-categories is a coCartesian
  fibration. -/
  isCoCartesianFibration :
    IsCoCartesianFibration (underlyingMap F isSymmetricMonoidalFunctor.1)
  /-- The tensor product of two coCartesian edges is coCartesian. -/
  isCoCartesianEdge_tensor (T) (hT : C.IsTensorProduct T)
    (e e' : (underlying C.proj : SSet.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge (underlyingMap F isSymmetricMonoidalFunctor.1) e)
    (he' : IsCoCartesianEdge (underlyingMap F isSymmetricMonoidalFunctor.1) e') :
    IsCoCartesianEdge (underlyingMap F isSymmetricMonoidalFunctor.1) (T.app (op ⦋1⦌) (e, e'))

end AdditionalLemmas
