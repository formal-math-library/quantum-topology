import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical

/-!
# Pullback keeps tensor products of quasi-coherent sheaves

## Main results

* `DerivedGeometry.Prestack.isSymmetricMonoidal_qcPullback`
-/

universe u

open InfinityCat

namespace DerivedGeometry.Prestack

/-- **Pullback keeps tensor products of quasi-coherent sheaves**: along every map of prestacks over
any commutative ring it is a symmetric monoidal functor. -/
theorem isSymmetricMonoidal_qcPullback {k : Type u} [CommRing k] {X Y : Prestack k} (f : X ⟶ Y) :
    IsSymMonFunctor (qcProj Y) (qcProj X) (qcPullback f) :=
  isSymMonFunctor_qcPullback (isCoCartesianFamily_simplicialModuleFamilyProj k) f

end DerivedGeometry.Prestack
