import Canon.DerivedGeometry.PointCohomology
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.GroundModules

/-!
# Scalars and evaluation of crystals on the point

The scalars of the homotopy category of crystals on the point, evaluation at the point, and the
shifts of the ground field.

## Main results

* `DerivedGeometry.Prestack.IsShiftedField`
* `DerivedGeometry.Prestack.hoEvaluation`
* `DerivedGeometry.Prestack.hoScalar`
-/

universe u

open CategoryTheory SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- The functor on homotopy categories of evaluation at the ground ring. -/
abbrev hoEvaluation (k : Type u) [Field k] [CharZero k] :
    hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1}) ⥤
      hoFunctor.obj (moduleCategory (GroundModules.ground k)) :=
  (hoFunctor.map (underlyingEvaluation (deRham (point k)) (groundDeRhamPoint k))).toFunctor

/-- The multiplication by a scalar on an object of the homotopy category of modules. -/
abbrev hoScalar (c : k) (Q : hoFunctor.obj (moduleCategory (GroundModules.ground k))) : Q ⟶ Q :=
  scalarEnd (R := GroundModules.ground k) (algebraMap k _ c) Q

/-- A D-module on the point with value the field shifted by `n`. -/
abbrev IsShiftedField (n : ℤ) (u : hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1})) :
    Prop :=
  Nonempty ((hoEvaluation k).obj u ≅ hoObj (moduleObject (GroundModules.ground k)
    ((SemifreeModule.unit (groundAlgebra k).obj).shift n)))

end DerivedGeometry.Prestack

end
