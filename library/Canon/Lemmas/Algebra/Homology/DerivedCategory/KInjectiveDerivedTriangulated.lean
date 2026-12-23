import Canon.Lemmas.Algebra.Homology.AcyclicAmplitude
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Derived functors computed by K-injective complexes are triangulated

The composite of the right adjoint of `Qh`, an additive functor on homotopy categories and `Qh`
commutes with shifts and is triangulated. So natural maps between such functors that respect
shifts can be checked on single objects.

## Main results

* `DerivedCategory.kInjectiveDerivedCommShift`, `DerivedCategory.isTriangulated_kInjectiveDerived`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  [(Qh (C := A)).IsLeftAdjoint] (F : A ⥤ B) [F.Additive]

/-- The derived functor commutes with shifts. It is not a global instance, as it would apply to
every composite of this shape: open the scope with `attribute [local instance]`. -/
@[implicit_reducible]
def kInjectiveDerivedCommShift : (kInjectiveDerived F).CommShift ℤ :=
  letI := rightAdjointQhCommShift (A := A)
  inferInstanceAs ((Functor.rightAdjoint (Qh (C := A)) ⋙
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).CommShift ℤ)

attribute [local instance] kInjectiveDerivedCommShift in
/-- The derived functor is triangulated. -/
instance isTriangulated_kInjectiveDerived : (kInjectiveDerived F).IsTriangulated :=
  letI := rightAdjointQhCommShift (A := A)
  haveI := isTriangulated_rightAdjoint_Qh (A := A)
  inferInstanceAs ((Functor.rightAdjoint (Qh (C := A)) ⋙
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).IsTriangulated)

end DerivedCategory
