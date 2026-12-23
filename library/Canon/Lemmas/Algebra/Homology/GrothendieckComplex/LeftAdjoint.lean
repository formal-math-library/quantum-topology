import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems

/-!
# Left adjoints out of a Grothendieck abelian category

By the special adjoint functor theorem a functor out of a Grothendieck abelian category which
preserves colimits is a left adjoint. The complexes in a Grothendieck abelian category form one.

## Main results

* `CategoryTheory.isLeftAdjoint_of_isGrothendieckAbelian`.
* `CochainComplex.isLeftAdjoint_of_preservesColimits`.
-/

universe w v v' u u'

open CategoryTheory Limits

/-- A colimit-preserving functor out of a Grothendieck abelian category is a left adjoint. -/
theorem CategoryTheory.isLeftAdjoint_of_isGrothendieckAbelian {A : Type u} [Category.{v} A]
    [Abelian A] [IsGrothendieckAbelian.{w} A] {B : Type u'} [Category.{v'} B] [LocallySmall.{w} B]
    (F : A ⥤ B) [PreservesColimitsOfSize.{w, w} F] : F.IsLeftAdjoint := by
  let eA := ShrinkHoms.equivalence.{w} A
  let eB := ShrinkHoms.equivalence.{w} B
  have : (eA.inverse ⋙ F ⋙ eB.functor).IsLeftAdjoint :=
    isLeftAdjoint_of_preservesColimits_of_isSeparating.{w} (isSeparator_separator _) _
  exact Functor.isLeftAdjoint_of_iso (F := eA.functor ⋙ (eA.inverse ⋙ F ⋙ eB.functor) ⋙ eB.inverse)
    (NatIso.hcomp eA.unitIso.symm (Functor.isoWhiskerLeft F eB.unitIso.symm))

namespace CochainComplex

/-- A colimit-preserving functor out of the complexes in a Grothendieck abelian category is a
left adjoint. -/
theorem isLeftAdjoint_of_preservesColimits {A : Type u} [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{v} A] {B : Type u'} [Category.{v} B] (F : CochainComplex A ℤ ⥤ B)
    [PreservesColimitsOfSize.{v, v} F] : F.IsLeftAdjoint :=
  isLeftAdjoint_of_isGrothendieckAbelian.{v} F

end CochainComplex
