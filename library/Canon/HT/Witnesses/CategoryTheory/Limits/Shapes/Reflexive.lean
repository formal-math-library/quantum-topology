import Canon.CategoryTheory.Limits.Shapes.Reflexive
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

open CategoryTheory CategoryTheory.Limits

namespace HT.Witnesses.CategoryTheory.Limits.Shapes.Reflexive

/-- The forgetful functor `Under (CommRingCat.of ℚ) ⥤ CommRingCat` from commutative
`ℚ`-algebras to commutative rings preserves connected colimits (EKMM's example: the forgetful
functor from objects under `R` creates connected colimits).

Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Stacks Project, Tag 04AR.
Catalogue: ht-def-connected-colimit.
-/
theorem underRat_forget_preservesConnected :
    PreservesConnectedColimitsOfSize.{0, 0} (Under.forget (CommRingCat.of ℚ)) :=
  ⟨fun _ _ _ => inferInstance⟩

end HT.Witnesses.CategoryTheory.Limits.Shapes.Reflexive

