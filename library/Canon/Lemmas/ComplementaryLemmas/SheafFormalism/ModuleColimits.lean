import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.ModuleFamilies
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Direct sums in the large category of modules

The category `LargeModule k` has direct sums, and the tensor product preserves them.
-/

universe w u

open CategoryTheory Limits MonoidalCategory

namespace ComplementaryLemmas.ModuleFamilies

variable {k : Type u} [CommRing k] {I : Type w}

instance : HasCoproducts.{u} (LargeModule k) := fun _ =>
  Adjunction.hasColimitsOfShape_of_equivalence
    (Monoidal.equivalenceTransported
      (ULiftHom.equiv : ModuleCat.{u} k ≌ ULiftHom.{u + 1} (ModuleCat.{u} k))).inverse

instance (A : LargeModule k) : PreservesColimitsOfShape (Discrete I) (tensorLeft A) :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete I)
    ((ULiftHom.equiv (C := ModuleCat.{u} k)).inverse ⋙ tensorLeft A.carrier ⋙
      (ULiftHom.equiv : ModuleCat.{u} k ≌ ULiftHom.{u + 1} (ModuleCat.{u} k)).functor))

instance (A : LargeModule k) : PreservesColimitsOfShape (Discrete I) (tensorRight A) :=
  haveI : PreservesColimitsOfShape (Discrete I) (tensorRight A.carrier) :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight A.carrier)
  inferInstanceAs (PreservesColimitsOfShape (Discrete I)
    ((ULiftHom.equiv (C := ModuleCat.{u} k)).inverse ⋙ tensorRight A.carrier ⋙
      (ULiftHom.equiv : ModuleCat.{u} k ≌ ULiftHom.{u + 1} (ModuleCat.{u} k)).functor))

end ComplementaryLemmas.ModuleFamilies
