import Canon.Lemmas.ComplementaryLemmas.FourFunctors.Comap
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.FiniteSets
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Sheaves on finite sets of points

Over a ring `k` the spaces `Z` (functors on `k`-algebras) with finitely many `k`-points carry the
formalism of four functors whose sheaves on `Z` are the families of objects of a triangulated
category indexed by `Z(k)`.
-/

open CategoryTheory Limits Pretriangulated Triangulated

noncomputable section

namespace ComplementaryLemmas.Points

universe v u u₀

variable (k : Type u₀) [CommRing k]

/-- The `k`-algebra `k`. -/
abbrev base : CommAlgCat.{u₀} k := .of k k

/-- The spaces with finitely many `k`-points. -/
def finite : ObjectProperty (CommAlgCat.{u₀} k ⥤ Type) := fun Z => Finite (Z.obj (base k))

/-- The finite set `Z(k)`. -/
def points : (finite k).FullSubcategory ⥤ FintypeCat.{0} :=
  ObjectProperty.lift _ ((finite k).ι ⋙ (evaluation _ _).obj (base k)) fun Z => Z.property

variable {k} (T : Type u) [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- The families of objects of `T` on the `k`-points. -/
abbrev Sheaf (Z : (finite k).FullSubcategory) : Type u := Family T ((points k).obj Z).obj

/-- The formalism of four functors on the spaces with finitely many `k`-points. -/
def formalism : FourFunctorFormalism (finite k).FullSubcategory (Sheaf (k := k) T) :=
  FourFunctors.comap (FiniteSets.formalism T) (points k)

end ComplementaryLemmas.Points
