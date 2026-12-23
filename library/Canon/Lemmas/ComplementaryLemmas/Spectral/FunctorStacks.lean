import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.ENat.Defs
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NervePreservesProducts
import Canon.Lemmas.ComplementaryLemmas.Spectral.DiscretePoints
import Canon.Lemmas.ComplementaryLemmas.Spectral.GroupOfPoints
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Functors on a small category

The objects of a small category may be taken for algebras, and the functors from it to sets for
stacks, a functor being its own functor of points.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory MonoidalClosed
noncomputable section

namespace ComplementaryLemmas.Spectral

variable (I : Type u) [SmallCategory I]

/-- The objects of a small category, as a type of the next universe. -/
abbrev Lifted : Type (u + 1) :=
  InducedCategory I (ULift.down : ULift.{u + 1} I → I)

/-- A functor on `I` as a functor of points. -/
def functorPoints : (I ⥤ Type u) ⥤ Lifted I ⥤ Type u :=
  (Functor.whiskeringLeft (Lifted I) I (Type u)).obj (inducedFunctor _)

variable {I} (L : AbLattice.{u}ᵒᵖ ⥤ I ⥤ Type u) [PreservesFiniteProducts L]

end ComplementaryLemmas.Spectral

end
