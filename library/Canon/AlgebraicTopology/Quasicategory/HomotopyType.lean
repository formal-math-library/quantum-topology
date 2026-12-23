import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.MappingSpaceFunctor
import Canon.InfinityCat.CoherentNerve

/-!
# The homotopy type of a Kan complex

The ∞-category `SSet.kanComplexNerve` of spaces is the coherent nerve of the simplicial category of
Kan complexes. So a Kan complex is an object of its homotopy category, and a map of Kan complexes a
morphism there.

## Main definitions

* `ComplementaryLemmas.homotopyType`: this functor.
-/

universe w

open CategoryTheory

namespace ComplementaryLemmas

/-- The functor from Kan complexes to the homotopy category of the ∞-category of spaces. -/
noncomputable def homotopyType :
    SSet.kanComplexNerve.KanCat.{w} ⥤ SSet.hoFunctor.obj SSet.kanComplexNerve.{w} :=
  SSet.nerveToHomotopyCategory _ ⋙ (SSet.hoFunctor.map (CoherentNerve.ofNerve _)).toFunctor

end ComplementaryLemmas
