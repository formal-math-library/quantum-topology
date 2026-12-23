import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.CoherentFunctorOfNerve
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.StrictDiagrams
import Canon.InfinityCat.CoherentNerve

/-!
# The coherent functor of a strict diagram, read off the coherent nerve

A functor to diagrams of simplicial sets gives a map of nerves into the coherent nerve, constant
on the simplices of maps.  Its coherent functor is the one in which a path acts by the arrow
between its ends.

## Main results

* `CobordismGeneral.CoherentLimits.CoherentFunctor.ofNerve_strict`.
-/

open CategoryTheory Opposite Simplicial

universe u

/-- The forgetful functor from the simplicial category of diagrams to diagrams. -/
def CobordismGeneral.Models.SpaceDiagram.toDiagram (I : Type) [SmallCategory I] :
    SpaceDiagram.{u} I ⥤ I ⥤ SSet.{u} where
  obj X := X.diagram
  map f := f

namespace CobordismGeneral.CoherentLimits

open CobordismGeneral.Localisation (plainMap)
open CobordismGeneral.Models

variable {I : Type} [SmallCategory I] {P : Type} [SmallCategory P]

/-- The coherent functor of the map of nerves of a functor is the coherent functor of the
functor. -/
theorem CoherentFunctor.ofNerve_strict (V : P ⥤ SpaceDiagram I) :
    CoherentFunctor.ofNerve (plainMap P V ≫ CoherentNerve.ofNerve (SpaceDiagram I)) =
      CoherentFunctor.ofFunctor (V ⋙ SpaceDiagram.toDiagram I) := by
  rfl

end CobordismGeneral.CoherentLimits
