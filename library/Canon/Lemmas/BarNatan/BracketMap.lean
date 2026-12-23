/-
The chain map of a step of a movie as a chain map between two Khovanov brackets.
-/
import Canon.BarNatan.MovieMap
import Canon.Lemmas.BarNatan.BracketMapHom

/-!
# The chain map between two brackets with given entries

The chain map `BarNatan.bracketMap` between the Khovanov brackets of two oriented tangle diagrams
is built from entries that commute with the differentials.

* `BarNatan.MovieStep.map_eq_bracketHom`: the chain map of a step of a movie is the chain map
  `bracketHom` with the entries of the step.
-/

open CategoryTheory

namespace BarNatan

/-- The chain map of a step of a movie is the chain map `bracketHom` with the entries of the
step. -/
theorem MovieStep.map_eq_bracketHom {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State) :
    σ.map so so' = bracketHom X Y so so' σ.entry :=
  bracketMap_eq_bracketHom X Y so so' σ.entry σ.isChainMap_entry

end BarNatan
