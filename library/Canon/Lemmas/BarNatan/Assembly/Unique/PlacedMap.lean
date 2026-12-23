/-
Every movie placed into a larger diagram has the induced chain map.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.PlacedEntry
import Canon.FurtherNotions.FilledMovie

/-!
# The chain maps of placed movies

A movie of tangle diagrams is placed into a hole of a larger diagram in several ways, which differ
in the numberings of the crossings and curves.  All of them have the chain map that the larger
diagram induces from that of the given movie.

## Main results

* `BarNatan.TangleContext.IsPlaced.map_eq`: the chain maps of placed movies.
-/

namespace BarNatan.TangleContext

variable {s s' : List Bool} {E : TangleContext s s'} {X Y : OrientedTangleDiagram s}

/-- **The chain map of a placed movie.**  Every movie `M` that is the movie `m`, placed into the
free hole of `E`, has the chain map `D(Ψ, I, …, I)` that the planar arc diagram `D` of `E` induces
from the chain map `Ψ` of `m`. -/
theorem IsPlaced.map_eq {m : TangleMovie X Y} {M : TangleMovie (E.fill X) (E.fill Y)}
    (h : E.IsPlaced m M)
    (so : ∀ Z : OrientedTangleDiagram s', LinearOrder (Fin Z.numCrossings → Bool)) :
    M.map so = E.fillMap so m := by
  rw [TangleMovie.map, fillMap]
  congr 1
  exact h.entry_eq

end BarNatan.TangleContext
