/-
The chain maps that the Khovanov bracket attaches to the movies of tangle diagrams.
-/
import Canon.Lemmas.BarNatan.Ends.Movie

/-!
# The Khovanov bracket on movies of tangle diagrams

A movie of tangle diagrams with the same ends induces a chain map between the Khovanov brackets of
its first and of its last frame, as a movie of link diagrams does.

## Main definitions

* `BarNatan.TangleMovie.map`: the chain map of a movie of tangle diagrams.
-/

open CategoryTheory

namespace BarNatan

/-- The **chain map of a movie of tangle diagrams** between the Khovanov brackets of its first and
of its last frame, regarded within `Kob`: the chain map whose entries are those of the movie.  That
these entries commute with the differentials is the theorem `BarNatan.TangleMovie.isChainMap_entry`,
proved for every movie.  The crossings of every record are ordered by their numbers and the states
of the record `Z` by `so Z`.  The map is what remains, when the embedding is forgotten, of a chain
map between complexes of cobordisms embedded in the cylinder over the disk, which consists of the
surfaces that one sees in the steps of the movie (`BarNatan.exists_diskTangleMovieMap`).

See more: bar-natan-tangles-cobordisms p.33
See more: bar-natan-tangles-cobordisms p.30 -/
noncomputable def TangleMovie.map {s : List Bool}
    (so : ∀ Z : OrientedTangleDiagram s, LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram s} (m : TangleMovie X Y) :
    (toKob s.length).obj (khovanovBracket X Fin.instLinearOrder (so X)) ⟶
      (toKob s.length).obj (khovanovBracket Y Fin.instLinearOrder (so Y)) :=
  bracketMap X Y (so X) (so Y) m.entry m.isChainMap_entry

end BarNatan
