/-
The chain map that a planar arc diagram makes of the chain map of a movie of tangle diagrams.
-/
import Canon.BarNatan.TangleIsotopy
import Canon.BarNatan.TangleMovieMap

/-!
# Chain maps of movies inside larger diagrams

The operation of a planar arc diagram `D` on complexes of cobordisms takes also chain maps: with the
chain map `Ψ` of a movie of tangle diagrams in one hole of `D` and the identities of the brackets of
tangle diagrams in the others, `D(Ψ, I, …, I)` is a chain map between the brackets of the composite
diagrams.

## Main definitions

* `BarNatan.TangleContext.fillMap`: the chain map `D(Ψ, I, …, I)`.
-/

open CategoryTheory

namespace BarNatan

/-- The **chain map `D(Ψ, I, …, I)`** between the brackets of the composite diagrams with `X` and
with `Y` in the free hole of the planar arc diagram `D` of `E`, where `Ψ` is the chain map of the
movie `m` from `X` to `Y` and the `I` are the identities of the brackets of the tangle diagrams in
the other holes.  It is the value of the operation of `D` on formal complexes at `Ψ` and these
identities (`BarNatan.TangleContext.fillMap_eq_complexOperationMap`), and the chain map of every
movie of the composite diagrams that arises by placing `m` into `E`
(`BarNatan.TangleContext.IsPlaced.map_eq_fillMap`).  The crossings of every composite diagram are
ordered by their numbers and the states of the composite diagram `Z` by `so Z`.

See more: bar-natan-tangles-cobordisms p.24
See more: bar-natan-tangles-cobordisms p.33 -/
noncomputable def TangleContext.fillMap {s s' : List Bool} (E : TangleContext s s')
    (so : ∀ Z : OrientedTangleDiagram s', LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram s} (m : TangleMovie X Y) :
    (toKob s'.length).obj (khovanovBracket (E.fill X) Fin.instLinearOrder (so (E.fill X))) ⟶
      (toKob s'.length).obj (khovanovBracket (E.fill Y) Fin.instLinearOrder (so (E.fill Y))) :=
  bracketMap (E.fill X) (E.fill Y) (so (E.fill X)) (so (E.fill Y)) (E.fillEntry m.entry)
    (E.arcs.isChainMap_tangleActEntry m.entry E.piece (E.region X) (E.seam X) (E.isRegionGluing X)
      (E.region Y) (E.seam Y) (E.isRegionGluing Y) m.isChainMap_entry)

end BarNatan
