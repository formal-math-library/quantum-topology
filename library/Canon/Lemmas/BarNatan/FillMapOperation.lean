/-
The chain map of a movie placed into a larger diagram, by the operation on formal complexes.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.PlacedEntry
import Canon.Lemmas.BarNatan.OperationActEntry
import Canon.FurtherNotions.FilledMovie

/-!
# The chain map of a placed movie is the value of the planar operation

A planar arc diagram with tangle diagrams in all holes but one makes of the chain map of a movie in
the free hole a chain map between the brackets of the composite diagrams,
`BarNatan.TangleContext.fillMap`.  It is the value of the operation of the planar arc diagram on
formal complexes at this chain map and at the identities in the other holes, and it is the chain map
of every movie of the composite diagrams that arises by placing the given one.

## Main results

* `BarNatan.TangleContext.fillMap_eq_complexOperationMap`: the value of the operation on complexes.
* `BarNatan.TangleContext.IsPlaced.map_eq_fillMap`: the chain map of a placed movie.
-/

open CategoryTheory

namespace BarNatan.TangleContext

variable {s s' : List Bool} {E : TangleContext s s'} {X Y : OrientedTangleDiagram s}

variable (E) in
/-- **The chain map `D(Ψ, I, …, I)` is the value of the operation of `D` on formal complexes** at
the chain map `Ψ` of a movie in the free hole and at the identities of the brackets in the other
holes, the brackets of the composite diagrams being identified with the complexes that `D` makes of
the brackets of the pieces. -/
theorem fillMap_eq_complexOperationMap
    (so : ∀ {s : List Bool} (X : OrientedTangleDiagram s), LinearOrder X.State)
    (m : TangleMovie X Y) :
    E.fillMap (fun Z => so Z) m =
      (E.arcs.compositeBracketIso so E.piece X (E.region X) (E.seam X) (E.isRegionGluing X)).inv ≫
        complexOperationMap
            (E.arcs.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp
              E.arcs.toPlanarArcCode.isRegions.1)
            (actSlotMap so E.piece Y (m.map fun Z => so Z)) ≫
          (E.arcs.compositeBracketIso so E.piece Y (E.region Y) (E.seam Y)
            (E.isRegionGluing Y)).hom :=
  E.arcs.bracketMap_tangleActEntry_eq_complexOperationMap so E.piece (E.region X) (E.seam X)
    (E.isRegionGluing X) Y (E.region Y) (E.seam Y) (E.isRegionGluing Y) m.entry m.isChainMap_entry

/-- **The chain map of every placed movie** is the one that the planar arc diagram makes of the
chain map of the movie in its free hole. -/
theorem IsPlaced.map_eq_fillMap {m : TangleMovie X Y} {M : TangleMovie (E.fill X) (E.fill Y)}
    (h : E.IsPlaced m M)
    (so : ∀ Z : OrientedTangleDiagram s', LinearOrder (Fin Z.numCrossings → Bool)) :
    M.map so = E.fillMap so m := by
  rw [TangleMovie.map, fillMap]
  congr 1
  exact h.entry_eq

end BarNatan.TangleContext
