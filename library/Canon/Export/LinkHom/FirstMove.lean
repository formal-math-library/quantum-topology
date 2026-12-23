/-
First Reidemeister moves of oriented link diagrams, with the steps that undo them.
-/
import Canon.BarNatan.Movie

/-!
# First moves as steps of movies

A first Reidemeister move puts a curl into a strand inside a disk.  It is undone by taking the
curl out inside the same disk.

## Main definition

* `Export.IsFirstMove`: a step that makes a curl, with the step undoing it.
-/

open BarNatan

namespace Export

/-- The step `σ` **is a first Reidemeister move that puts in a curl, undone by `τ`**: inside some
disk of the diagram `σ` replaces a strand, directed either way, by the same strand with a curl, of
either crossing, and `τ` replaces it back in the same disk, everything outside being left alone.

See more: bar-natan-tangles-cobordisms p.30 ; clark-morrison-walker-functoriality p.18
Convention: the curl is on the later side, since the map that puts a curl in is given by a formula and the map that takes it out only as a homotopy inverse; the crossing of the curl comes first in the record, and a curl on the other side of its strand is this one with the base point of the disk moved. -/
inductive IsFirstMove :
    ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y → MovieStep Y X → Prop
  | curl {d : ℕ} {ss : Fin d → List Bool} (b a : Bool)
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
      (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
      (J : D.PieceRegion (withActive (OrientedTangleDiagram.strand a) T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.strand a) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.strand a) T))
      (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.strand a) T) J) {m' : ℕ}
      (J' : D.PieceRegion (withActive (OrientedTangleDiagram.kink b a) T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.kink b a) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.kink b a) T))
      (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.kink b a) T) J') :
      IsFirstMove (MovieStep.act D (.r1Inv b a) T J ν hJ J' ν' hJ')
        (MovieStep.act D (.r1 b a) T J' ν' hJ' J ν hJ)

end Export
