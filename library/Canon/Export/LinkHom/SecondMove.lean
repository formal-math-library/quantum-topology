/-
Second Reidemeister moves of oriented link diagrams, with the steps that undo them.
-/
import Canon.BarNatan.Movie

/-!
# Second moves as steps of movies

A second Reidemeister move pokes one strand under another inside a disk, making a bigon with two
crossings.  It is undone by pulling the strands apart inside the same disk.

## Main definition

* `Export.IsSecondMove`: a step that makes a bigon, with the step undoing it.
-/

open BarNatan

namespace Export

/-- The step `σ` **is a second Reidemeister move that makes a bigon, undone by `τ`**: inside some
disk of the diagram `σ` replaces two strands that do not meet, directed in any way, by the same
strands crossing twice, one over the other at both crossings, and `τ` replaces them back in the
same disk, everything outside being left alone.

See more: clark-morrison-walker-functoriality p.19 ; bar-natan-tangles-cobordisms p.30
Convention: the two crossings of the bigon come first in the record, as in every step of a movie, and the bigon is on the later side; the other positions in the disk are this one with the base point of the disk moved. -/
inductive IsSecondMove :
    ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y → MovieStep Y X → Prop
  | poke {d : ℕ} {ss : Fin d → List Bool} (a c : Bool)
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
      (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
      (J : D.PieceRegion (withActive (OrientedTangleDiagram.parallel a c) T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.parallel a c) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.parallel a c) T))
      (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.parallel a c) T) J) {m' : ℕ}
      (J' : D.PieceRegion (withActive (OrientedTangleDiagram.bigon a c) T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.bigon a c) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.bigon a c) T))
      (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.bigon a c) T) J') :
      IsSecondMove (MovieStep.act D (.r2Inv a c) T J ν hJ J' ν' hJ')
        (MovieStep.act D (.r2 a c) T J' ν' hJ' J ν hJ)

end Export
