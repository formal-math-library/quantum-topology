/-
Third Reidemeister moves of oriented link diagrams, with the steps that undo them.
-/
import Canon.BarNatan.Movie

/-!
# Third moves as steps of movies

A third Reidemeister move slides a strand across the crossing of two others inside a disk.  Its
variations differ in the heights of the three strands and in their directions, and each is undone
by the slide back inside the same disk.

## Main definition

* `Export.IsThirdMove`: a step that is a third move at given heights, with the step undoing it.
* `Export.triangleLeftOfLowest`: on which side of the lowest strand the triangle lies.
-/

open BarNatan

namespace Export

/-- Whether the triangle in `OrientedTangleDiagram.triangle h a b c` is on the left of the
directed strand of least height.  That triangle is on the side of strand `1` that is the left one
iff `b`, and on the sides of the strands `0` and `2` that are the left ones iff `a`, `c` are
false.  In `OrientedTangleDiagram.triangle' h a b c` it is on the opposite side of every strand. -/
def triangleLeftOfLowest (h : Equiv.Perm (Fin 3)) (a b c : Bool) : Bool :=
  ![!a, b, !c] (h.symm 0)

/-- The step `σ` **is a third Reidemeister move with the heights `h`, undone by `τ`**: inside some
disk of the diagram `σ` replaces three strands around a triangle, lying at the heights `h 0`,
`h 1`, `h 2` and directed in any way, by the same strands with one slid across the crossing of the
other two, the triangle lying to the left of the lowest strand before `σ` and to the right of it
afterwards, and `τ` replaces them back in the same disk, everything outside being left alone.

See more: clark-morrison-walker-functoriality p.24 ; clark-morrison-walker-functoriality p.18
See more: bar-natan-tangles-cobordisms p.30
Convention: the order of the crossings that p.24 fixes is that of its chain maps; other orders are had by the reorderings of p.18, here steps of their own. The triangle's crossings come first, by the strand pairs 01, 02, 12. As on p.24 `σ` starts with the triangle left of the lowest strand; `τ` undoes it. Variations are told apart by the heights and directions of the strands, not by names. -/
inductive IsThirdMove (h : Equiv.Perm (Fin 3)) :
    ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y → MovieStep Y X → Prop
  | slide {d : ℕ} {ss : Fin d → List Bool} (a b c : Bool)
      (side : triangleLeftOfLowest h a b c = true)
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
      (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
      (J : D.PieceRegion (withActive (OrientedTangleDiagram.triangle h a b c) T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.triangle h a b c) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.triangle h a b c) T))
      (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.triangle h a b c) T) J) {m' : ℕ}
      (J' : D.PieceRegion (withActive (OrientedTangleDiagram.triangle' h a b c) T) → Fin m')
      (ν' : Fin (Fintype.card
          (D.SeamLoop (withActive (OrientedTangleDiagram.triangle' h a b c) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.triangle' h a b c) T))
      (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.triangle' h a b c) T) J') :
      IsThirdMove h (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ')
        (MovieStep.act D (.r3Inv h a b c) T J' ν' hJ' J ν hJ)
  | slideBack {d : ℕ} {ss : Fin d → List Bool} (a b c : Bool)
      (side : triangleLeftOfLowest h a b c = false)
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
      (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
      (J : D.PieceRegion (withActive (OrientedTangleDiagram.triangle h a b c) T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.triangle h a b c) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.triangle h a b c) T))
      (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.triangle h a b c) T) J) {m' : ℕ}
      (J' : D.PieceRegion (withActive (OrientedTangleDiagram.triangle' h a b c) T) → Fin m')
      (ν' : Fin (Fintype.card
          (D.SeamLoop (withActive (OrientedTangleDiagram.triangle' h a b c) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.triangle' h a b c) T))
      (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.triangle' h a b c) T) J') :
      IsThirdMove h (MovieStep.act D (.r3Inv h a b c) T J' ν' hJ' J ν hJ)
        (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ')

end Export
