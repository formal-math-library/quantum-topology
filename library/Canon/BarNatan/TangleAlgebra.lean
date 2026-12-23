/-
The oriented planar algebra of oriented tangles.
-/
import Canon.BarNatan.OrientedTangle
import Canon.BarNatan.PlanarAlgebra

/-!
# The planar algebra of oriented tangles

The oriented tangles in based disks form an oriented planar algebra: an oriented planar arc
diagram sends oriented tangles, one for every hole, to the oriented tangle drawn by the diagram
obtained by placing diagrams of the tangles into its holes.

## Main definitions

* `BarNatan.OrientedTangle.IsPlanarAlgebra`: an oriented planar algebra on the sets of oriented
  tangles is the oriented planar algebra of oriented tangles.
-/

namespace BarNatan

/-- The oriented planar algebra `C` on the sets `OrientedTangle s` of oriented tangles is **the
oriented planar algebra of oriented tangles**: the oriented planar arc diagram with a record `D`
sends the oriented tangles drawn by diagrams `T i`, one for every hole, to the oriented tangle
drawn by the diagram obtained by placing `T i` into the hole `i`, for every `i`
(`BarNatan.OrientedPlanarArcCode.composite`, its regions and its closed curves being numbered in
any way).  Every oriented planar arc diagram has a record, every oriented tangle is drawn by a
diagram, and the regions and the closed curves of a composite diagram can always be numbered, so
this determines the operations of `C`.

See more: bar-natan-tangles-cobordisms p.23
Convention: the oriented planar algebra of the sets T(s) of oriented tangles is stated as a property of an oriented planar algebra on these sets, which exactly one has: its operations place diagrams of the tangles into the holes of the diagram. -/
def OrientedTangle.IsPlanarAlgebra (C : OrientedPlanarAlgebra OrientedTangle) : Prop :=
  ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s)
    (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J),
    C.op (OrientedPlanarArcDiagram.mk D) (fun i => OrientedTangle.mk (T i)) =
      OrientedTangle.mk (D.composite T J ν hJ)

end BarNatan
