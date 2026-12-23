import Canon.Lemmas.Diagram.CutCable
import Canon.Lemmas.Diagram.CablePlanar
import Canon.Lemmas.Tangle.CutOpenCounts
import Canon.Lemmas.Tangle.CutOpenFaces
import Canon.Lemmas.Tangle.CutOpenPlanar

/-!
# The cut cable of a planar diagram is planar

The blackboard cable of a planar oriented diagram, cut open along the parallel copies of an arc
at a dart where the strand leaves its crossing, is a planar tangle code
(`Diagram.PD.IsPlanar.cableCutOpen`): the cable is planar, the cut adds one vertex, one arc for each
copy and one face between any two neighbouring copies, and it does not disconnect anything.
Hence every resolution of the cut cable pairs its end points without crossings.
-/

namespace Diagram

namespace PD

open StateCircles

/-- **The cut cable of a planar diagram is planar.**  Let `D` be a planar oriented diagram and
`d₀` a dart at which the strand leaves its crossing.  The cable of `D` with `k` copies of every
component, cut open along the parallel copies of the arc at `d₀`, is a planar tangle code: it
can be drawn in the strip with the `k` bottom and the `k` top points in their order. -/
theorem IsPlanar.cableCutOpen {D : PD} (hD : D.IsPlanar) (o : D.Orientation) (d₀ : D.Dart)
    (ho : o.out d₀ = true) (k : ℕ) : (D.cableCutOpen o d₀ k).IsPlanar := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : (D.cable fun _ => 0).numCrossings = 0 := by
      rw [D.numCrossings_cable_const]
      ring
    have hempty : IsEmpty (D.cableCutOpen o d₀ 0).Dart := by
      refine ⟨fun d => ?_⟩
      rcases d with d | d | d
      · have h1 : (d.1 : ℕ) < (D.cable fun _ => 0).numCrossings := d.1.isLt
        omega
      · exact d.elim0
      · exact d.elim0
    exact TangleB.RawPD.isPlanar_of_isEmpty _
  · exact (hD.cable_const k).cutOpen_of_counts _ _ hk
      ((D.cable fun _ => k).numCycles_rotPerm_cutOpen _ _ hk)
      ((D.cable fun _ => k).numCycles_edgePerm_cutOpen _ _)
      ((D.cable fun _ => k).numCycles_face_cutOpen_model D.isBase o.out_edge
        (D.out_smooth_false_smooth_true o) (D.cableEquiv k) (D.cableEquiv_edge k)
        (D.cableEquiv_rotPerm_mul_edgePerm k) d₀ ho _ _)
      ((D.cable fun _ => k).numPieces_cutOpen_le _ _)

end PD

end Diagram
