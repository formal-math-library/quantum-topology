/-
Marked sliced diagrams of a knot, and the knots in bridge position that they draw.
-/
import Canon.Bridge.Proofs.BorderedKnot.SlabWordLink
import Canon.Lemmas.Links3.Proofs.BorderedKnot.LinkedWord

/-!
# Diagrams of a knot and bridge position

A marked sliced diagram is a diagram of a knot if its code is one.  In the terms of the source, it is
the projection of the knot to the plane, in bridge position: the crossings, maxima and minima have
different heights, and between these heights the picture has the rows of the diagram.
-/

open Diagram
open scoped Manifold

namespace BorderedKnot.MarkedSlicedDiagram

/-- **A marked sliced diagram is a diagram of the knots in bridge position which it draws.**  The
diagram `D` is a diagram of the oriented knot `K` in the 3-sphere exactly if `K` is isotopic to a
knot `T` of three-space whose projection is in bridge position and has, read upwards, the crossings,
maxima and minima of `D` with their directions. -/
theorem isDiagramOf_iff_exists_isMorseWord {D : MarkedSlicedDiagram}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    D.IsDiagramOf K ↔ ∃ T : TangleB 0 1, T.IsMorseWord D.slabWord ∧
      K.IsotopicB (Kontsevich.circleLink3 T).toSphere := by
  refine ⟨exists_isMorseWord_of_isDiagramOf, fun ⟨T, hW, hT⟩ => ?_⟩
  have hd := D.isRowDiagram
  obtain ⟨o, ho⟩ := hd.exists_orientation
  have hk := ((Published3.Links.BorderedKnot.isKnotDiagram_toPD_iff hd).2
    (hd.sameCycle_of_leaders D.oneComponent.le)).2
  have ho' : ∀ c i, o.out (c, i) = !Sliced.along D.dir
      ((Sliced.dartEnds D.word).getD (4 * c.val + i.val) (0, false, 0)) := fun c i => ho (c, i)
  exact ⟨o, ho', _, hT, PD.isDiagramOf_iff_represents.2 ⟨TangleB.drawnLink T,
    (Kontsevich.circleLink3 T).toPeriodOne.isIsotopic_move _, isProjectionOf_drawnLink hk o ho' hW⟩⟩

end BorderedKnot.MarkedSlicedDiagram
