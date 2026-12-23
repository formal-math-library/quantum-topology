/-
A system of circles carrying the resolutions of a planar code.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.UpperSheets
import Canon.Lemmas.Diagram.Picture.Existence
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.BentCubeSystem
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripDiagramCrossings
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripModelExists
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripKeptSquares

/-!
# The system of a planar code

A picture of a planar code gives a layout of bridge data.  The circles of the layout in a double
cover have a smooth model, in which each crossing has a square with a crosscut over the bend, and
every smoothing is a diagram on the changed system.

## Main results

* `FloerAnalysis.BDC.exists_cubeSystem`: the system.
-/

open Diagram Canon.Floer.Heegaard BranchedCover

noncomputable section

namespace FloerAnalysis.BDC

/-- **A planar code without free loops has a system carrying all resolutions.** -/
theorem exists_cubeSystem {E : PD} (hl : E.loops = 0) (hE : E.IsPlanar) [Nonempty E.Crossing] :
    Nonempty (CubeSystem E) := by
  obtain ⟨path, hpath⟩ := hE.exists_isPicture hl
  obtain ⟨g, L, q, h⟩ := exists_isPictured hpath
  have hy : (-1 / 5 : ℝ) ∈ Set.Ioo (-(2 / 5)) 0 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Y, _, _, π, hπ⟩ := h.exists_isDoubleBranchedCover hy fun _ => none
  rw [L.carrier_smoothedData_none hy] at hπ
  obtain ⟨s, hs, hne, hall⟩ := L.data.exists_upperSheets hπ
  let root : E.Crossing := Classical.arbitrary _
  obtain ⟨α, β, hc, hD, hcross, hα, hβ, hover⟩ :=
    L.exists_stripDiagram (root := root) hπ hs hne hall
  obtain ⟨H, ι, hM, hhand⟩ := L.exists_isModel hπ hs hne hall hc hD hcross fun c =>
    StripLayout.exists_positive_place h.picture c (h.scale c).1.1 (h.scale c).2.1 (h.place_eq c)
  obtain ⟨K, hK⟩ := hM.exists_isBentCut hπ hs hne hall hc hover hα hβ hhand hy
  exact ⟨{
    diagram := H
    squares := K
    isDiagram := fun S t => hK.exists_isDiagram h hπ hM hover hD.lower_disjoint S t
    cover := fun S t R hR o' n Lk hLk =>
      hK.cover h hπ hM hover hD.lower_disjoint S t R hR o' Lk hLk }⟩

end FloerAnalysis.BDC

end
