/-
Checked runs from the polygons along the carried cores to triangles.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ArchImageRun
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.BandImageRun
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairFraming

/-!
# The class of the polygons along the carried cores

Checked triangle moves carry the polygons along the images of the lower parallels, in a twenty
thousand times finer unit, to the placed cores on side `0` and to two triangles on side `1`.  So
links in the class of the first polygons are in the class of one of these two.

## Main results

* `FarFloer.HaydenSundberg.isRoundedBy_cores_of_imagePolygons`.
-/

open Knot Knot.PolygonChain
open scoped Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **Links along the carried cores are in the class of the placed cores or of the triangles.** -/
theorem isRoundedBy_cores_of_imagePolygons (s : Fin 2)
    (hE : (polyLink 2 (1 / 4000000000) (imagePolygons s (-1))).Embedded)
    {L : Link 𝓘(ℝ, E3) E3 2}
    (hL : IsRoundedBy (polyLink 2 (1 / 4000000000) (imagePolygons s (-1))) L) :
    IsRoundedBy (polyLink 2 (1 / 200000) bandMovedCores) L ∨
      IsRoundedBy (polyLink 2 (1 / 200000) archMovedTriangles) L := by
  fin_cases s
  · exact Or.inl (polyLink_finerState bandMovedCores ▸
      (spec_of_run (n := 2) (by norm_num) rfl hE bandImage_run).2.2 L hL)
  · exact Or.inr (polyLink_finerState archMovedTriangles ▸
      (spec_of_run (n := 2) (by norm_num) rfl hE archImage_run).2.2 L hL)

end FarFloer.HaydenSundberg
