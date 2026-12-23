/-
The run to the placed cores on the side of the band stays off the rims of the two rectangles.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.BandMovedGroup
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImagePolygonsRun
import Canon.Lemmas.FloerApplications.HaydenSundberg.SafeRuns

/-!
# Off the rims to the placed cores

The moves from the polygons along the images on side `0` to the placed cores miss the sides of
the rectangles of the handle and of the band, so they stay in the complement of `pairRims`.

## Main results

* `FarFloer.HaydenSundberg.isRoundedWithin_bandMovedCores_of_imagePolygons`.
-/

open Set Knot Knot.PolygonChain
open scoped Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sides of the handle's rectangle in the finer unit. -/
def fineHandleRim : List (Point × Point) :=
  rectSides (-192000000000) 2204000000000 14170000000000 (-6000000000) 6000000000

/-- The sides of the band's rectangle in the finer unit. -/
def fineBandRim : List (Point × Point) :=
  rectSides 1338000000000 1884000000000 12970000000000 (-6000000000) 6000000000

set_option maxRecDepth 100000 in
/-- The moves on side `0` miss both rims. -/
theorem bandImage_safe : runSafe (fun A B C => clearOf fineHandleRim A B C &&
    clearOf fineBandRim A B C) bandImageSteps (imagePolygons 0 (-1)) = true :=
  runSafe_of_safeNow
    (fast := fun A B C =>
      andCase (clearFastB (-192000000000) 2204000000000 14170000000000 (-6000000000) 6000000000
          A B C)
        (clearFastB 1338000000000 1884000000000 12970000000000 (-6000000000) 6000000000 A B C))
    (fun A B C h => by
      simp only [andCase_eq, Bool.and_eq_true] at h ⊢
      exact ⟨clearOf_of_clearFastB (by norm_num) (by norm_num) h.1,
        clearOf_of_clearFastB (by norm_num) (by norm_num) h.2⟩)
    (by decide +kernel)

/-- **A link along the carried cores on side `0` is rounded by the placed cores off the rims.** -/
theorem isRoundedWithin_bandMovedCores_of_imagePolygons
    (hE : (polyLink 2 (1 / 4000000000) (imagePolygons 0 (-1))).Embedded)
    (hc : (polyLink 2 (1 / 4000000000) (imagePolygons 0 (-1))).carrier ⊆ pairRimsᶜ)
    {L : Link 𝓘(ℝ, E3) E3 2}
    (hL : IsRoundedWithin pairRimsᶜ (polyLink 2 (1 / 4000000000) (imagePolygons 0 (-1))) L) :
    IsRoundedWithin pairRimsᶜ (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores) L := by
  have hU : IsOpen pairRimsᶜ := ((BandMoved.isClosed_rectBoundary _ _ _ _ _).union
    (BandMoved.isClosed_rectBoundary _ _ _ _ _)).isOpen_compl
  have h := (IsRoundedWithin.of_run (s := (1 / 4000000000 : ℝ)) (by norm_num) hU
    (fun A B C hABC => by
      simp only [Bool.and_eq_true] at hABC
      rw [pairRims, compl_union]
      exact subset_inter
        (triangle_subset_compl_rectBoundary (by norm_num) hABC.1 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num))
        (triangle_subset_compl_rectBoundary (by norm_num) hABC.2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)))
    (n := 2) rfl hE hc bandImage_run bandImage_safe).2.2.2 L hL
  rwa [polyLink_finerState, one_div] at h

end FarFloer.HaydenSundberg
