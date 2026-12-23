/-
The classes and linking integrals of the placed cores.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImageClasses
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImagePolygonsRun
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PlacedCores

/-!
# The classes of the placed cores

The placed cores are isotopic to the images of a parallel under the map of the profiles, these
are in the class of the polygons along them, and checked runs lead from there to the polygons of
the cores or to two triangles.  So each placed pair of cores is in the class of one of these two,
and a placed core does not link its placed parallel.

## Main results

* `FarFloer.HaydenSundberg.isRoundedBy_placedCores`.
* `FarFloer.HaydenSundberg.linkingIntegral_placedCores`.
-/

open Set Function Knot Knot.PolygonChain
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **The placed cores are in the class of their polygons.** -/
theorem isRoundedBy_placedCores {s : Fin 2}
    {Λ : Link 𝓘(ℝ, E3) E3 2} (hΛ : ∀ i t, Λ i t = pairPlacement s (pairCore i t)) :
    IsRoundedBy (polyLink 2 (1 / 200000) bandMovedCores) Λ ∨
      IsRoundedBy (polyLink 2 (1 / 200000) archMovedTriangles) Λ := by
  obtain ⟨L, hL, hiso⟩ := exists_profileLink_placedCores hΛ
  exact (isRoundedBy_cores_of_imagePolygons s (embedded_imagePolygons s (by norm_num))
    (isRoundedBy_imagePolygons s L hL)).imp (·.trans_isotopic hiso.symm)
      (·.trans_isotopic hiso.symm)

/-- **A placed core and its placed parallel have linking integral zero.** -/
theorem linkingIntegral_placedCores (s i : Fin 2) :
    linkingIntegral (fun t => pairPlacement s (pairCore i t))
      (fun t => pairPlacement s (pairCore i t + pairCoreField)) = 0 := by
  rw [linkingIntegral_placedCores_eq]
  exact linkingIntegral_profilePlace_parallels s i

end FarFloer.HaydenSundberg

end
