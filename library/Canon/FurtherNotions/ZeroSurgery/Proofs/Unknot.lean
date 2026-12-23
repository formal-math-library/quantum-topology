/-
The zero surgery on the unknot, and its spanning disc.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.SurgerySpace
import Canon.Lemmas.Knot.FibreGroup
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.OpenBookFibration
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.Solvable.ZeroSurgeryUnique
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Surgery.UnknotSurgery

/-!
# The zero surgery on the unknot

Every zero surgery on a knot isotopic to the unknot is `S¹ × S²`, and the knot has a disc as a
fibre surface.

## Main results

* `ComparisonTheorems.ZeroSurgery.exists_isFibreSurface_disc_of_isotopicB_unknot`
* `ComparisonTheorems.ZeroSurgery.nonempty_homeomorph_circle_prod_sphere_of_isotopicB_unknot`
-/

open Metric Knot
open scoped Manifold

namespace ComparisonTheorems.ZeroSurgery

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot isotopic to the unknot has a disc as a fibre surface. -/
theorem exists_isFibreSurface_disc_of_isotopicB_unknot (h : K.IsotopicB unknot.toSphere) :
    ∃ F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsFibreSurface K F ∧ Surface.IsOfType F 0 1 0 := by
  obtain ⟨Φ, -, -, hΦ⟩ := exists_diffeomorph_isSeifertSurface_iff_sphere h.symm
  have hF := OpenBook.isFibreSurface_page 1
  exact ⟨_, hΦ _ hF, hF.isOfType_zero_unknot.of_homeomorph (Φ.toHomeomorph.image _)⟩

/-- The zero surgery on a knot isotopic to the unknot is `S¹ × S²`. -/
theorem nonempty_homeomorph_circle_prod_sphere_of_isotopicB_unknot
    (h : K.IsotopicB unknot.toSphere) {T : Tube K} (hT : T.IsZeroFramed) {W : Type*}
    [TopologicalSpace W] (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) :
    Nonempty (W ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere] at h
  obtain ⟨Φ, rfl⟩ := h.symm.exists_mapDiffeo_sphere
  have hT' : ((SphereTube.tube 0).mapDiffeo Φ).IsZeroFramed :=
    (Tube.isZeroFramed_mapDiffeo_iff _ Φ).2 ((SphereTube.tube_isZeroFramed_iff 0).2 rfl)
  obtain ⟨e⟩ := Tube.nonempty_homeomorph_of_isZeroFramed hT hT' T.isDehnSurgery_zeroSurgerySpace
    ((Manifold3.isDehnSurgery_iff_of_homeomorph Φ.toHomeomorph
      (fun i x => Tube.mapDiffeo_apply _ Φ i x) _ _ _).2 Surgery.Unknot.isDehnSurgery_tube_zero)
  obtain ⟨f⟩ := hW.nonempty_homeomorph T.isDehnSurgery_zeroSurgerySpace
  exact ⟨f.trans e⟩

end ComparisonTheorems.ZeroSurgery
