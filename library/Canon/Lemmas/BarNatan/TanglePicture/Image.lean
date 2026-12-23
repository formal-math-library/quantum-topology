/-
Images of tangle diagrams under homeomorphisms of the plane.
-/
import Canon.Lemmas.BarNatan.TanglePicture.Basic
import Canon.Lemmas.Jordan.DiscReplace
import Canon.Lemmas.TopManifold.FlatChart

/-!
# Images of tangle diagrams

## Main definitions and results

* `BarNatan.TanglePicture.image`: the image of a tangle diagram under a homeomorphism of the plane
  that keeps the based disc.
* `BarNatan.TanglePicture.isotopic_image`: the end of an isotopy carries a diagram to an isotopic
  one.
* `BarNatan.isotopicB_of_fix`: homeomorphisms that move points of the open disc only.
-/

open Set Metric Topology
open TopManifold (HasFlatChartAt)

namespace BarNatan

/-- A homeomorphism of the plane that moves points of the open disc only is isotopic to the identity
and keeps the closed disc. -/
theorem isotopicB_of_fix {h : ℂ ≃ₜ ℂ} (hh : ∀ z ∉ ball 0 1, h z = z) :
    (Homeomorph.refl ℂ).IsotopicB h ∧ h '' closedBall 0 1 = closedBall 0 1 := by
  refine ⟨Jordan.isotopicB_of_forall_one_le_norm (S := fun _ => .refl ℂ) continuous_snd rfl
    (fun _ _ => rfl) fun z hz => hh z (by simpa using hz), Subset.antisymm ?_ fun z hz => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    by_contra h'
    exact h' (by rwa [h.injective (hh _ fun h => h' (ball_subset_closedBall h))])
  · refine ⟨h.symm z, by_contra fun h' => h' ?_, h.apply_symm_apply z⟩
    rwa [← hh _ fun h => h' (ball_subset_closedBall h), h.apply_symm_apply]

namespace TanglePicture

variable {k : ℕ} (D : TanglePicture k) {h : ℂ ≃ₜ ℂ}

private theorem image_sphere (hd : h '' closedBall 0 1 = closedBall 0 1) :
    h '' sphere 0 1 = sphere 0 1 := by
  rw [← frontier_closedBall _ one_ne_zero, h.image_frontier, hd]

private theorem image_ball (hd : h '' closedBall 0 1 = closedBall 0 1) :
    h '' ball 0 1 = ball 0 1 := by
  rw [← interior_closedBall _ one_ne_zero, h.image_interior, hd]

/-- The image of a tangle diagram under a homeomorphism of the plane that keeps the disc and its
base point. -/
def image (hd : h '' closedBall 0 1 = closedBall 0 1) (h1 : h 1 = 1) : TanglePicture k where
  curve := h '' D.curve
  crossings := h '' D.crossings
  overpasses := h '' D.overpasses
  isClosed_curve := h.isClosedMap _ D.isClosed_curve
  curve_subset := hd ▸ image_mono D.curve_subset
  encard_ends := by
    rw [← image_sphere hd, ← image_inter h.injective, h.injective.encard_image, D.encard_ends]
  one_notMem_curve := by
    rw [← h1, h.injective.mem_set_image]
    exact D.one_notMem_curve
  finite_crossings := D.finite_crossings.image h
  crossings_subset := image_ball hd ▸ image_mono D.crossings_subset
  hasFlatChartAt := by
    rw [← image_ball hd, ← image_inter h.injective]
    rintro _ ⟨p, hp, rfl⟩ hp'
    exact (D.hasFlatChartAt p hp fun h' => hp' ⟨p, h', rfl⟩).image_homeomorph h
  exists_axes := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, hpe, he, h'⟩ := D.exists_axes p hp
    refine ⟨h.symm.transOpenPartialHomeomorph e, by simpa using hpe, by simpa using he,
      fun z hz => ?_⟩
    simp only [h.image_eq_preimage_symm]
    exact h' _ hz
  exists_halfAxis := by
    rw [← image_sphere hd, ← image_inter h.injective]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, hpe, he, h'⟩ := D.exists_halfAxis p hp
    refine ⟨h.symm.transOpenPartialHomeomorph e, by simpa using hpe, by simpa using he,
      fun z hz => ?_⟩
    rw [← hd]
    simp only [h.image_eq_preimage_symm]
    exact h' _ hz

/-- The end of an isotopy carries a tangle diagram to an isotopic one. -/
theorem isotopic_image (hh : (Homeomorph.refl ℂ).IsotopicB h)
    (hd : h '' closedBall 0 1 = closedBall 0 1) (h1 : h 1 = 1) : D.Isotopic (D.image hd h1) :=
  ⟨h, hh, hd, h1, rfl, rfl, fun _ _ => .of_forall fun _ => h.injective.mem_set_image⟩

end TanglePicture

end BarNatan
