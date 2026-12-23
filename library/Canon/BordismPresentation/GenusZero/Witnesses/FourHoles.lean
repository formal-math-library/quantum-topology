/-
The standard four-holed sphere as a set of the plane.
-/
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Surface.LegoGraph.Witnesses.FusionMove

/-!
# The standard four-holed sphere

* `BordismPresentation.GenusZero.isPreconnected_openHoledDisc_four`: the open part is connected.
* `BordismPresentation.GenusZero.mem_four_iff`, `mem_four_rim_iff`: the closed part and its rim.
* `BordismPresentation.GenusZero.mirror_conj_and_im`, `image_mirror_standardSeams`: the mirror
  respects conjugation and the standard seams.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

open Surface.Planar

/-- The open four-holed sphere is connected. -/
theorem isPreconnected_openHoledDisc_four :
    IsPreconnected (Planar.openHoledDisc 4 Planar.fourHoles) := by
  have h := (Markings.isConnected_of_isCutComponent
    (FusionWitness.isPieceChart_whole (V := FusionWitness.eSurface.markedPoints)
      Subset.rfl).2.2.1).isPreconnected.image Subtype.val continuous_subtype_val.continuousOn
  rwa [← FusionWitness.inner_eq,
    FusionWitness.lift_image FusionWitness.sphere4.inner_subset_carrier,
    Subtype.image_preimage_coe,
    inter_eq_right.2 FusionWitness.sphere4.inner_subset_carrier, FusionWitness.inner_eq] at h

/-- The closed standard four-holed sphere in terms of the four distances. -/
theorem mem_four_iff {z : ℂ} :
    z ∈ holedDisc 4 fourHoles ↔
      ‖z‖ ≤ 4 ∧ 1 / 2 ≤ ‖z + 2‖ ∧ 1 / 2 ≤ ‖z‖ ∧ 1 / 2 ≤ ‖z - 2‖ := by
  simp [holedDisc, fourHoles, dist_eq_norm]

/-- The part of the four-holed sphere on its four circles. -/
theorem mem_four_rim_iff {z : ℂ} :
    z ∈ holedDisc 4 fourHoles \ openHoledDisc 4 fourHoles ↔
      ‖z‖ = 4 ∨ ‖z + 2‖ = 1 / 2 ∨ ‖z‖ = 1 / 2 ∨ ‖z - 2‖ = 1 / 2 := by
  have t1 : ‖z‖ ≤ ‖z + 2‖ + 2 := by simpa using norm_sub_le (z + 2) 2
  have t2 : ‖z‖ ≤ ‖z - 2‖ + 2 := by simpa using norm_add_le (z - 2) 2
  have t3 : 2 ≤ ‖z + 2‖ + ‖z‖ := by simpa using norm_sub_le (z + 2) z
  have t4 : 2 ≤ ‖z - 2‖ + ‖z‖ := by simpa using norm_sub_le z (z - 2) |>.trans_eq (add_comm _ _)
  have t5 : 4 ≤ ‖z + 2‖ + ‖z - 2‖ := by
    have h := norm_sub_le (z + 2) (z - 2)
    rwa [show z + 2 - (z - 2) = (4 : ℂ) by ring, Complex.norm_ofNat] at h
  rw [mem_sdiff, mem_four_iff, FusionWitness.mem_openHoledDisc_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h⟩
    by_contra hc
    simp only [not_or] at hc
    exact h ⟨lt_of_le_of_ne h1 hc.1, lt_of_le_of_ne h2 (Ne.symm hc.2.1),
      lt_of_le_of_ne h3 (Ne.symm hc.2.2.1), lt_of_le_of_ne h4 (Ne.symm hc.2.2.2)⟩
  · rintro (h | h | h | h) <;>
      refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun h' => ?_⟩ <;>
      linarith [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]

/-- The mirror commutes with conjugation and keeps the imaginary part. -/
theorem mirror_conj_and_im (z : ℂ) :
    mirror (conj z) = conj (mirror z) ∧ (mirror z).im = z.im := by
  simp [mirror]

/-- The mirror maps the standard seams of the pair of pants onto themselves. -/
theorem image_mirror_standardSeams :
    (fun A => mirror '' A) '' standardSeams = standardSeams := by
  have h : ∀ u v : ℂ, mirror '' segment ℝ u v = segment ℝ (mirror u) (mirror v) := fun u v => by
    rw [← FusionWitness.coe_mirrorEquiv]
    exact image_segment ℝ FusionWitness.mirrorEquiv.toLinearEquiv.toLinearMap.toAffineMap u v
  simp only [standardSeams, image_insert_eq, image_singleton, h, FusionWitness.mirror_leftPoint,
    FusionWitness.mirror_rightPoint, FusionWitness.mirror_outerPoint]
  rw [segment_symm ℝ rightPoint leftPoint, pair_comm]

end BordismPresentation.GenusZero
