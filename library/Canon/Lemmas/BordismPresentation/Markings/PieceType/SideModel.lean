/-
The three sides of the standard pair of pants, read on one annulus.
-/
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Surface.PantsSurface
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# The sides of the standard pair of pants

The maps `w ↦ 2 / w`, `w ↦ -1 + w / 2`, `w ↦ 1 + w / 2` are holomorphic, carry the unit circle
onto the three circles of the standard pair of pants and the annulus `1 < |w| ≤ 61/50` into its
interior, with disjoint images.

## Main definitions

* `BordismPresentation.Markings.sideModel k`: the three maps.
* `BordismPresentation.Markings.band`, `BordismPresentation.Markings.closedBand`: the annuli.
-/

open Set Metric Filter
open scoped Topology

noncomputable section

namespace BordismPresentation.Markings

open Surface

/-- The side `k` of the standard pair of pants, read on the annulus outside the unit circle:
`k = 0` is the outer circle, `k = 1` the left and `k = 2` the right hole. -/
def sideModel : Fin 3 → ℂ → ℂ :=
  ![fun w => 2 / w, fun w => -1 + w / 2, fun w => 1 + w / 2]

/-- The open annulus `1 < |w| < 6/5`. -/
def band : Set ℂ := {w | 1 < ‖w‖ ∧ ‖w‖ < 6 / 5}

/-- The closed annulus `1 ≤ |w| ≤ 61/50`, with some room beyond the radius `6/5`. -/
def closedBand : Set ℂ := {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 61 / 50}

/-- The open annulus lies in the closed one. -/
theorem band_subset_closedBand : band ⊆ closedBand := fun _ hw =>
  ⟨hw.1.le, hw.2.le.trans (by norm_num)⟩

/-- The closed annulus avoids the origin. -/
theorem ne_zero_of_mem_closedBand {w : ℂ} (hw : w ∈ closedBand) : w ≠ 0 := by
  rintro rfl
  exact absurd hw.1 (by norm_num)

/-- The closed annulus is compact. -/
theorem isCompact_closedBand : IsCompact closedBand :=
  (isCompact_closedBall (0 : ℂ) (61 / 50)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun _ hw => mem_closedBall_zero_iff.2 hw.2

/-- The unit circle lies in the closed annulus. -/
theorem sphere_subset_closedBand : sphere (0 : ℂ) 1 ⊆ closedBand := fun w hw => by
  rw [mem_sphere_zero_iff_norm] at hw
  exact ⟨hw.ge, hw.le.trans (by norm_num)⟩

/-- The sides are continuous off the origin. -/
theorem continuousOn_sideModel (k : Fin 3) : ContinuousOn (sideModel k) {0}ᶜ := by
  fin_cases k
  · exact continuousOn_const.div continuousOn_id fun w hw => hw
  · exact (Continuous.continuousOn (by fun_prop) : ContinuousOn (fun w : ℂ => -1 + w / 2) _)
  · exact (Continuous.continuousOn (by fun_prop) : ContinuousOn (fun w : ℂ => 1 + w / 2) _)

/-- The sides are injective. -/
theorem injective_sideModel (k : Fin 3) : Function.Injective (sideModel k) := by
  fin_cases k <;> intro a b h <;> simp [sideModel, div_eq_mul_inv] at h <;> exact h

/-- The sides preserve orientation off the origin. -/
theorem isOrientationPreservingAt_sideModel (k : Fin 3) {w : ℂ} (hw : w ≠ 0) :
    IsOrientationPreservingAt (sideModel k) w := by
  have hev : ∀ᶠ y in 𝓝 w, ContinuousAt (sideModel k) y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with y hy
    exact (continuousOn_sideModel k).continuousAt (isOpen_compl_singleton.mem_nhds hy)
  fin_cases k
  · refine Complex.isOrientationPreservingAt_of_hasDerivAt (c := -2 / w ^ 2) ?_ ?_ hev
    · simpa [sideModel, div_eq_mul_inv] using (hasDerivAt_inv hw).const_mul (2 : ℂ)
    · simp [hw]
  · refine Complex.isOrientationPreservingAt_of_hasDerivAt (c := 1 / 2) ?_ (by norm_num) hev
    simpa [sideModel] using ((hasDerivAt_id w).div_const 2).const_add (-1 : ℂ)
  · refine Complex.isOrientationPreservingAt_of_hasDerivAt (c := 1 / 2) ?_ (by norm_num) hev
    simpa [sideModel] using ((hasDerivAt_id w).div_const 2).const_add (1 : ℂ)

/-- The distance from the centre of the outer circle along the outer side. -/
theorem norm_sideModel_zero (w : ℂ) : ‖sideModel 0 w‖ = 2 / ‖w‖ := by
  simp [sideModel]

/-- The distance from the left centre along the left side. -/
theorem norm_sideModel_one (w : ℂ) : ‖sideModel 1 w + 1‖ = ‖w‖ / 2 := by
  simp [sideModel]

/-- The distance from the right centre along the right side. -/
theorem norm_sideModel_two (w : ℂ) : ‖sideModel 2 w - 1‖ = ‖w‖ / 2 := by
  simp [sideModel]

/-- Membership in the closed standard pair of pants. -/
theorem mem_closedPants {z : ℂ} : z ∈ Planar.holedDisc 2 Planar.pantsHoles ↔
    ‖z‖ ≤ 2 ∧ 1 / 2 ≤ ‖z + 1‖ ∧ 1 / 2 ≤ ‖z - 1‖ := by
  simp [Planar.holedDisc, Planar.pantsHoles, dist_eq_norm]

/-- The distances from the three centres control one another. -/
theorem norm_bounds (z : ℂ) : ‖z‖ ≤ ‖z + 1‖ + 1 ∧ ‖z‖ ≤ ‖z - 1‖ + 1 ∧
    2 ≤ ‖z + 1‖ + ‖z - 1‖ := by
  have h₁ := norm_sub_le (z + 1) 1
  have h₂ := norm_add_le (z - 1) 1
  have h₃ := norm_sub_le (z + 1) (z - 1)
  norm_num at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

/-- Outside the unit circle, up to radius `61/50`, the sides lie in the open pair of pants. -/
theorem sideModel_mem_openPants (k : Fin 3) {w : ℂ} (h₁ : 1 < ‖w‖) (h₂ : ‖w‖ ≤ 61 / 50) :
    sideModel k w ∈ Planar.openHoledDisc 2 Planar.pantsHoles := by
  rw [Planar.mem_openHoledDisc_pants]
  have hz := norm_bounds (sideModel k w)
  fin_cases k
  · have h0 := norm_sideModel_zero w
    have hlo : 81 / 50 ≤ 2 / ‖w‖ := by rw [le_div_iff₀ (by linarith)]; linarith
    have hhi : 2 / ‖w‖ < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    refine ⟨?_, ?_, ?_⟩ <;> simp at hz ⊢ <;> linarith
  · have h0 := norm_sideModel_one w
    refine ⟨?_, ?_, ?_⟩ <;> simp at hz h0 ⊢ <;> linarith
  · have h0 := norm_sideModel_two w
    refine ⟨?_, ?_, ?_⟩ <;> simp at hz h0 ⊢ <;> linarith

/-- Between the unit circle and radius `61/50` the sides lie in the closed pair of pants. -/
theorem sideModel_mem_closedPants (k : Fin 3) {w : ℂ} (hw : w ∈ closedBand) :
    sideModel k w ∈ Planar.holedDisc 2 Planar.pantsHoles := by
  rw [mem_closedPants]
  have hz := norm_bounds (sideModel k w)
  obtain ⟨h₁, h₂⟩ := hw
  fin_cases k
  · have h0 := norm_sideModel_zero w
    have hlo : 81 / 50 ≤ 2 / ‖w‖ := by rw [le_div_iff₀ (by linarith)]; linarith
    have hhi : 2 / ‖w‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    refine ⟨?_, ?_, ?_⟩ <;> simp at hz ⊢ <;> linarith
  · have h0 := norm_sideModel_one w
    refine ⟨?_, ?_, ?_⟩ <;> simp at hz h0 ⊢ <;> linarith
  · have h0 := norm_sideModel_two w
    refine ⟨?_, ?_, ?_⟩ <;> simp at hz h0 ⊢ <;> linarith

/-- Up to radius `61/50` only the closed annulus goes into the closed pair of pants. -/
theorem mem_closedBand_of_sideModel_mem (k : Fin 3) {w : ℂ} (hw₀ : w ≠ 0)
    (hw : ‖w‖ ≤ 61 / 50) (h : sideModel k w ∈ Planar.holedDisc 2 Planar.pantsHoles) :
    w ∈ closedBand := by
  refine ⟨?_, hw⟩
  rw [mem_closedPants] at h
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw₀
  fin_cases k
  · have := h.1
    simp only [Fin.zero_eta] at this
    rw [norm_sideModel_zero, div_le_iff₀ hpos] at this
    linarith
  · have := h.2.1
    simp only [Fin.mk_one] at this
    rw [norm_sideModel_one] at this
    linarith
  · have := h.2.2
    simp only [Fin.reduceFinMk] at this
    rw [norm_sideModel_two] at this
    linarith

/-- Two different sides have disjoint closed annuli. -/
theorem eq_of_sideModel_eq {k l : Fin 3} {v w : ℂ} (hv : v ∈ closedBand) (hw : w ∈ closedBand)
    (h : sideModel k v = sideModel l w) : k = l := by
  have hz := norm_bounds (sideModel k v)
  have a₀ := norm_sideModel_zero v
  have b₀ := norm_sideModel_zero w
  have a₁ := norm_sideModel_one v
  have b₁ := norm_sideModel_one w
  have a₂ := norm_sideModel_two v
  have b₂ := norm_sideModel_two w
  obtain ⟨hv₁, hv₂⟩ := hv
  obtain ⟨hw₁, hw₂⟩ := hw
  have hv₀ : 81 / 50 ≤ 2 / ‖v‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  have hw₀ : 81 / 50 ≤ 2 / ‖w‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  fin_cases k <;> fin_cases l <;> first
    | rfl
    | (simp only [Fin.isValue, Fin.reduceFinMk] at h hz
       rw [h] at hz
       try rw [h] at a₀
       try rw [h] at a₁
       try rw [h] at a₂
       exfalso
       linarith [hz.1, hz.2.1, hz.2.2])

/-- The three circles of the standard pair of pants are the images of the unit circle. -/
theorem circles_eq_range_sideModel : Planar.circles 2 Planar.pantsHoles =
    range fun k => sideModel k '' sphere 0 1 := by
  rw [PantsModel.circles_eq]
  refine congrArg range (funext fun k => ?_)
  ext z
  simp only [mem_image, mem_sphere_iff_norm, sub_zero, PantsModel.pants]
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, sub_zero]
    refine ⟨fun h => ⟨2 / z, by simp [h], ?_⟩, ?_⟩
    · have : z ≠ 0 := by intro e; simp [e] at h
      simp [sideModel]
    · rintro ⟨w, hw, rfl⟩
      simp [sideModel, hw]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, sub_neg_eq_add]
    refine ⟨fun h => ⟨2 * (z + 1), by simp [h], by simp [sideModel]⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    simp [sideModel, hw]
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    refine ⟨fun h => ⟨2 * (z - 1), by simp [h], by simp [sideModel]⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    simp [sideModel, hw]

/-- A point of the closed pair of pants is in the open one or on one of the circles. -/
theorem exists_side_of_notMem_openPants {z : ℂ}
    (hz : z ∈ Planar.holedDisc 2 Planar.pantsHoles)
    (hz' : z ∉ Planar.openHoledDisc 2 Planar.pantsHoles) :
    ∃ k, z ∈ sideModel k '' sphere 0 1 := by
  rw [← PantsModel.carrier_eq] at hz
  rw [← PantsModel.inner_eq] at hz'
  obtain ⟨k, hk⟩ := PantsModel.pants.mem_sdiff_inner.1 ⟨hz, hz'⟩
  have hC : sphere (PantsModel.pants.centre k) (PantsModel.pants.radius k) ∈
      Planar.circles 2 Planar.pantsHoles := PantsModel.circles_eq ▸ mem_range_self k
  rw [circles_eq_range_sideModel] at hC
  obtain ⟨l, hl⟩ := hC
  exact ⟨l, (congrArg (z ∈ ·) hl).symm ▸ hk⟩

end BordismPresentation.Markings
