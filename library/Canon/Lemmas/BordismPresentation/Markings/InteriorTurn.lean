/-
An isotopy inside the pair of pants which moves a seam of the standard marking.
-/
import Canon.Lemmas.BordismPresentation.Markings.Transport
import Canon.Lemmas.Surface.HalfTwistModel

/-!
# An isotopy which moves a seam

A turn of a small disc about the middle of the seam between the holes is isotopic to the identity
by slower turns, all fixing the boundary, and carries that seam off the standard seams.  So two
different markings of the pair of pants have one class.

## Main results

* `BordismPresentation.InteriorTurn.exists_isotopic_ne`.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.PantsModel Surface.Planar
open Complex (I)

noncomputable section

namespace BordismPresentation.InteriorTurn

/-- The middle of the seam between the holes. -/
abbrev middle : ℂ := -Complex.I / 2

/-- The small disc about the middle of the seam lies in the interior. -/
theorem disc_subset_inner {z : ℂ} (hz : ‖z - middle‖ < 1 / 4) : z ∈ pants.inner := by
  rw [inner_eq]
  have hm : ‖middle‖ = 1 / 2 := by simp [middle]
  refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
  · calc ‖z‖ ≤ ‖z - middle‖ + ‖middle‖ := by simpa using norm_add_le (z - middle) middle
      _ < 2 := by rw [hm]; linarith
  · simp only [mem_iUnion, pantsHoles, Finset.mem_insert, Finset.mem_singleton, not_exists,
      mem_closedBall, dist_eq_norm]
    intro c hc h
    have hre := Complex.abs_re_le_norm (middle - c)
    have := norm_sub_le_norm_sub_add_norm_sub middle z c
    rw [norm_sub_rev middle z] at this
    rcases hc with rfl | rfl <;>
      norm_num [middle] at hre h this hz <;>
      norm_num [sub_eq_add_neg, add_comm] at hre h this hz <;>
      linarith

/-- A turn of the small disc preserves the pair of pants. -/
theorem turn_mem_carrier (θ : ℝ) {z : ℂ} (hz : z ∈ pants.carrier) :
    turn middle θ (1 / 10) (1 / 4) z ∈ pants.carrier := by
  rcases lt_or_ge ‖z - middle‖ (1 / 4) with h | h
  · exact pants.inner_subset_carrier (disc_subset_inner (by rwa [norm_turn_sub]))
  · rwa [turn_of_ge (by norm_num) h]

/-- The turn of the small disc, as a homeomorphism of the pair of pants. -/
def pantsTurn (θ : ℝ) : Pants ≃ₜ Pants where
  toFun p := ⟨turn middle θ (1 / 10) (1 / 4) p, turn_mem_carrier θ p.2⟩
  invFun p := ⟨turn middle (-θ) (1 / 10) (1 / 4) p, turn_mem_carrier _ p.2⟩
  left_inv p := Subtype.ext (turn_neg middle θ _ _ p)
  right_inv p := Subtype.ext (by simpa using turn_neg middle (-θ) (1 / 10) (1 / 4) p)
  continuous_toFun := ((continuous_turn _ _ _ _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_turn _ _ _ _).comp continuous_subtype_val).subtype_mk _

/-- The turns fix the boundary. -/
theorem pantsTurn_mem_fixing (θ : ℝ) :
    pantsTurn θ ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) := by
  intro p hp
  rw [boundary_eq] at hp
  refine Subtype.ext (turn_of_ge (by norm_num) (le_of_not_gt fun h => hp.2 (disc_subset_inner h)))

/-- A turn is isotopic to the identity by slower turns. -/
theorem isotopicThrough_pantsTurn (θ : ℝ) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) (pantsTurn θ) 1 := by
  refine Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun q => pantsTurn ((1 - q.1) * θ) q.2, ?_⟩, fun p => ?_, fun p => ?_,
      fun t => ⟨pantsTurn ((1 - t) * θ), pantsTurn_mem_fixing _, fun p => rfl⟩⟩
  · refine Continuous.subtype_mk ?_ _
    have := continuous_profile (1 / 10) (1 / 4)
    simp only [turn]
    fun_prop
  · exact Subtype.ext (by simp [pantsTurn, turn])
  · exact Subtype.ext (by simp [pantsTurn, turn])

/-- **A marking with the standard seams is isotopic to another one.** -/
theorem exists_isotopic_ne {M : Marking eSurface}
    (hM : M.seams = (fun s => PantsModel.lift '' s) '' standardSeams) :
    ∃ N : Marking eSurface, N.toClass = M.toClass ∧ N.seams ≠ M.seams := by
  have hg := isotopicThrough_pantsTurn (Real.pi / 2)
  refine ⟨imageMarking ⟨_, Markings.mem_homeoGroup_of_isotopic hg⟩ M,
    Markings.toClass_imageMarking (h := ⟨_, Markings.mem_homeoGroup_of_isotopic hg⟩) hg M,
    fun e => ?_⟩
  set x : ℂ := middle + (1 / 10 : ℝ) with hx
  have hxd : ‖x - middle‖ = 1 / 10 := by simp [hx]
  have hxc : x ∈ pants.carrier :=
    pants.inner_subset_carrier (disc_subset_inner (by rw [hxd]; norm_num))
  have hxs : x ∈ segment ℝ leftPoint rightPoint := by
    rw [segment_eq_image_lineMap]
    refine ⟨11 / 20, ⟨by norm_num, by norm_num⟩, ?_⟩
    apply Complex.ext <;>
      simp [hx, middle, AffineMap.lineMap_apply_module, leftPoint, rightPoint] <;> norm_num
  have him : (pantsTurn (Real.pi / 2) (lift x) : ℂ).im = -2 / 5 := by
    show (turn middle (Real.pi / 2) (1 / 10) (1 / 4) (lift x : ℂ)).im = _
    rw [val_lift hxc, turn_of_le (by norm_num) hxd.le, hx, add_sub_cancel_left,
      show ((Real.pi / 2 : ℝ) : ℂ) = Real.pi / 2 by push_cast; rfl, Complex.exp_pi_div_two_mul_I]
    simp [middle]
    norm_num
  have hmem : pantsTurn (Real.pi / 2) (lift x) ∈ ⋃₀ M.seams := by
    rw [← e]
    refine ⟨_, mem_image_of_mem _ ?_, mem_image_of_mem _ (mem_image_of_mem lift hxs)⟩
    rw [hM]
    exact mem_image_of_mem _ (by simp [standardSeams])
  rw [hM] at hmem
  obtain ⟨_, ⟨s, hs, rfl⟩, z, hz, hzx⟩ := hmem
  have hzc : z ∈ pants.carrier := (seams_subset isPantsSeams_standardSeams hs).1 hz
  have hle : z.im ≤ -1 / 2 := by
    simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;>
    · rw [segment_eq_image_lineMap] at hz
      obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hz
      simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint]
      nlinarith
  rw [← hzx, val_lift hzc] at him
  linarith

end BordismPresentation.InteriorTurn
