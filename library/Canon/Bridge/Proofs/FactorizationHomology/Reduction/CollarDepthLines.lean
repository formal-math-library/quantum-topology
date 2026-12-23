/-
The depths of the pushes along the collar of the origin.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GlueMaps

/-!
# Depths of collar pushes

The depth of the push along the collar of the origin is affine in the map of the push, and the
identity gives the depth of the identity.

* `FactorizationHomology.Bridge.collarDepth_mix`, `collarDepth_id`.
-/

universe u

open CategoryTheory Set
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface IncreasingMap

theorem collarDepth_apply (β : IncreasingMap) (hβ : β.FixesNonpos) (z : ℂ) :
    (collarDepth.{u} β hβ).depth z = -Real.log ‖puncturedMap (collarPush.{u} β hβ) z‖ :=
  rfl

theorem puncturedMap_zero (f : puncturedPlane.{u} ⟶ puncturedPlane) : puncturedMap f 0 = 0 := by
  rw [puncturedMap, dif_neg (fun h => h rfl)]

theorem collarDepth_punctureCollar (β : IncreasingMap) (hβ : β.FixesNonpos)
    (p : Surface.plane.{u} false) :
    (collarDepth.{u} β hβ).depth (puncturedCoord (Hom.toContinuousMap punctureCollar p)) =
      β (ModelDisk.toPlane p 0) + ModelDisk.toPlane p 1 ^ 2 -
        Real.log ‖(⟨-1, Real.arctan (ModelDisk.toPlane p 1)⟩ : ℂ)‖ := by
  rw [collarDepth_apply, puncturedMap_puncturedCoord, collarPush_apply,
    puncturedCoord_punctureCollar]
  have hq := toPlane_forget_map_planeProd.{u} β IncreasingMap.id p
  have e₀ : ModelDisk.toPlane (Hom.toContinuousMap (planeProd β IncreasingMap.id) p) 0 =
      β (ModelDisk.toPlane p 0) :=
    (congrArg (fun v => v 0) hq).trans (PlaneMap.prod_apply_zero _ _ _)
  have e₁ : ModelDisk.toPlane (Hom.toContinuousMap (planeProd β IncreasingMap.id) p) 1 =
      ModelDisk.toPlane p 1 :=
    (congrArg (fun v => v 1) hq).trans (PlaneMap.prod_apply_one _ _ _)
  rw [e₀, e₁, norm_smul, Real.norm_eq_abs, Real.abs_exp,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 fun h => by
      simpa using congrArg Complex.re h), Real.log_exp]
  ring

theorem collarDepth_of_notMem (β : IncreasingMap) (hβ : β.FixesNonpos) {z : ℂ} (hz : z ≠ 0)
    (h : puncturedPoint.{u} z hz ∉ range (Hom.toContinuousMap punctureCollar)) :
    (collarDepth.{u} β hβ).depth z = -Real.log ‖z‖ := by
  rw [collarDepth_apply, puncturedMap, dif_pos hz, collarPush, Surface.push,
    extend_of_notMem _ _ _ _ _ (fun h' => h (image_subset_range _ _ h')),
    puncturedCoord_puncturedPoint]

/-- The depth is affine in the map of the push. -/
theorem collarDepth_mix (t : I) (β β' : IncreasingMap) (hβ : β.FixesNonpos)
    (hβ' : β'.FixesNonpos) :
    collarDepth.{u} (IncreasingMap.mix t β β') (hβ.mix hβ' t) =
      RadialDepth.mix t (collarDepth.{u} β hβ) (collarDepth.{u} β' hβ') := by
  refine RadialDepth.ext (funext fun z => ?_)
  rw [RadialDepth.mix_depth]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [collarDepth_apply, puncturedMap_zero]
  by_cases h : puncturedPoint.{u} z hz ∈ range (Hom.toContinuousMap punctureCollar)
  · obtain ⟨p, hp⟩ := h
    rw [← puncturedCoord_puncturedPoint.{u} z hz, ← hp]
    refine (collarDepth_punctureCollar _ (hβ.mix hβ' t) p).trans ?_
    refine Eq.trans ?_ (congrArg₂ (fun a b : ℝ => (1 - (t : ℝ)) * a + (t : ℝ) * b)
      (collarDepth_punctureCollar β hβ p) (collarDepth_punctureCollar β' hβ' p)).symm
    rw [IncreasingMap.mix_apply]
    ring
  · refine (collarDepth_of_notMem _ (hβ.mix hβ' t) hz h).trans ?_
    refine Eq.trans ?_ (congrArg₂ (fun a b : ℝ => (1 - (t : ℝ)) * a + (t : ℝ) * b)
      (collarDepth_of_notMem β hβ hz h) (collarDepth_of_notMem β' hβ' hz h)).symm
    ring

/-- The identity has the depth of the identity. -/
theorem collarDepth_id :
    collarDepth.{u} IncreasingMap.id fixesNonpos_id =
      RadialDepth.ofRadial IncreasingMap.id fixesNonpos_id := by
  refine RadialDepth.ext (funext fun z => ?_)
  show _ = -Real.log ‖z‖
  rcases eq_or_ne z 0 with rfl | hz
  · simp [collarDepth_apply, puncturedMap_zero]
  rw [collarDepth_apply, puncturedMap, dif_pos hz, collarPush, Surface.push_id,
    Hom.toContinuousMap_id, ContinuousMap.id_apply, puncturedCoord_puncturedPoint]

end FactorizationHomology.Bridge

end
