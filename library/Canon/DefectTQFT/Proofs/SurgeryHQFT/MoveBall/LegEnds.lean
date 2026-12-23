/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegOrder

/-!
# The ends of the legs of a plan

In the band of its face a leg is vertical over the middle of the face, climbs or falls strictly
up to the level of the face and is framed in the plane by the framing of the face.  So every
height between the middle level and the level of the face is passed there once.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.legTime`: when a leg passes a height.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.legTime_spec`: it is in the band of the face, once.
* `DefectTQFT.MoveBall.PatternPlan.fderiv_cellSpace_band`: the leg and its framing in that band.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg legFraming)
open PatternPlan (shareAt shareAt_low contDiff_shareAt deriv_shareAt_pos squeezedShare)

theorem shareAt_one : shareAt 1 = 1 := by
  rw [shareAt, squeezedShare, squeezeRate, Real.smoothTransition.one_of_one_le
    ((one_le_div (by norm_num [innerRadiusSq, outerRadiusSq])).2
      (by norm_num [innerRadiusSq, outerRadiusSq]))]
  norm_num

theorem strictMono_shareAt : StrictMono shareAt :=
  strictMono_of_deriv_pos deriv_shareAt_pos

/-- The band of the face is over in the last stretch of the leg. -/
theorem mem_of_band_lt_shareAt {u : ℝ} (h : 1 - band ≤ shareAt u) : 15 / 17 < u := by
  by_contra hle
  have := strictMono_shareAt.monotone (not_lt.1 hle)
  rw [shareAt_low] at this
  simp only [band] at h
  linarith

/-- The band of a face is reached. -/
theorem exists_shareAt_eq_band : ∃ u ∈ Icc (15 / 17 : ℝ) 1, shareAt u = 1 - band :=
  intermediate_value_Icc (by norm_num) contDiff_shareAt.continuous.continuousOn
    ⟨by rw [shareAt_low, band]; norm_num, by rw [shareAt_one, band]; norm_num⟩

namespace PatternPlan

variable {plan : PatternPlan} {k : Fin 5} {j : Fin 4}

/-- In the band of its face a leg climbs towards it. -/
theorem slotSign_mul_legZ_lt {u v : ℝ} (hb : 1 - band ≤ shareAt u) (huv : u < v)
    (hv : v ≤ 1) : plan.slotSign k j * plan.legZ k j u < plan.slotSign k j * plan.legZ k j v := by
  have hu : 15 / 17 < u := mem_of_band_lt_shareAt hb
  have h : StrictMonoOn (fun x => plan.slotSign k j * plan.legZ k j x) (Icc u v) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul
      ((plan.continuousOn_legZ k j).mono (Icc_subset_Icc (by linarith) hv))) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [deriv_const_mul_field]
    exact slotSign_mul_deriv_band ⟨by linarith [hx.1], by linarith [hx.2]⟩
      (hb.trans (strictMono_shareAt.monotone hx.1.le))
  exact h (left_mem_Icc.2 huv.le) (right_mem_Icc.2 huv.le) huv

/-- A leg is next to its middle level or in the band of its face. -/
theorem abs_legZ_sub_le_or_band (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    |plan.legZ k j u - middleLevel (plan.places.symm k)| ≤ 1 / 160 ∨ 1 - band < shareAt u := by
  rcases lt_or_ge (1 - band) (shareAt u) with h | h
  · exact Or.inr h
  rcases hu.2.lt_or_eq with hlt | rfl
  · exact Or.inl (abs_legZ_sub_le hc hs ⟨hu.1, hlt⟩ (by linarith))
  · rw [shareAt_one] at h
    simp only [band] at h
    linarith

/-- **The heights of a leg** lie from next to its middle level to the level of its face. -/
theorem slotSign_mul_legZ_mem (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    plan.slotSign k j * plan.legZ k j u ∈
      Icc (plan.slotSign k j * middleLevel (plan.places.symm k) - 1 / 160)
        (max (plan.slotSign k j * middleLevel (plan.places.symm k) + 1 / 160)
          (plan.slotSign k j *
            faceLevel (plan.places.symm k) (faceSlot plan.places k j))) := by
  have near : ∀ {v}, |plan.legZ k j v - middleLevel (plan.places.symm k)| ≤ 1 / 160 →
      |plan.slotSign k j * plan.legZ k j v -
        plan.slotSign k j * middleLevel (plan.places.symm k)| ≤ 1 / 160 := fun {v} h => by
    rwa [← mul_sub, abs_mul, abs_slotSign, one_mul]
  rcases abs_legZ_sub_le_or_band (k := k) (j := j) hc hs hu with h | h
  · obtain ⟨a, b⟩ := abs_le.1 (near h)
    exact ⟨by linarith, le_max_of_le_left (by linarith)⟩
  obtain ⟨u₁, hu₁, hb⟩ := exists_shareAt_eq_band
  have hlt : u₁ < u := strictMono_shareAt.lt_iff_lt.1 (hb ▸ h)
  have h₁ := slotSign_mul_legZ_lt (plan := plan) (k := k) (j := j) hb.ge hlt hu.2
  have hu₁' : u₁ ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hu₁.1], lt_of_lt_of_le hlt hu.2⟩
  obtain ⟨a, -⟩ := abs_le.1 (near (abs_legZ_sub_le (k := k) (j := j) hc hs hu₁' (by linarith)))
  refine ⟨by linarith, le_max_of_le_right ?_⟩
  rw [← plan.legZ_one k j]
  rcases hu.2.lt_or_eq with h' | rfl
  · exact (slotSign_mul_legZ_lt h.le h' le_rfl).le
  · exact le_rfl

/-- A height between the middle level and the level of the face. -/
def IsReached (plan : PatternPlan) (k : Fin 5) (j : Fin 4) (w : ℝ) : Prop :=
  plan.slotSign k j * w ∈ Ioo (plan.slotSign k j * middleLevel (plan.places.symm k) + 1 / 160)
    (plan.slotSign k j * faceLevel (plan.places.symm k) (faceSlot plan.places k j))

theorem exists_legZ_eq (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {w : ℝ}
    (hw : plan.IsReached k j w) : ∃ u ∈ Ioo (0 : ℝ) 1, plan.legZ k j u = w := by
  have h₀ : |plan.legZ k j 0 - middleLevel (plan.places.symm k)| ≤ 1 / 160 :=
    (abs_legZ_sub_le_or_band hc hs ⟨le_rfl, zero_le_one⟩).resolve_right fun h => by
      linarith [mem_of_band_lt_shareAt h.le]
  rw [← abs_one, ← plan.abs_slotSign k j] at h₀
  have h₀' : |plan.slotSign k j * (plan.legZ k j 0 - middleLevel (plan.places.symm k))| ≤ 1 / 160 := by
    rw [abs_mul]
    simpa [plan.abs_slotSign k j] using h₀
  have hlo : plan.slotSign k j * plan.legZ k j 0 < plan.slotSign k j * w := by
    linarith [(abs_le.1 h₀').2, hw.1]
  have hhi : plan.slotSign k j * w < plan.slotSign k j * plan.legZ k j 1 := by
    rw [plan.legZ_one k j]
    exact hw.2
  obtain ⟨u, hu, he⟩ := intermediate_value_Ioo zero_le_one
    (continuousOn_const.mul (plan.continuousOn_legZ k j)) ⟨hlo, hhi⟩
  exact ⟨u, hu, mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (plan.slotSign_mul_self k j)) he⟩

open scoped Classical in
/-- **The time at which a leg passes a height.** -/
def legTime (plan : PatternPlan) (k : Fin 5) (j : Fin 4) (w : ℝ) : ℝ :=
  if h : ∃ u ∈ Ioo (0 : ℝ) 1, plan.legZ k j u = w then h.choose else 1 / 2

/-- **A height between the middle level and the face is passed once**, in the band of the face. -/
theorem legTime_spec (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {w : ℝ}
    (hw : plan.IsReached k j w) :
    plan.legTime k j w ∈ Ioo (0 : ℝ) 1 ∧ plan.legZ k j (plan.legTime k j w) = w ∧
      1 - band < shareAt (plan.legTime k j w) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, (v < plan.legTime k j w ↔
        plan.slotSign k j * plan.legZ k j v < plan.slotSign k j * w) := by
  classical
  have h := exists_legZ_eq hc hs hw
  set u := plan.legTime k j w
  have hu : u ∈ Ioo (0 : ℝ) 1 ∧ plan.legZ k j u = w := by
    simp only [u, legTime, dif_pos h]
    exact h.choose_spec
  have hfar : ∀ {v}, |plan.legZ k j v - middleLevel (plan.places.symm k)| ≤ 1 / 160 →
      plan.slotSign k j * plan.legZ k j v < plan.slotSign k j * w := fun {v} hv => by
    have : |plan.slotSign k j * (plan.legZ k j v - middleLevel (plan.places.symm k))| ≤ 1 / 160 := by
      rwa [abs_mul, plan.abs_slotSign k j, one_mul]
    linarith [(abs_le.1 this).2, hw.1]
  have hband : 1 - band < shareAt u :=
    (abs_legZ_sub_le_or_band (k := k) (j := j) hc hs (Ioo_subset_Icc_self hu.1)).resolve_left
      fun h' => (hfar h').ne (by rw [hu.2])
  refine ⟨hu.1, hu.2, hband, fun v hv => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · rcases abs_legZ_sub_le_or_band (k := k) (j := j) hc hs hv with h' | h'
    · exact hfar h'
    · rw [← hu.2]
      exact slotSign_mul_legZ_lt h'.le hlt hu.1.2.le
  · by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with hgt | rfl
    · have := slotSign_mul_legZ_lt (plan := plan) (k := k) (j := j) hband.le hgt hv.2
      rw [hu.2] at this
      linarith
    · rw [hu.2] at hlt
      exact lt_irrefl _ hlt

variable (plan k j) in
/-- **A leg in the band of its face**: it is over the middle of the shadow, and there it moves
vertically, framed in the plane by the framing of the face. -/
theorem fderiv_cellSpace_band {u : ℝ} (hu : u < 1) (hb : 1 - band < shareAt u) :
    ((plan.cellSpace k (leg j u)).1, (plan.cellSpace k (leg j u)).2.1) =
        place (plan.places.symm k) 0 + plan.faceShift k j ∧
      ((fderiv ℝ (plan.cellSpace k) (leg j u) (legFraming j u)).1,
          (fderiv ℝ (plan.cellSpace k) (leg j u) (legFraming j u)).2.1) =
        cellSpread plan.places k (faceFraming j) ∧
      (fderiv ℝ (plan.cellSpace k) (leg j u) (deriv (leg j) u)).1 = 0 ∧
      (fderiv ℝ (plan.cellSpace k) (leg j u) (deriv (leg j) u)).2.1 = 0 := by
  have hu₀ : 15 / 17 < u := mem_of_band_lt_shareAt hb.le
  set θ := (3 + 17 * u) / 20 with hθ
  have hθm : θ ∈ Ioo (0 : ℝ) 1 := ⟨by rw [hθ]; linarith, by rw [hθ]; linarith⟩
  have hθb : 1 - band < θ := hb.trans_le
    (mul_le_of_le_one_right hθm.1.le (squeezeRate_mem _).2)
  have hb' : 1 - shiftBound / 2 < θ := by simp only [band, shiftBound] at hθb ⊢; linarith
  have hr : outerRadiusSq < radiusSq (θ • leg j 1) := by
    have e : radiusSq (θ • leg j 1) = θ ^ 2 * (2 / 9) := by
      rw [← radiusSq_leg_one j]
      simp [radiusSq]
      ring
    rw [e, outerRadiusSq]
    simp only [band] at hθb
    nlinarith
  have hleg : leg j u = θ • leg j 1 := by
    rw [DualModel.leg_eq_smul (by linarith), hθ]
    congr 1
    ring
  have hfr : legFraming j u = faceFraming j := by
    rw [faceFraming, DualModel.legFraming_eq (by simp only [band] at hθb; rw [hθ] at hθb; linarith)]
  set a := faceSlot plan.places k j
  have hev : plan.cellSpace k =ᶠ[𝓝 (leg j u)]
      cellMap plan.tiltMap (plan.places.symm k) ∘ reslot plan.places k := by
    rw [hleg]
    filter_upwards [contDiff_radiusSq.continuous.continuousAt.eventually (lt_mem_nhds hr)]
      with x hx
    rw [cellSpace, squeeze_eq_self hx.le, Function.comp_apply]
  have hR : reslot plan.places k (leg j u) = θ • leg a 1 := by
    rw [hleg, reslot_smul, reslot_leg_one]
  have hD : ∀ v, fderiv ℝ (plan.cellSpace k) (leg j u) v =
      fderiv ℝ (cellMap plan.tiltMap (plan.places.symm k)) (θ • leg a 1)
        (reslot plan.places k v) := fun v => by
    have hcell := plan.differentiableAt_cellMap_ray k a (Ioo_subset_Ico_self hθm)
    rw [hev.fderiv_eq, fderiv_comp _ (by rwa [hR]) ((contDiff_reslot _ k).differentiable (by simp) _),
      hR,
      ContinuousLinearMap.comp_apply, fderiv_reslot_apply]
  have hd : deriv (leg j) u = (17 / 20 : ℝ) • leg j 1 := by
    have hlin : leg j =ᶠ[𝓝 u] fun x => ((3 + 17 * x) / 20) • leg j 1 :=
      (eventually_gt_nhds (show 4 / 5 < u by linarith)).mono fun x hx => by
        rw [DualModel.leg_eq_smul hx.le]
        congr 1
        ring
    rw [hlin.deriv_eq]
    refine HasDerivAt.deriv ?_
    simpa using ((((hasDerivAt_id u).const_mul (17 : ℝ)).const_add 3).div_const 20).smul_const
      (leg j 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [hev.self_of_nhds, Function.comp_apply, hR, plan.cellMap_ray_end k j hb'.le hθm.2.le]
    rfl
  · rw [hD, hfr]
    exact plan.sheetVector_plane k j (Ioo_subset_Ico_self hθm) (baryRate_faceFraming j)
  · obtain ⟨h₁, h₂, -⟩ := plan.rayVelocity_end k j ⟨hb', hθm.2⟩
    rw [hD, hd, reslot_smul, map_smul, reslot_leg_one]
    simp only [rayVelocity] at h₁ h₂
    simp [Prod.smul_fst, Prod.smul_snd, h₁, h₂, a]

end PatternPlan

end DefectTQFT.MoveBall

end
