/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegPath

/-!
# The velocity and the framing of a squeezed leg

Near the coupon the derivative of a squeezed cell is a fixed linear map.  Beyond, the velocity of
a leg is a positive multiple of the derivative along its ray and its framing a positive multiple
of the derivative in the face, moved along the velocity; in the plane the first points to the
middle of the shadow of the face, and stops over it, and the second is constant.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.rayVelocity`, `DefectTQFT.MoveBall.PatternPlan.sheetVector`:
  the derivatives along a ray and in the face.
* `DefectTQFT.MoveBall.faceFraming`: the framing of a leg at its face.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.fderiv_cellSpace_core`: at the coupon.
* `DefectTQFT.MoveBall.PatternPlan.rayVelocity_middle`,
  `DefectTQFT.MoveBall.PatternPlan.rayVelocity_end`,
  `DefectTQFT.MoveBall.PatternPlan.sheetVector_middle`: the two derivatives.
* `DefectTQFT.MoveBall.PatternPlan.exists_leg_tangents`: those of a leg.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg legFraming)

/-- Half the difference of the first and the last vertex of a face: the framing of its leg. -/
def faceFraming (j : Fin 4) : ℝ × ℝ × ℝ :=
  (2 : ℝ)⁻¹ • (vertex (DualModel.firstVertex j) - vertex (DualModel.lastVertex j))

theorem baryRate_faceFraming (j : Fin 4) : baryRate j (faceFraming j) = 0 := by
  fin_cases j <;>
    simp [faceFraming, baryRate, bary, vertex, DualModel.firstVertex, DualModel.lastVertex] <;>
    norm_num

/-- The share of the way grows along a ray, at most one unit per unit. -/
theorem hasDerivAt_rayShare (c : ℝ) : HasDerivAt rayShare (1 - deriv push (1 - c)) c := by
  have hd : HasDerivAt push (deriv push (1 - c)) (1 - c) :=
    (((Real.smoothSaturation.contDiff _).mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))).differentiable (by simp) _).hasDerivAt
  refine ((hasDerivAt_id c).add (hd.comp c ((hasDerivAt_id c).const_sub 1))).congr_deriv ?_
  ring

theorem deriv_push_le_one {d : ℝ} (hd : 0 ≤ d) : deriv push d ≤ 1 := by
  have hb : (0 : ℝ) < shiftBound / 2 := by norm_num [shiftBound]
  have ht : HasDerivAt (fun x : ℝ => Real.smoothTransition (400 * x - 1))
      (deriv Real.smoothTransition (400 * d - 1) * 400) d :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp d
      (by simpa using ((hasDerivAt_id d).const_mul (400 : ℝ)).sub_const 1)
  have h := (Real.smoothSaturation.hasDerivAt (shiftBound / 2) d).mul (ht.const_sub 1)
  rw [show deriv push d = _ from h.deriv]
  obtain ⟨s₀, s₁⟩ := Real.smoothSaturation.slope_mem (shiftBound / 2) d
  have := Real.smoothTransition.nonneg (400 * d - 1)
  have := Real.smoothTransition.le_one (400 * d - 1)
  have := mul_nonneg (Real.smoothSaturation.nonneg hb hd)
    (mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg (x := 400 * d - 1))
      (show (0 : ℝ) ≤ 400 by norm_num))
  nlinarith

theorem rayShare_deriv_nonneg {c : ℝ} (hc : c ≤ 1) : 0 ≤ 1 - deriv push (1 - c) :=
  sub_nonneg.2 (deriv_push_le_one (sub_nonneg.2 hc))

theorem monotoneOn_rayShare : MonotoneOn rayShare (Iic 1) :=
  monotoneOn_of_deriv_nonneg (convex_Iic 1)
    (fun c _ => (hasDerivAt_rayShare c).continuousAt.continuousWithinAt)
    (fun c _ => (hasDerivAt_rayShare c).differentiableAt.differentiableWithinAt) fun c hc => by
    rw [interior_Iic] at hc
    rw [(hasDerivAt_rayShare c).deriv]
    exact rayShare_deriv_nonneg hc.le

theorem rayShare_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : rayShare c ∈ Icc (0 : ℝ) 1 := by
  have h₀ : rayShare 0 = 0 := rayShare_of_le (by norm_num)
  have h₁ : rayShare 1 = 1 := rayShare_of_ge (by norm_num [shiftBound]) le_rfl
  exact ⟨h₀ ▸ monotoneOn_rayShare (mem_Iic.2 zero_le_one) hc.2 hc.1,
    h₁ ▸ monotoneOn_rayShare hc.2 (mem_Iic.2 le_rfl) hc.2⟩

/-- The outward rise along the fibre from a face points out of it. -/
theorem outward_mul_rise {e : ℝ × ℝ} (he : IsSlope e) (a : Fin 4) :
    outward (DualModel.isUpper a) * rise e a ≤ -3 / 4 := by
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := And.intro (abs_le.1 he.1) (abs_le.1 he.2)
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 / 3 → 3 / 4 ≤ 1 / (4 * r) := fun r h₀ h₁ => by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have key' : ∀ r : ℝ, -1 / 3 ≤ r → r < 0 → 1 / (4 * r) ≤ -3 / 4 := fun r h₀ h₁ => by
    rw [div_le_iff_of_neg (by linarith)]
    linarith
  fin_cases a <;> simp only [rise, DualModel.isUpper, outward, baryRate, bary] <;> simp
  · have := key ((1 + 1) / 4 - e.2 / 2 - 1 / 4) (by linarith) (by linarith)
    simp [one_div] at this ⊢
    linarith
  · have := key' ((1 - 1) / 4 + e.1 / 2 - 1 / 4) (by linarith) (by linarith)
    simp [one_div] at this ⊢
    linarith
  · have := key ((1 + 1) / 4 + e.2 / 2 - 1 / 4) (by linarith) (by linarith)
    simp [one_div] at this ⊢
    linarith
  · have := key' ((1 - 1) / 4 - e.1 / 2 - 1 / 4) (by linarith) (by linarith)
    simp [one_div] at this ⊢
    linarith

theorem hasDerivAt_line (w v : ℝ × ℝ × ℝ) : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w

theorem contDiff_cellSpread (o : Equiv.Perm (Fin 5)) (k : Fin 5) :
    ContDiff ℝ ∞ (cellSpread o k) := by
  have e : cellSpread o k = fun w => place (o.symm k) (reslot o k w) - place (o.symm k) 0 :=
    funext fun w => by simp [place_reslot]
  rw [e]
  exact ((contDiff_place (o.symm k)).comp (contDiff_reslot o k)).sub contDiff_const

/-- The derivative of a reordering of the corners is that reordering. -/
theorem fderiv_reslot_apply (o : Equiv.Perm (Fin 5)) (k : Fin 5) (w v : ℝ × ℝ × ℝ) :
    fderiv ℝ (reslot o k) w v = reslot o k v := by
  refine (((contDiff_reslot o k).differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (hasDerivAt_line w v) (by simp)).unique ?_
  refine (hasDerivAt_line (reslot o k w) (reslot o k v)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  simp [reslot_add, reslot_smul]

namespace PatternPlan

variable (plan : PatternPlan) (k : Fin 5)

/-- The derivative of a cell along the ray to the face opposite `j`, at the share `c`. -/
def rayVelocity (j : Fin 4) (c : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (cellMap plan.tiltMap (plan.places.symm k))
    (c • leg (faceSlot plan.places k j) 1) (leg (faceSlot plan.places k j) 1)

/-- The derivative of a cell across that ray along a vector of the model in the face. -/
def sheetVector (j : Fin 4) (c : ℝ) (X : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (cellMap plan.tiltMap (plan.places.symm k))
    (c • leg (faceSlot plan.places k j) 1) (reslot plan.places k X)

theorem differentiableAt_cellMap_ray (a : Fin 4) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    DifferentiableAt ℝ (cellMap plan.tiltMap (plan.places.symm k)) (c • leg a 1) :=
  (eventually_contDiffAt_cellMap plan.isTilt_tiltMap _
    (isPiecePoint_smul_leg_one a hc)).self_of_nhds.differentiableAt (by simp)

/-- The ray has the derivative of the cell along it. -/
theorem hasDerivAt_ray (j : Fin 4) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (fun c : ℝ => cellMap plan.tiltMap (plan.places.symm k)
      (c • leg (faceSlot plan.places k j) 1)) (plan.rayVelocity k j c) c :=
  HasFDerivAt.comp_hasDerivAt (l := cellMap plan.tiltMap (plan.places.symm k))
    (f := fun c : ℝ => c • leg (faceSlot plan.places k j) 1) c
    (plan.differentiableAt_cellMap_ray k _ hc).hasFDerivAt
    (by simpa using (hasDerivAt_id c).smul_const (leg (faceSlot plan.places k j) 1))

/-- **The plane velocity of a ray** points to the middle of the shadow of its face. -/
theorem rayVelocity_plane (j : Fin 4) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ((plan.rayVelocity k j c).1, (plan.rayVelocity k j c).2.1) =
      (1 - deriv push (1 - c)) • plan.faceShift k j := by
  have h := plan.hasDerivAt_ray k j (Ioo_subset_Ico_self hc)
  have h₁ : HasDerivAt (fun c : ℝ => place (plan.places.symm k) 0 + rayShare c • plan.faceShift k j)
      ((plan.rayVelocity k j c).1, (plan.rayVelocity k j c).2.1) c := by
    refine ((hasFDerivAt_fst.comp_hasDerivAt c h).prodMk (hasFDerivAt_fst.comp_hasDerivAt c
      (hasFDerivAt_snd.comp_hasDerivAt c h))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
    exact ((plan.place_straighten_ray k j (Ioo_subset_Icc_self hx)).symm : _)
  exact h₁.unique (((hasDerivAt_rayShare c).smul_const (plan.faceShift k j)).const_add _)

/-- **The velocity of a ray short of the band of its face.** -/
theorem rayVelocity_middle (j : Fin 4) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 - band)) :
    (plan.rayVelocity k j c).2.2 =
      Real.saturationSlope tiltRange
          (rayShare c * planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j)) *
        ((1 - deriv push (1 - c)) *
          planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j)) +
      ((1 - deriv push (1 - c)) * (leg (faceSlot plan.places k j) 1).2.2 -
        deriv push (1 - c) * rise (quadSlope (plan.places.symm k)) (faceSlot plan.places k j)) /
          200 := by
  have hb : (0 : ℝ) < band := by norm_num [band]
  have h := hasFDerivAt_snd.comp_hasDerivAt c (hasFDerivAt_snd.comp_hasDerivAt c
    (plan.hasDerivAt_ray k j ⟨hc.1.le, by linarith [hc.2]⟩))
  have hP : HasDerivAt (fun x : ℝ => push (1 - x)) (-deriv push (1 - c)) c := by
    refine (((hasDerivAt_rayShare c).sub (hasDerivAt_id c)).congr_deriv (by ring)
      ).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [rayShare]
  have hs := hasDerivAt_rayShare c
  have hσ := (Real.smoothSaturation.hasDerivAt tiltRange (rayShare c *
      planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j))).comp c
    (hs.mul_const (planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j)))
  have h' := (hσ.const_add (middleLevel (plan.places.symm k))).add
    ((((hs.mul_const (leg (faceSlot plan.places k j) 1).2.2).add
      (hP.mul_const (rise (quadSlope (plan.places.symm k)) (faceSlot plan.places k j)))).div_const
        200))
  refine (h.unique (h'.congr_of_eventuallyEq ?_)).trans (by ring)
  filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
  simp only [Function.comp_apply, Pi.add_apply]
  rw [plan.cellMap_ray_middle k j ⟨hx.1.le, by linarith [hx.2]⟩ (by linarith [hx.2])]

/-- **Just short of its face a ray moves vertically towards it.** -/
theorem rayVelocity_end (j : Fin 4) {c : ℝ} (hc : c ∈ Ioo (1 - shiftBound / 2) 1) :
    (plan.rayVelocity k j c).1 = 0 ∧ (plan.rayVelocity k j c).2.1 = 0 ∧
      0 < outward (DualModel.isUpper (faceSlot plan.places k j)) *
        (plan.rayVelocity k j c).2.2 := by
  set l := plan.places.symm k
  set a := faceSlot plan.places k j with ha
  have he := isSlope_quadSlope l
  have hc0 : 0 < c := by have := hc.1; simp only [shiftBound] at this; linarith
  have h := plan.hasDerivAt_ray k j ⟨hc0.le, hc.2⟩
  set z := fun x : ℝ => fibreHeight plan.tiltMap l
    (along (quadSlope l) (leg a 1) ((1 - x) * rise (quadSlope l) a))
  set v := along (quadSlope l) (leg a 1) ((1 - c) * rise (quadSlope l) a) with hv
  have hroom : IsRoom l v := by
    have e : v = straighten 1 (quadSlope l) (c • leg a 1) := by
      rw [straighten_ray a ⟨hc0.le, hc.2.le⟩, rayShare_of_ge hc.1.le hc.2.le,
        push_eq (by rw [abs_of_nonneg (by linarith [hc.2])]; linarith [hc.1]), one_smul, hv]
    obtain ⟨b₀, b₁⟩ := bary_straighten_ray he a ⟨hc0.le, hc.2.le⟩
    rw [← e] at b₀ b₁
    have hsb := hc.1
    simp only [shiftBound] at hsb
    refine isRoom_near_face l (j := a) (by rw [b₀]; linarith [hc.2]) (by rw [b₀]; linarith)
      fun i hi => ?_
    have := abs_le.1 (b₁ i hi)
    simp only [shiftBound] at this
    exact abs_le.2 ⟨by linarith [hc.2], by linarith [hc.2]⟩
  have hline : HasDerivAt (fun x : ℝ => along (quadSlope l) (leg a 1)
      ((1 - x) * rise (quadSlope l) a))
      ((-rise (quadSlope l) a) • (((quadSlope l).1, (quadSlope l).2, 1) : ℝ × ℝ × ℝ)) c := by
    unfold along
    simpa using (((hasDerivAt_id c).const_sub 1).mul_const (rise (quadSlope l) a)).smul_const
      (((quadSlope l).1, (quadSlope l).2, 1) : ℝ × ℝ × ℝ) |>.const_add (leg a 1)
  have hz : HasDerivAt z (-rise (quadSlope l) a *
      fderiv ℝ (fibreHeight plan.tiltMap l) v ((quadSlope l).1, (quadSlope l).2, 1)) c := by
    rw [← smul_eq_mul, ← map_smul]
    exact ((contDiffAt_fibreHeight plan.isTilt_tiltMap hroom).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt c hline
  have h' : HasDerivAt (fun x : ℝ => ((place l 0).1 + (plan.faceShift k j).1,
      (place l 0).2 + (plan.faceShift k j).2, z x)) ((0 : ℝ), (0 : ℝ), _) c :=
    (hasDerivAt_const c _).prodMk ((hasDerivAt_const c _).prodMk hz)
  have e := h.unique (h'.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
    exact plan.cellMap_ray_end k j hx.1.le hx.2.le))
  refine ⟨congrArg Prod.fst e, congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e, ?_⟩
  rw [congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e, ← mul_assoc]
  exact mul_pos (by rw [mul_neg]; linarith [outward_mul_rise he a])
    (fderiv_fibreHeight_pos plan.isTilt_tiltMap hroom)

/-- Near a point of a ray the shift moves only at that face. -/
theorem eventually_straighten_sheet (j : Fin 4) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {X : ℝ × ℝ × ℝ}
    (hX : baryRate j X = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, straighten 1 (quadSlope (plan.places.symm k))
        (c • leg (faceSlot plan.places k j) 1 + t • reslot plan.places k X) =
      straighten 1 (quadSlope (plan.places.symm k)) (c • leg (faceSlot plan.places k j) 1) +
        t • reslot plan.places k X := by
  set a := faceSlot plan.places k j
  set R := reslot plan.places k X
  have hR : baryRate a R = 0 := by
    simp only [baryRate, a, R, bary_reslot, corner_faceSlot] at hX ⊢
    exact hX
  have hcont : ∀ i, Continuous fun t : ℝ => bary (c • leg a 1 + t • R) i := fun i =>
    (continuous_bary i).comp (by fun_prop)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ≠ a, 1 / 10 < bary (c • leg a 1 + t • R) i := by
    refine eventually_all.2 fun i => ?_
    rcases eq_or_ne i a with rfl | hi
    · exact Eventually.of_forall fun _ h => absurd rfl h
    · exact ((hcont i).continuousAt.eventually (lt_mem_nhds (show
        1 / 10 < bary (c • leg a 1 + (0 : ℝ) • R) i by
          rw [zero_smul, add_zero, bary_smul_leg_one, if_neg hi]; linarith [hc.1]))).mono
        fun _ h _ => h
  filter_upwards [hev] with t ht
  have hb : ∀ i ≠ a, 1 / 10 ≤ bary (c • leg a 1) i := fun i hi => by
    rw [bary_smul_leg_one, if_neg hi]; linarith [hc.1]
  rw [straighten_eq ⟨one_pos, le_rfl⟩ (j := a) fun i hi => by linarith [ht i hi],
    straighten_eq ⟨one_pos, le_rfl⟩ (j := a) fun i hi => by linarith [hb i hi], shiftBy, shiftBy,
    window_eq_one fun i hi => (ht i hi).le, window_eq_one hb, bary_add_smul, hR, mul_zero,
    add_zero]
  abel

/-- **The plane part across a ray** is that of the linear map. -/
theorem sheetVector_plane (j : Fin 4) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) {X : ℝ × ℝ × ℝ}
    (hX : baryRate j X = 0) :
    ((plan.sheetVector k j c X).1, (plan.sheetVector k j c X).2.1) =
      cellSpread plan.places k X := by
  set l := plan.places.symm k
  set a := faceSlot plan.places k j
  set R := reslot plan.places k X
  have h := (plan.differentiableAt_cellMap_ray k a hc).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_line (c • leg a 1) R) (by simp)
  have h₁ : HasDerivAt (fun t : ℝ => place l (straighten 1 (quadSlope l) (c • leg a 1)) +
      t • placeRate l R) ((plan.sheetVector k j c X).1, (plan.sheetVector k j c X).2.1) 0 := by
    refine ((hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) h).prodMk (hasFDerivAt_fst.comp_hasDerivAt
      (0 : ℝ) (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) h))).congr_of_eventuallyEq ?_
    filter_upwards [plan.eventually_straighten_sheet k j (Ico_subset_Icc_self hc) hX] with t ht
    show _ = place l (straighten 1 (quadSlope l) (c • leg a 1 + t • R))
    rw [ht, place_add_smul]
  refine h₁.unique ?_
  simpa [cellSpread, R] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (placeRate l R)).const_add
      (place l (straighten 1 (quadSlope l) (c • leg a 1)))

/-- **The height across a ray short of the band of its face.** -/
theorem sheetVector_middle (j : Fin 4) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) (1 - band))
    {X : ℝ × ℝ × ℝ} (hX : baryRate j X = 0) :
    (plan.sheetVector k j c X).2.2 =
      Real.saturationSlope tiltRange
          (rayShare c * planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j)) *
        planForm (plan.tilt (plan.places.symm k)) (cellSpread plan.places k X) +
      (reslot plan.places k X).2.2 / 200 := by
  set l := plan.places.symm k
  set a := faceSlot plan.places k j
  set R := reslot plan.places k X with hRdef
  have hb0 : (0 : ℝ) < band := by norm_num [band]
  have hc' : c ∈ Ico (0 : ℝ) 1 := ⟨hc.1, by linarith [hc.2]⟩
  have he := isSlope_quadSlope l
  have h := hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ)
    ((plan.differentiableAt_cellMap_ray k a hc').hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_line (c • leg a 1) R) (by simp)))
  set v := straighten 1 (quadSlope l) (c • leg a 1) with hv
  obtain ⟨b₀, b₁⟩ := bary_straighten_ray he a (Ico_subset_Icc_self hc')
  have hline : Continuous fun t : ℝ => v + t • R := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, band / 4 < bary (v + t • R) i ∧
      (i ≠ a → 1 / 8 < bary (v + t • R) i) := by
    refine eventually_all.2 fun i => ?_
    rcases eq_or_ne i a with hi | hi
    · exact (((continuous_bary i).comp hline).continuousAt.eventually (lt_mem_nhds (show
        band / 4 < bary (v + (0 : ℝ) • R) i by
          rw [hi, zero_smul, add_zero, hv, b₀]; linarith [hc.2]))).mono fun _ h =>
        ⟨h, fun hne => absurd hi hne⟩
    · refine (((continuous_bary i).comp hline).continuousAt.eventually (lt_mem_nhds (show
        1 / 8 < bary (v + (0 : ℝ) • R) i by
          rw [zero_smul, add_zero, hv]
          have := abs_le.1 (b₁ i hi)
          simp only [shiftBound] at this
          linarith [hc.1]))).mono fun t h => ⟨?_, fun _ => h⟩
      simp only [band, Function.comp_apply] at h ⊢
      linarith
  set s := rayShare c
  set g := plan.tilt l
  have hval : HasDerivAt (fun t : ℝ => middleLevel l +
      Real.smoothSaturation tiltRange
        (s * planForm g (plan.faceShift k j) + t * planForm g (placeRate l R)) +
        (v.2.2 + t * R.2.2) / 200)
      (Real.saturationSlope tiltRange (s * planForm g (plan.faceShift k j)) *
        planForm g (placeRate l R) + R.2.2 / 200) 0 := by
    have haff : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => x + t * y) y 0 := fun x y => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
    exact (((Real.smoothSaturation.hasDerivAt tiltRange _).comp_of_eq (0 : ℝ) (haff _ _)
      (by simp)).const_add _).add ((haff _ _).div_const 200)
  refine h.unique (hval.congr_of_eventuallyEq ?_)
  filter_upwards [plan.eventually_straighten_sheet k j (Ico_subset_Icc_self hc') hX, hev]
    with t ht hbt
  show (cellMap plan.tiltMap l (c • leg a 1 + t • R)).2.2 = _
  have hsol : v + t • R ∈ solid := fun i => by
    have := (hbt i).1
    simp only [band] at this
    linarith
  have hdepth : band ≤ lowerDepth (v + t • R) ∧ band ≤ upperDepth (v + t • R) := by
    rw [lowerDepth_eq, upperDepth_eq]
    constructor
    · linarith [lt_min (hbt 0).1 (hbt 2).1]
    · linarith [lt_min (hbt 1).1 (hbt 3).1]
  rw [cellMap, ht, layerMap_middle plan.isTilt_tiltMap hsol hdepth.1 hdepth.2
    (one_le_quadDepth_place l a hsol fun i hi => ((hbt i).2 hi).le), place_add_smul,
    plan.place_straighten_ray k j (Ico_subset_Icc_self hc')]
  simp [tiltMap, add_assoc, add_sub_cancel_left, planForm_add, planForm_smul, l, g, s]

/-- The squeezed share of a point of a ray. -/
def squeezedShare (θ : ℝ) : ℝ :=
  θ * squeezeRate (θ ^ 2 * (2 / 9))

theorem squeezedShare_mem {θ : ℝ} (h : θ ∈ Ioo (0 : ℝ) 1) : squeezedShare θ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨-, h₁⟩ := squeezeRate_mem (θ ^ 2 * (2 / 9))
  exact ⟨mul_pos h.1 (squeezeRate_pos _),
    (mul_le_of_le_one_right h.1.le h₁).trans_lt h.2⟩

theorem exists_hasDerivAt_squeezedShare (θ : ℝ) :
    ∃ c > (0 : ℝ), HasDerivAt squeezedShare c θ := by
  have hq : HasDerivAt (fun x : ℝ => x ^ 2 * (2 / 9)) (2 * θ * (2 / 9)) θ := by
    simpa using ((hasDerivAt_id θ).fun_pow 2).mul_const (2 / 9 : ℝ)
  have h := (hasDerivAt_id θ).mul
    ((contDiff_squeezeRate.differentiable (by simp) _).hasDerivAt.comp θ hq)
  refine ⟨_, ?_, h⟩
  have := squeezeRate_pos (θ ^ 2 * (2 / 9))
  have hd := monotone_squeezeRate.deriv_nonneg (x := θ ^ 2 * (2 / 9))
  have := mul_nonneg hd (sq_nonneg θ)
  simp only [Function.comp_apply, id_eq]
  nlinarith

/-- **The derivatives of a squeezed cell at a point of a ray.** -/
theorem exists_ray_tangents (j : Fin 4) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (X : ℝ × ℝ × ℝ) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
      fderiv ℝ (plan.cellSpace k) (θ • leg j 1) (leg j 1) =
          a • plan.rayVelocity k j (squeezedShare θ) ∧
        fderiv ℝ (plan.cellSpace k) (θ • leg j 1) X =
          b • plan.sheetVector k j (squeezedShare θ) X +
            e • plan.rayVelocity k j (squeezedShare θ) := by
  set F := leg j 1 with hF
  set l := plan.places.symm k
  have hsq : ∀ x : ℝ, squeeze (x • F) = squeezedShare x • F := fun x => by
    have hr : radiusSq (x • F) = x ^ 2 * (2 / 9) := by
      rw [hF, ← radiusSq_leg_one j]
      simp [radiusSq]
      ring
    rw [squeeze, hr, smul_smul, squeezedShare, mul_comm]
  have hd : DifferentiableAt ℝ squeeze (θ • F) := contDiff_squeeze.differentiable (by simp) _
  have hR : reslot plan.places k (squeeze (θ • F)) =
      squeezedShare θ • leg (faceSlot plan.places k j) 1 := by
    rw [hsq, reslot_smul, hF, reslot_leg_one]
  have hcell := plan.differentiableAt_cellMap_ray k (faceSlot plan.places k j)
    (Ioo_subset_Ico_self (squeezedShare_mem hθ))
  have hΦ : ∀ v, fderiv ℝ (plan.cellSpace k) (θ • F) v =
      fderiv ℝ (cellMap plan.tiltMap l) (squeezedShare θ • leg (faceSlot plan.places k j) 1)
        (reslot plan.places k (fderiv ℝ squeeze (θ • F) v)) := fun v => by
    have hr := (contDiff_reslot plan.places k).differentiable (by simp) (squeeze (θ • F))
    rw [← fderiv_reslot_apply plan.places k (squeeze (θ • F))]
    exact DFunLike.congr_fun ((show HasFDerivAt (plan.cellSpace k) _ _ from
      ((hR ▸ hcell).hasFDerivAt.comp (θ • F) (hr.hasFDerivAt.comp _ hd.hasFDerivAt))).fderiv) v
        |>.trans (by rw [hR]; rfl)
  obtain ⟨a, ha, hshare⟩ := exists_hasDerivAt_squeezedShare θ
  have h₁ : fderiv ℝ squeeze (θ • F) F = a • F := by
    refine (hd.hasFDerivAt.comp_hasDerivAt θ (by simpa using (hasDerivAt_id θ).smul_const F)).unique
      ((hshare.smul_const F).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_))
    exact hsq x
  set e := fderiv ℝ (fun v => squeezeRate (radiusSq v)) (θ • F) X
  have h₂ : fderiv ℝ squeeze (θ • F) X =
      squeezeRate (radiusSq (θ • F)) • X + (e * θ) • F := by
    have hrate := (((contDiff_squeezeRate.comp contDiff_radiusSq).differentiable (by simp)
      (θ • F)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line (θ • F) X) (by simp))
    refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line (θ • F) X)
      (by simp)).unique ?_
    refine (hrate.smul (hasDerivAt_line (θ • F) X)).congr_deriv ?_
    simp [e, mul_smul, Function.comp_def]
  refine ⟨a, ha, _, squeezeRate_pos (radiusSq (θ • F)), e * θ, ?_, ?_⟩
  · rw [hΦ, h₁, reslot_smul, map_smul, hF, reslot_leg_one]
    rfl
  · rw [hΦ, h₂, reslot_add, reslot_smul, reslot_smul, map_add, map_smul, map_smul, hF,
      reslot_leg_one]
    rfl

/-- **The velocity and the framing of a squeezed leg near its face.** -/
theorem exists_leg_tangents (j : Fin 4) {u : ℝ} (hu : u ∈ Ico (15 / 17 : ℝ) 1) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
      fderiv ℝ (plan.cellSpace k) (leg j u) (deriv (leg j) u) =
          a • plan.rayVelocity k j (squeezedShare ((3 + 17 * u) / 20)) ∧
        fderiv ℝ (plan.cellSpace k) (leg j u) (legFraming j u) =
          b • plan.sheetVector k j (squeezedShare ((3 + 17 * u) / 20)) (faceFraming j) +
            e • plan.rayVelocity k j (squeezedShare ((3 + 17 * u) / 20)) := by
  have hu' : 4 / 5 < u := by linarith [hu.1]
  have hlin : leg j =ᶠ[𝓝 u] fun x => ((3 + 17 * x) / 20) • leg j 1 :=
    (eventually_gt_nhds hu').mono fun x hx => by
      rw [DualModel.leg_eq_smul hx.le]
      congr 1
      ring
  have hd : deriv (leg j) u = (17 / 20 : ℝ) • leg j 1 := by
    rw [hlin.deriv_eq]
    refine HasDerivAt.deriv ?_
    simpa using ((((hasDerivAt_id u).const_mul (17 : ℝ)).const_add 3).div_const 20).smul_const
      (leg j 1)
  have hfr : legFraming j u = faceFraming j := by
    rw [legFraming, DualModel.blend_eq_one (by
      rw [DualModel.abs_height (by linarith)]; linarith [hu.1]), faceFraming]
    simp
  obtain ⟨a, ha, b, hb, e, h₁, h₂⟩ := plan.exists_ray_tangents k j
    (θ := (3 + 17 * u) / 20) ⟨by linarith, by linarith [hu.2]⟩ (faceFraming j)
  refine ⟨17 / 20 * a, by positivity, b, hb, e, ?_, ?_⟩
  · rw [hlin.self_of_nhds, hd, map_smul, h₁, smul_smul]
  · rw [hlin.self_of_nhds, hfr, h₂]

/-- **The derivative of a squeezed cell at the coupon.** -/
theorem fderiv_cellSpace_core (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ DualModel.openTetrahedron) (hr : radiusSq w < innerRadiusSq) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (plan.cellSpace k) w v =
      ((cellSpread plan.places k v).1 / 50, (cellSpread plan.places k v).2 / 50,
        plan.couponRate (plan.places.symm k) * v.2.2 / 50) := by
  set l := plan.places.symm k
  set G := fun x : ℝ × ℝ × ℝ => ((place l 0).1 + (cellSpread plan.places k x).1 / 50,
    (place l 0).2 + (cellSpread plan.places k x).2 / 50,
    middleLevel l + plan.couponRate l * x.2.2 / 50)
  have hG : DifferentiableAt ℝ G w := by
    have h := (contDiff_cellSpread plan.places k).differentiable (by simp) w
    have h₁ : DifferentiableAt ℝ (fun x => (cellSpread plan.places k x).1) w := h.fst
    have h₂ : DifferentiableAt ℝ (fun x => (cellSpread plan.places k x).2) w := h.snd
    have hz : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ => x.2.2) w := by fun_prop
    exact ((h₁.mul_const (50 : ℝ)⁻¹).const_add _).prodMk
      (((h₂.mul_const (50 : ℝ)⁻¹).const_add _).prodMk
        (((hz.const_mul _).mul_const (50 : ℝ)⁻¹).const_add _))
  have he : plan.cellSpace k =ᶠ[𝓝 w] G := by
    filter_upwards [DualModel.isOpen_openTetrahedron.mem_nhds hw,
      contDiff_radiusSq.continuous.continuousAt.eventually (gt_mem_nhds hr)] with x hx hxr
    exact plan.cellSpace_core k hc hs (fun i => (hx i).le) hxr.le
  rw [he.fderiv_eq]
  refine (hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line w v) (by simp)).unique ?_
  have haff : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => x + t * y) y 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  refine ((haff ((place l 0).1 + (cellSpread plan.places k w).1 / 50) _).prodMk
    ((haff ((place l 0).2 + (cellSpread plan.places k w).2 / 50) _).prodMk
      (haff (middleLevel l + plan.couponRate l * w.2.2 / 50) _))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  simp [G, cellSpread_add, cellSpread_smul]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end PatternPlan

end DefectTQFT.MoveBall

end
