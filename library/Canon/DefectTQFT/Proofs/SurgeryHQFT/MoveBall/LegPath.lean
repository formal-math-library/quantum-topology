/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Squeeze
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Tilt

/-!
# The squeezed cells of a plan near the coupon and along their rays

Near the centre a squeezed cell is affine: a small copy of the model around the middle of its
quadrilateral, with the height at the rate of the coupon.  On the ray from the centre to the
middle of a face it runs in the plane straight to the middle of the shadow of the face, with the
tilted height, and short of the face it stands vertically over that middle.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.cellSpace`: a squeezed cell.
* `DefectTQFT.MoveBall.PatternPlan.faceShift`: from the middle of a quadrilateral to that of a
  face.
* `DefectTQFT.MoveBall.rayShare`: how far a point of a ray has gone in the plane.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.cellSpace_core`: the affine part.
* `DefectTQFT.MoveBall.PatternPlan.cellSpace_ray`: a point of a ray.
* `DefectTQFT.MoveBall.PatternPlan.cellMap_ray_middle`,
  `DefectTQFT.MoveBall.PatternPlan.cellMap_ray_end`: the two regimes of a ray.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg)

/-! ### Points inside a layer -/

theorem sixteen_le_sideForm (l : Fin 5) (a : Fin 4) :
    16 ≤ sideForm l a (position (quad l (a + 2))) ∧
      16 ≤ sideForm l a (position (quad l (a + 3))) := by
  fin_cases l <;> fin_cases a <;> simp [sideForm, edgeForm, quad, position] <;> norm_num

/-- A point with three substantial weights is over the core of its quadrilateral. -/
theorem one_le_quadDepth_place (l : Fin 5) {v : ℝ × ℝ × ℝ} (a : Fin 4) (hv : v ∈ solid)
    (h : ∀ i ≠ a, 1 / 8 ≤ bary v i) : 1 ≤ quadDepth l (place l v) := by
  have key : ∀ i, 1 ≤ sideForm l i (place l v) := fun i => by
    rw [sideForm_place]
    obtain ⟨c₂, c₃⟩ := sixteen_le_sideForm l i
    rcases eq_or_ne (i + 2) a with rfl | hne
    · have hne : i + 3 ≠ i + 2 := (by decide : ∀ i : Fin 4, i + 3 ≠ i + 2) i
      nlinarith [h _ hne, hv (i + 2)]
    · nlinarith [h _ hne, hv (i + 3)]
  exact le_min (le_min (key 0) (key 1)) (le_min (key 2) (key 3))

/-- **Between the bands of the two sides a layer is the plane map with the tilted height.** -/
theorem layerMap_middle {τ : Fin 5 → ℝ × ℝ → ℝ} (hτ : IsTilt τ) {l : Fin 5} {v : ℝ × ℝ × ℝ}
    (hv : v ∈ solid) (hA : band ≤ lowerDepth v) (hB : band ≤ upperDepth v)
    (hq : 1 ≤ quadDepth l (place l v)) :
    layerMap τ l v =
      ((place l v).1, (place l v).2, middleLevel l + τ l (place l v) + v.2.2 / 200) := by
  obtain ⟨m₀, m₁, m₂⟩ := middleLevel_add_mem hq ((hτ l).2 (place l v))
  obtain ⟨z₀, z₁⟩ := abs_le.1 (abs_vertical_le hv)
  have e := lensHeight_middle band_pos hA hB
  have hh₀ : 2 * cuff ≤ lensHeight band v := by rw [e]; simp only [cuff]; linarith
  have hh₁ : lensHeight band v ≤ 1 - 2 * cuff := by rw [e]; simp only [cuff]; linarith
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show layerHeight _ _ _ _ _ _ = _
  rw [layerHeight_middle m₀ m₁ m₂ hh₀ hh₁, e]
  simp only [rate]
  ring

/-! ### The middles of the faces -/

theorem leg_one_eq (j : Fin 4) : leg j 1 = (-1 / 3 : ℝ) • vertex j := by
  rw [DualModel.leg_one, Finset.sum_erase_eq_sub (Finset.mem_univ j), Fin.sum_univ_four]
  fin_cases j <;> simp [vertex] <;> norm_num

theorem radiusSq_leg_one (j : Fin 4) : radiusSq (leg j 1) = 2 / 9 := by
  rw [leg_one_eq]
  fin_cases j <;> simp [radiusSq, vertex] <;> norm_num

theorem bary_smul_leg_one (c : ℝ) (j i : Fin 4) :
    bary (c • leg j 1) i = if i = j then (1 - c) / 4 else 1 / 4 + c / 12 := by
  rw [leg_one_eq, smul_smul, bary_smul, DualModel.bary_vertex]
  split_ifs with h₁ h₂ h₂
  · ring
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · ring

theorem smul_leg_one_mem (a : Fin 4) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    c • leg a 1 ∈ solid := fun i => by
  rw [bary_smul_leg_one]
  split <;> linarith [hc.1, hc.2]

/-- A point of a ray inside is a point of a piece. -/
theorem isPiecePoint_smul_leg_one (a : Fin 4) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    IsPiecePoint (c • leg a 1) := by
  rcases lt_or_ge (1 / 400 : ℝ) ((1 - c) / 4) with hlt | hle
  · refine Or.inl ⟨fun i => ?_, fun i k hik => ?_⟩
    · rw [bary_smul_leg_one]
      split <;> linarith [hc.1]
    · simp only [bary_smul_leg_one]
      split_ifs with h₁ h₂ h₂
      · exact absurd (h₁.trans h₂.symm) hik
      all_goals linarith [hc.1, hc.2]
  · refine Or.inr ⟨a, ?_, ?_, fun i hi => ?_⟩
    · rw [bary_smul_leg_one, if_pos rfl]; linarith [hc.2]
    · rw [bary_smul_leg_one, if_pos rfl]; exact hle
    · rw [bary_smul_leg_one, bary_smul_leg_one, if_neg hi, if_pos rfl]; ring

/-- The rise along a gentle direction is bounded. -/
theorem IsSlope.abs_rise_le {e : ℝ × ℝ} (he : IsSlope e) (a : Fin 4) : |rise e a| ≤ 3 / 2 :=
  (MoveBall.abs_rise_le (m := 1 / 3) (by norm_num) (by simpa using he.isScale.abs_fst_le)
    (by simpa using he.isScale.abs_snd_le) a).trans (by norm_num)

/-- The share of the way in the plane of a straightened point of a ray. -/
def rayShare (c : ℝ) : ℝ :=
  c + push (1 - c)

theorem rayShare_of_le {c : ℝ} (h : c ≤ 199 / 200) : rayShare c = c := by
  rw [rayShare, push_eq_zero (by linarith), add_zero]

theorem rayShare_of_ge {c : ℝ} (h : 1 - shiftBound / 2 ≤ c) (h₁ : c ≤ 1) : rayShare c = 1 := by
  rw [rayShare, push_eq (by rw [abs_of_nonneg (by linarith)]; linarith)]
  ring

/-- **A straightened point of a ray**: the point of the same ray with the share of the way, moved
along the fibre. -/
theorem straighten_ray {e : ℝ × ℝ} (a : Fin 4) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    straighten 1 e (c • leg a 1) =
      along e (rayShare c • leg a 1) (push (1 - c) * rise e a) := by
  have hb : ∀ i ≠ a, 1 / 10 ≤ bary (c • leg a 1) i := fun i hi => by
    rw [bary_smul_leg_one, if_neg hi]; linarith [hc.1]
  have h4 : 4 * bary (c • leg a 1) a = 1 - c := by
    rw [bary_smul_leg_one, if_pos rfl]; ring
  rw [straighten_eq ⟨one_pos, le_rfl⟩ (j := a) fun i hi => by linarith [hb i hi], shiftBy,
    window_eq_one hb, h4, scaledPush_one, mul_one, slide, along, rayShare, add_smul, smul_add, mul_smul]
  abel

/-- The weights of a straightened point of a ray. -/
theorem bary_straighten_ray {e : ℝ × ℝ} (he : IsSlope e) (a : Fin 4) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) :
    bary (straighten 1 e (c • leg a 1)) a = (1 - c) / 4 ∧
      ∀ i ≠ a, |bary (straighten 1 e (c • leg a 1)) i - (1 / 4 + c / 12)| ≤ shiftBound := by
  have hw := smul_leg_one_mem a hc
  have hb : ∀ i ≠ a, 1 / 800 ≤ bary (c • leg a 1) i := fun i hi => by
    rw [bary_smul_leg_one, if_neg hi]; linarith [hc.1]
  rw [straighten_eq ⟨one_pos, le_rfl⟩ hb]
  refine ⟨by rw [bary_add_slide he.isScale, bary_smul_leg_one, if_pos rfl], fun i hi => ?_⟩
  have h := abs_bary_shift_le he.isScale i a (hw a)
  rwa [bary_smul_leg_one c a i, if_neg hi] at h

namespace PatternPlan

variable (plan : PatternPlan) (k : Fin 5)

/-- **The squeezed cell that misses `k`**, in the coordinates of the model. -/
def cellSpace (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cellMap plan.tiltMap (plan.places.symm k) (reslot plan.places k (squeeze w))

theorem cellChart_squeezedCells_eq {P : Finset (Fin 5)}
    (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) :
    cellChart ((squeezedCells plan.isTilt_tiltMap ho).cell k) w = plan.cellSpace k w := by
  rw [cellChart_squeezedCells, Function.comp_apply]
  exact cellChart_patternCell _ (fun l => (plan.isTilt_tiltMap l).1.continuous) _ k
    (squeeze_mem hw)

theorem cellChart_squeezedCells_eventuallyEq {P : Finset (Fin 5)}
    (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ DualModel.openTetrahedron) :
    cellChart ((squeezedCells plan.isTilt_tiltMap ho).cell k) =ᶠ[𝓝 w] plan.cellSpace k := by
  filter_upwards [DualModel.isOpen_openTetrahedron.mem_nhds hw] with v hv
  exact plan.cellChart_squeezedCells_eq k ho fun i => (hv i).le

/-- The rates of the coupons are small. -/
def IsSlow : Prop :=
  ∀ l, |plan.couponRate l| ≤ 1 / 8

/-- **Near the centre a squeezed cell is affine.** -/
theorem cellSpace_core (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid)
    (hr : radiusSq w ≤ innerRadiusSq) :
    plan.cellSpace k w =
      ((place (plan.places.symm k) 0).1 + (cellSpread plan.places k w).1 / 50,
        (place (plan.places.symm k) 0).2 + (cellSpread plan.places k w).2 / 50,
        middleLevel (plan.places.symm k) + plan.couponRate (plan.places.symm k) * w.2.2 / 50) := by
  set l := plan.places.symm k with hl
  set R := reslot plan.places k w with hR
  have hRm : R ∈ solid := reslot_mem _ _ hw
  rw [cellSpace, squeeze_eq_smul hr, reslot_smul, ← hR, ← hl]
  set v := (1 / 50 : ℝ) • R with hv
  have hb : ∀ i, 49 / 200 ≤ bary v i := fun i => by
    rw [hv, bary_smul]; linarith [hRm i]
  have hst : straighten 1 (quadSlope l) v = v := straighten_eq_self fun i => by
    by_contra hne
    linarith [(shiftBy_ne_zero (c := 1) ⟨one_pos, le_rfl⟩ hne).1, hb i]
  have hvm : v ∈ solid := fun i => by linarith [hb i]
  have hdepth : band ≤ lowerDepth v ∧ band ≤ upperDepth v := by
    simp only [lowerDepth_eq, upperDepth_eq, band]
    constructor
    · linarith [le_min (hb 0) (hb 2)]
    · linarith [le_min (hb 1) (hb 3)]
  rw [cellMap, hst, layerMap_middle plan.isTilt_tiltMap hvm hdepth.1 hdepth.2
    (one_le_quadDepth_place l 0 hvm fun i _ => by linarith [hb i])]
  have hp : place l v = place l 0 + (1 / 50 : ℝ) • cellSpread plan.places k w := by
    rw [hv, hR, ← reslot_smul, hl, place_reslot, cellSpread_smul]
  have hform := hc k w
  rw [← hl, ← hR] at hform
  have hR₁ := abs_le.1 (abs_vertical_le hRm)
  have hz : |w.2.2| ≤ 17 / 40 :=
    abs_le_of_sq_le_sq (by
      simp only [radiusSq, innerRadiusSq] at hr
      nlinarith [sq_nonneg w.1, sq_nonneg w.2.1]) (by norm_num)
  have hprod : |plan.couponRate l * w.2.2| ≤ 1 / 8 * (17 / 40) := by
    rw [abs_mul]
    exact mul_le_mul (hs l) hz (abs_nonneg _) (by norm_num)
  obtain ⟨p₀, p₁⟩ := abs_le.1 hprod
  have hlin : plan.tiltMap l (place l v) =
      planForm (plan.tilt l) (cellSpread plan.places k w) / 50 := by
    rw [tiltMap, hp, add_sub_cancel_left, planForm_smul, Real.smoothSaturation.of_abs_le]
    · ring
    · norm_num [tiltRange]
    · rw [abs_le]
      simp only [tiltRange]
      constructor <;> linarith [hR₁.1, hR₁.2]
  rw [hlin, hp]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp; ring
  · simp; ring
  · simp [hv]; linarith

/-! ### The rays to the faces -/

/-- From the middle of the quadrilateral to the middle of the face opposite `j`, in the plane. -/
def faceShift (j : Fin 4) : ℝ × ℝ :=
  cellSpread plan.places k (leg j 1)

theorem reslot_leg_one (o : Equiv.Perm (Fin 5)) (j : Fin 4) :
    reslot o k (leg j 1) = leg (faceSlot o k j) 1 := by
  rw [leg_one_eq, leg_one_eq, reslot_smul, reslot_vertex]

/-- A point of a ray of a squeezed cell. -/
theorem cellSpace_ray (j : Fin 4) (c : ℝ) :
    plan.cellSpace k (c • leg j 1) = cellMap plan.tiltMap (plan.places.symm k)
      ((c * squeezeRate (c ^ 2 * (2 / 9))) • leg (faceSlot plan.places k j) 1) := by
  have hr : radiusSq (c • leg j 1) = c ^ 2 * (2 / 9) := by
    rw [← radiusSq_leg_one j]
    simp [radiusSq]
    ring
  rw [cellSpace, squeeze, hr, smul_smul, reslot_smul, reslot_leg_one, mul_comm c]

/-- The place of a straightened point of a ray. -/
theorem place_straighten_ray (j : Fin 4) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    place (plan.places.symm k) (straighten 1 (quadSlope (plan.places.symm k))
        (c • leg (faceSlot plan.places k j) 1)) =
      place (plan.places.symm k) 0 + rayShare c • plan.faceShift k j := by
  rw [straighten_ray _ hc, place_along, ← reslot_leg_one, ← reslot_smul, place_reslot,
    cellSpread_smul, faceShift]

/-- **Short of the band of its face a ray runs straight in the plane with the tilted height.** -/
theorem cellMap_ray_middle (j : Fin 4) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hd : band ≤ 1 - c) :
    cellMap plan.tiltMap (plan.places.symm k) (c • leg (faceSlot plan.places k j) 1) =
      ((place (plan.places.symm k) 0).1 + rayShare c * (plan.faceShift k j).1,
        (place (plan.places.symm k) 0).2 + rayShare c * (plan.faceShift k j).2,
        middleLevel (plan.places.symm k) + Real.smoothSaturation tiltRange
            (rayShare c * planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j)) +
          (rayShare c * (leg (faceSlot plan.places k j) 1).2.2 +
            push (1 - c) * rise (quadSlope (plan.places.symm k)) (faceSlot plan.places k j)) /
              200) := by
  set l := plan.places.symm k
  set a := faceSlot plan.places k j
  have he := isSlope_quadSlope l
  obtain ⟨ha, hi⟩ := bary_straighten_ray he a hc
  have hsm := straighten_mem he.isScale (smul_leg_one_mem a hc)
  have hb : ∀ i ≠ a, 49 / 200 ≤ bary (straighten 1 (quadSlope l) (c • leg a 1)) i := fun i hne => by
    have := abs_le.1 (hi i hne)
    simp only [shiftBound] at this
    linarith [hc.1]
  have hall : ∀ i, band / 4 ≤ bary (straighten 1 (quadSlope l) (c • leg a 1)) i := fun i => by
    rcases eq_or_ne i a with rfl | hne
    · rw [ha]; linarith
    · simp only [band]; linarith [hb i hne]
  have hdepth : band ≤ lowerDepth (straighten 1 (quadSlope l) (c • leg a 1)) ∧
      band ≤ upperDepth (straighten 1 (quadSlope l) (c • leg a 1)) := by
    rw [lowerDepth_eq, upperDepth_eq]
    constructor
    · linarith [le_min (hall 0) (hall 2)]
    · linarith [le_min (hall 1) (hall 3)]
  rw [cellMap, layerMap_middle plan.isTilt_tiltMap hsm hdepth.1 hdepth.2
    (one_le_quadDepth_place l a hsm fun i hne => by linarith [hb i hne]),
    plan.place_straighten_ray k j hc, straighten_ray a hc, along_vertical]
  simp only [l, a, tiltMap, add_sub_cancel_left, planForm_smul]
  simp

/-- **Short of its face a ray stands over the middle of the shadow of the face.** -/
theorem cellMap_ray_end (j : Fin 4) {c : ℝ} (hc : 1 - shiftBound / 2 ≤ c) (hc₁ : c ≤ 1) :
    cellMap plan.tiltMap (plan.places.symm k) (c • leg (faceSlot plan.places k j) 1) =
      ((place (plan.places.symm k) 0).1 + (plan.faceShift k j).1,
        (place (plan.places.symm k) 0).2 + (plan.faceShift k j).2,
        fibreHeight plan.tiltMap (plan.places.symm k)
          (along (quadSlope (plan.places.symm k)) (leg (faceSlot plan.places k j) 1)
            ((1 - c) * rise (quadSlope (plan.places.symm k)) (faceSlot plan.places k j)))) := by
  have h0 : 0 ≤ c := by simp only [shiftBound] at hc; linarith
  have hs := rayShare_of_ge hc hc₁
  have hp : push (1 - c) = 1 - c :=
    push_eq (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [cellMap, layerMap, plan.place_straighten_ray k j ⟨h0, hc₁⟩, straighten_ray _ ⟨h0, hc₁⟩, hs,
    hp, one_smul, one_smul]
  simp

end PatternPlan

end DefectTQFT.MoveBall

end
