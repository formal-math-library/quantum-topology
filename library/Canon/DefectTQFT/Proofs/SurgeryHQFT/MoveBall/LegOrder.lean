/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegHeight
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegRegimes
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanShape

/-!
# Left and right along the legs of a coupon

The offset of a point of a leg is the form of its position from left to right on its place less
the middle of the quadrilateral.  Next to the coupon it is a fiftieth of the offset in the model,
along the ray it is the share of the way times the offset of the middle of the face.  Two legs
leaving a coupon upwards, or downwards, never change sides at the same height, and a leg that
turns stands exactly over the middle of its face once it is back across the middle level.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.legOffset`, `DefectTQFT.MoveBall.PatternPlan.IsOrdered`.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.read_leg_port`: the offset seen in the column.
* `DefectTQFT.MoveBall.PatternPlan.legOffset_lt`: left stays left at equal heights.
* `DefectTQFT.MoveBall.PatternPlan.legOffset_eq_faceOffset`: past the middle level a turned leg
  stands over the middle of its face.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.DualModel

/-- The other leg leaving the coupon in the same direction is on the other side. -/
theorem side_add_two (j : Fin 4) : DualModel.side (j + 2) = -DualModel.side j := by
  fin_cases j <;> first | rfl | exact (neg_neg (1 : ℝ)).symm

theorem isUpper_add_two (j : Fin 4) : DualModel.isUpper (j + 2) = DualModel.isUpper j := by
  fin_cases j <;> rfl

theorem height_add_two (j : Fin 4) (u : ℝ) :
    DualModel.height (j + 2) u = DualModel.height j u := by
  rw [DualModel.height, DualModel.height, isUpper_add_two]

/-- The angle of the piece is between minus a right angle and zero. -/
theorem angle_mem (z : ℝ) : DualModel.angle z ∈ Icc (-(Real.pi / 2)) 0 := by
  have a₀ := Real.smoothTransition.nonneg (10 * z + 2)
  have a₁ := Real.smoothTransition.le_one (10 * z + 2)
  have b₀ := Real.smoothTransition.nonneg (10 * z - 1)
  have b₁ := Real.smoothTransition.le_one (10 * z - 1)
  rw [DualModel.angle]
  constructor <;> nlinarith [Real.pi_pos]

end DefectTQFT.DualModel

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg)

namespace PatternPlan

variable (plan : PatternPlan) (k : Fin 5) (j : Fin 4)

/-- The offset from left to right of a point of a leg. -/
def legOffset (u : ℝ) : ℝ :=
  planForm (plan.across (plan.places.symm k))
    (((plan.cellSpace k (leg j u)).1, (plan.cellSpace k (leg j u)).2.1) -
      place (plan.places.symm k) 0)

/-- The offset of the middle of a face. -/
def faceOffset : ℝ :=
  planForm (plan.across (plan.places.symm k)) (plan.faceShift k j)

/-- The offset of a vector of the model. -/
def modelOffset (w : ℝ × ℝ × ℝ) : ℝ :=
  planForm (plan.across (plan.places.symm k)) (cellSpread plan.places k w)

/-- **A plan keeps left on the left**: the two horizontal directions of the model run to the
right, of two legs leaving a coupon in the same direction at most one turns, straight ones end on
their sides and one that turns ends clearly outside the other and outside the coupon. -/
structure IsOrdered : Prop where
  east : ∀ k, 0 < plan.modelOffset k (1, 0, 0)
  north : ∀ k, 0 < plan.modelOffset k (0, 1, 0)
  single : ∀ k j, plan.IsTurned k j → ¬ plan.IsTurned k (j + 2)
  apart : ∀ k j, ¬ plan.IsTurned k j → ¬ plan.IsTurned k (j + 2) →
    0 < DualModel.side j * plan.faceOffset k j
  outer : ∀ k j, plan.IsTurned k j →
    DualModel.side j * plan.faceOffset k (j + 2) <
      199 / 200 * (DualModel.side j * plan.faceOffset k j)
  outside : ∀ k j, plan.IsTurned k j → ∀ i,
    3 / 50 * |plan.faceOffset k i| < 3 / 4 * (DualModel.side j * plan.faceOffset k j)

variable {plan} {k} {j}

theorem modelOffset_add (v w : ℝ × ℝ × ℝ) :
    plan.modelOffset k (v + w) = plan.modelOffset k v + plan.modelOffset k w := by
  rw [modelOffset, cellSpread_add, planForm_add, modelOffset, modelOffset]

theorem modelOffset_smul (c : ℝ) (w : ℝ × ℝ × ℝ) :
    plan.modelOffset k (c • w) = c * plan.modelOffset k w := by
  rw [modelOffset, cellSpread_smul, planForm_smul, modelOffset]

theorem modelOffset_eq (w : ℝ × ℝ × ℝ) : plan.modelOffset k w =
    w.1 * plan.modelOffset k (1, 0, 0) + w.2.1 * plan.modelOffset k (0, 1, 0) +
      w.2.2 * plan.modelOffset k (0, 0, 1) := by
  rw [← modelOffset_smul, ← modelOffset_smul, ← modelOffset_smul, ← modelOffset_add,
    ← modelOffset_add]
  congr 1
  ext <;> simp

theorem modelOffset_vertex (i : Fin 4) :
    plan.modelOffset k (vertex i) = -3 * plan.faceOffset k i := by
  rw [faceOffset, faceShift, ← planForm_smul, ← cellSpread_smul, leg_one_eq, smul_smul]
  norm_num [modelOffset]

/-- In the model the offset is bounded by those of the middles of the faces. -/
theorem abs_modelOffset_le {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) {M : ℝ}
    (hM : ∀ i, |plan.faceOffset k i| ≤ M) : |plan.modelOffset k w| ≤ 3 * M := by
  have hsum := DualModel.sum_bary w
  rw [Fin.sum_univ_four] at hsum
  rw [← DualModel.sum_bary_smul_vertex w, Fin.sum_univ_four, modelOffset_add, modelOffset_add,
    modelOffset_add]
  simp only [modelOffset_smul, modelOffset_vertex]
  have h := fun i => abs_le.1 (hM i)
  rw [abs_le]
  constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left (h 0).1 (hw 0), mul_le_mul_of_nonneg_left (h 0).2 (hw 0),
      mul_le_mul_of_nonneg_left (h 1).1 (hw 1), mul_le_mul_of_nonneg_left (h 1).2 (hw 1),
      mul_le_mul_of_nonneg_left (h 2).1 (hw 2), mul_le_mul_of_nonneg_left (h 2).2 (hw 2),
      mul_le_mul_of_nonneg_left (h 3).1 (hw 3), mul_le_mul_of_nonneg_left (h 3).2 (hw 3)]

/-- **The offset at the coupon.** -/
theorem legOffset_core (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (15 / 17)) :
    plan.legOffset k j u = plan.modelOffset k (leg j u) / 50 := by
  rw [legOffset, plan.cellSpace_core k hc hs (leg_mem_solid j ⟨hu.1, by linarith [hu.2]⟩)
    ((radiusSq_leg_le j hu).trans (by norm_num [innerRadiusSq]))]
  simp [modelOffset, planForm]
  ring

/-- **The offset along the ray.** -/
theorem legOffset_ray {u : ℝ} (hu : u ∈ Icc (4 / 5 : ℝ) 1) :
    plan.legOffset k j u = rayShare (shareAt u) * plan.faceOffset k j := by
  have hm : shareAt u ∈ Icc (0 : ℝ) 1 :=
    squeezedShare_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h := plan.place_straighten_ray k j hm
  have e : plan.cellSpace k (leg j u) = cellMap plan.tiltMap (plan.places.symm k)
      (shareAt u • leg (faceSlot plan.places k j) 1) := by
    rw [DualModel.leg_eq_smul hu.1, cellSpace_ray, shareAt, squeezedShare]
    ring_nf
  rw [legOffset, e, faceOffset, ← planForm_smul]
  simp only [cellMap, layerMap, h, add_sub_cancel_left, Prod.mk.eta]

theorem shareAt_le_rayShare {c : ℝ} (hc : c ≤ 1) : c ≤ rayShare c :=
  le_add_of_nonneg_right (push_mem (d := 1 - c) (by linarith)).1

/-- **The height along the ray short of its last two hundredth.** -/
theorem legZ_ray {u : ℝ} (hu : u ∈ Icc (4 / 5 : ℝ) 1) (h : shareAt u ≤ 199 / 200) :
    plan.legZ k j u = middleLevel (plan.places.symm k) +
      Real.smoothSaturation tiltRange (shareAt u * plan.legRise k j) +
        shareAt u * plan.slotSign k j / 600 := by
  have hm : shareAt u ∈ Icc (0 : ℝ) 1 :=
    squeezedShare_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [legZ_eq_rayHeight hu.1, plan.cellMap_ray_middle k j hm (by simp only [band]; linarith), rayShare_of_le h, push_eq_zero (by linarith), leg_one_height]
  simp only [legRise, slotSign]
  ring

/-- Two legs at one height next to the coupon are at one point of their ways. -/
theorem eq_of_legZ_core (hc : plan.IsCoreTilt) (hs : plan.IsSteep) {u v : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (15 / 17)) (hv : v ∈ Ico (0 : ℝ) (15 / 17))
    (h : plan.legZ k (j + 2) u = plan.legZ k j v) : u = v := by
  rw [legZ_core hc hs.slow hu, legZ_core hc hs.slow hv, DualModel.height_add_two] at h
  have hr : plan.couponRate (plan.places.symm k) ≠ 0 := fun e => by
    have := hs.fast (plan.places.symm k)
    rw [e, abs_zero] at this
    norm_num at this
  have he : DualModel.height j u = DualModel.height j v := mul_left_cancel₀ hr (by linarith)
  rcases (abs_eq zero_le_one).1 (DualModel.abs_outward (DualModel.isUpper j)) with e | e <;>
    simp only [DualModel.height, e] at he <;> linarith

/-- At one point of their ways next to the coupon left is left. -/
theorem legOffset_lt_core (hc : plan.IsCoreTilt) (hs : plan.IsSlow) (ho : plan.IsOrdered) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (15 / 17)) :
    0 < DualModel.side j * (plan.legOffset k j u - plan.legOffset k (j + 2) u) := by
  rw [legOffset_core hc hs hu, legOffset_core hc hs hu, modelOffset_eq, modelOffset_eq (leg (j + 2) u)]
  simp only [leg, DualModel.turn, DualModel.height_add_two, DualModel.side_add_two]
  obtain ⟨a₀, a₁⟩ := DualModel.angle_mem (DualModel.height j u)
  have hs1 : DualModel.side j * DualModel.side j = 1 := by
    rw [← abs_mul_abs_self, DualModel.abs_side, one_mul]
  have hpos : 0 < -Real.sin (DualModel.angle (DualModel.height j u)) * plan.modelOffset k (1, 0, 0) +
      Real.cos (DualModel.angle (DualModel.height j u)) * plan.modelOffset k (0, 1, 0) := by
    rcases a₀.eq_or_lt with h | h
    · simp [← h, ho.east k]
    · have hcos : 0 < Real.cos (DualModel.angle (DualModel.height j u)) :=
        Real.cos_pos_of_mem_Ioo ⟨h, by linarith [Real.pi_pos]⟩
      have hsin : Real.sin (DualModel.angle (DualModel.height j u)) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le a₁ (by linarith [Real.pi_pos])
      nlinarith [mul_pos hcos (ho.north k), mul_nonneg (neg_nonneg.2 hsin) (ho.east k).le]
  have key := mul_pos (mul_pos (show (0 : ℝ) < 1 / 25 by norm_num)
    (DualModel.radius_pos (DualModel.height j u))) hpos
  refine key.trans_eq ?_
  linear_combination -(DualModel.radius (DualModel.height j u) / 25 *
    (-Real.sin (DualModel.angle (DualModel.height j u)) * plan.modelOffset k (1, 0, 0) +
      Real.cos (DualModel.angle (DualModel.height j u)) * plan.modelOffset k (0, 1, 0))) * hs1

theorem shareAt_low : shareAt (15 / 17) = 18 / 1000 := by
  rw [shareAt, squeezedShare, squeezeRate, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by norm_num [innerRadiusSq])
      (by norm_num [innerRadiusSq, outerRadiusSq]))]
  norm_num

theorem shareAt_pos_mem {u : ℝ} (hu : u ∈ Icc (4 / 5 : ℝ) 1) :
    0 < shareAt u ∧ shareAt u ≤ 1 := by
  have h := squeezedShare_mem_Icc (θ := (3 + 17 * u) / 20) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have := shareAt_mem (u := 3 / 4) ⟨by norm_num, by norm_num⟩
  exact ⟨this.1.trans ((strictMono_of_deriv_pos deriv_shareAt_pos) (by linarith [hu.1])), h.2⟩

/-- The leg that turns is no higher, measured away from its face, than the straight one. -/
theorem turned_height_le (hc : plan.IsCoreTilt) (ht : plan.IsTurned k j)
    (hn : ¬ plan.IsTurned k (j + 2)) {v : ℝ} (hv : v ∈ Icc (4 / 5 : ℝ) 1)
    (h : shareAt v ≤ 199 / 200) :
    plan.slotSign k j * plan.legZ k (j + 2) v ≤ plan.slotSign k j * plan.legZ k j v := by
  have hopp : plan.slotSign k (j + 2) = -plan.slotSign k j := by
    rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k j) with e | e <;>
      rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k (j + 2)) with e' | e' <;>
      simp only [IsTurned, DualModel.isUpper_add_two, e, e'] at ht hn ⊢ <;> linarith
  rw [legZ_ray hv h, legZ_ray hv h, hopp]
  have hs1 := plan.slotSign_mul_self k j
  have hd : plan.legRise k (j + 2) = plan.legRise k j + plan.slotSign k j / 300 := by
    rw [legRise_eq _ _ _ hc, legRise_eq _ _ _ hc, hopp, DualModel.isUpper_add_two]
    ring
  rw [hd]
  have hc0 := (shareAt_pos_mem hv).1
  rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k j) with e | e <;> rw [e]
  · have := Real.smoothSaturation.sub_le tiltRange
      (show shareAt v * plan.legRise k j ≤ shareAt v * (plan.legRise k j + 1 / 300) by nlinarith)
    linarith
  · have := Real.smoothSaturation.sub_le tiltRange
      (show shareAt v * (plan.legRise k j + -1 / 300) ≤ shareAt v * plan.legRise k j by nlinarith)
    linarith

/-- Past the coupon and short of three quarters a turned leg is above every point at the coupon,
measured away from its face. -/
theorem core_height_lt (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (ht : plan.IsTurned k j)
    {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) (15 / 17)) (hv : v ∈ Icc (15 / 17 : ℝ) 1)
    (h : shareAt v < 3 / 4) :
    plan.slotSign k j * plan.legZ k j v < plan.slotSign k j * plan.legZ k (j + 2) u := by
  set r := plan.couponRate (plan.places.symm k)
  set δ := plan.slotSign k j
  have hco : r * outward (DualModel.isUpper j) * δ = -|r| := by
    rw [← abs_coreSign (j := j), abs_of_neg (show _ < (0 : ℝ) from ht), neg_neg]
  have hs1 : δ * δ = 1 := plan.slotSign_mul_self k j
  have hA : δ * plan.legRise k j = -|r| / 3 - 1 / 600 := by
    rw [legRise_eq _ _ _ hc]
    linear_combination hco / 3 - hs1 / 600
  rw [legZ_ray ⟨by linarith [hv.1], hv.2⟩ (by linarith), legZ_core hc hs.slow hu,
    DualModel.height_add_two, DualModel.height]
  have hlow : 18 / 1000 ≤ shareAt v :=
    shareAt_low ▸ (strictMono_of_deriv_pos deriv_shareAt_pos).monotone hv.1
  have hη : (0 : ℝ) < tiltRange := by norm_num [tiltRange]
  set c := shareAt v
  set x := c * (|r| / 3 + 1 / 600) with hx
  have hodd : δ * Real.smoothSaturation tiltRange (c * plan.legRise k j) =
      -Real.smoothSaturation tiltRange x := by
    rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k j) with e | e <;>
      rw [show δ = _ from e] at hA ⊢
    · rw [show c * plan.legRise k j = -x by rw [hx]; linear_combination c * hA,
        Real.smoothSaturation.neg, one_mul]
    · rw [show c * plan.legRise k j = x by rw [hx]; linear_combination -c * hA, neg_one_mul]
  have key : |r| * (3 / 500) ≤ Real.smoothSaturation tiltRange x - c / 600 := by
    rcases le_or_gt x tiltRange with hle | hlt
    · rw [Real.smoothSaturation.of_abs_le hη (by
        rwa [abs_of_nonneg (by rw [hx]; positivity)]), hx]
      nlinarith [mul_le_mul_of_nonneg_left hlow (abs_nonneg r)]
    · have hge := Real.smoothSaturation.monotone tiltRange hlt.le
      rw [Real.smoothSaturation.of_abs_le hη (abs_of_pos hη).le] at hge
      simp only [tiltRange] at hge ⊢
      linarith [hs.slow (plan.places.symm k), abs_nonneg r]
  have e1 : δ * (r * (outward (DualModel.isUpper j) * (1 / 20 + 17 / 60 * u)) / 50) =
      -|r| * ((1 / 20 + 17 / 60 * u) / 50) := by
    linear_combination ((1 / 20 + 17 / 60 * u) / 50) * hco
  have e2 : δ * (c * δ / 600) = c / 600 := by linear_combination (c / 600) * hs1
  have hr0 : 0 < |r| := by linarith [hs.fast (plan.places.symm k)]
  have hu' : |r| * ((1 / 20 + 17 / 60 * u) / 50) < |r| * (3 / 500) :=
    mul_lt_mul_of_pos_left (by linarith [hu.2]) hr0
  simp only [mul_add, hodd]
  linarith

/-- Of two straight legs at one height both are at the coupon or both are on their rays. -/
theorem core_iff_of_straight (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (hn : ¬ plan.IsTurned k (j + 2)) (hn' : ¬ plan.IsTurned k j) {u v : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (15 / 17)) (hv : v ∈ Icc (0 : ℝ) 1)
    (h : plan.legZ k (j + 2) u = plan.legZ k j v) : v < 15 / 17 := by
  by_contra hge
  have hsame : plan.slotSign k (j + 2) = plan.slotSign k j := by
    have hp : ∀ i, ¬ plan.IsTurned k i → 0 < plan.couponRate (plan.places.symm k) *
        outward (DualModel.isUpper i) * plan.slotSign k i := fun i hi => by
      rw [← abs_of_nonneg (not_lt.1 hi), abs_coreSign]
      linarith [hs.fast (plan.places.symm k)]
    have hp₁ := hp _ hn
    have hp₂ := hp _ hn'
    rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k j) with e | e <;>
      rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k (j + 2)) with e' | e' <;>
      simp only [DualModel.isUpper_add_two, e, e'] at hp₁ hp₂ ⊢ <;> linarith
  have h₁ := (strictMonoOn_legZ hc hs hn).monotoneOn
    ⟨hu.1, by linarith [hu.2]⟩ (show (u + 15 / 17) / 2 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [hu.1], by linarith [hu.2]⟩) (by linarith [hu.2])
  have h₂ := strictMonoOn_legZ hc hs hn' (show (u + 15 / 17) / 2 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [hu.1], by linarith [hu.2]⟩) hv (by linarith [hu.2, not_lt.1 hge])
  have hm : (u + 15 / 17) / 2 ∈ Ico (0 : ℝ) (15 / 17) :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  simp only [hsame, h] at h₁
  simp only [legZ_core hc hs.slow hm, DualModel.height_add_two] at h₁ h₂
  linarith

/-- The straight leg next to the one that turns, at one height. -/
theorem legOffset_lt_turned (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (ho : plan.IsOrdered)
    (ht : plan.IsTurned k j) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (h : plan.legZ k (j + 2) u = plan.legZ k j v) :
    0 < DualModel.side j * (plan.legOffset k j v - plan.legOffset k (j + 2) u) := by
  have hn := ho.single k j ht
  have hout := ho.outer k j ht
  have hT : 0 < DualModel.side j * plan.faceOffset k j := by
    have := ho.outside k j ht 0
    linarith [abs_nonneg (plan.faceOffset k 0)]
  -- what is enough once the turned leg is far out
  have hfar : 4 / 5 ≤ v → 3 / 4 ≤ shareAt v → u ≤ 15 / 17 →
      0 < DualModel.side j * (plan.legOffset k j v - plan.legOffset k (j + 2) u) := by
    intro hv4 hsh hu'
    rw [legOffset_ray ⟨hv4, hv.2⟩, legOffset_core hc hs.slow ⟨hu.1, hu'⟩]
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun i => |plan.faceOffset k i|) Finset.univ_nonempty
    have hb := abs_modelOffset_le (plan := plan) (k := k)
      (leg_mem_solid (j + 2) hu) fun a => hi a (Finset.mem_univ a)
    have hb' : DualModel.side j * plan.modelOffset k (leg (j + 2) u) ≤
        3 * |plan.faceOffset k i| := by
      refine (le_abs_self _).trans ?_
      rwa [abs_mul, DualModel.abs_side, one_mul]
    nlinarith [ho.outside k j ht i, mul_le_mul_of_nonneg_right
      (hsh.trans (shareAt_le_rayShare (shareAt_pos_mem ⟨hv4, hv.2⟩).2)) hT.le]
  rcases lt_or_ge v (15 / 17) with hv' | hv'
  · -- the turned leg at the coupon
    have hle : u ≤ v := by
      rcases le_or_gt u v with h' | h'
      · exact h'
      exfalso
      have hmono := strictMonoOn_legZ hc hs hn ⟨hv.1, hv.2⟩ hu h'
      simp only [h, legZ_core hc hs.slow ⟨hv.1, hv'⟩, DualModel.height_add_two] at hmono
      exact lt_irrefl _ hmono
    obtain rfl := eq_of_legZ_core hc hs ⟨hu.1, hle.trans_lt hv'⟩ ⟨hv.1, hv'⟩ h
    exact legOffset_lt_core hc hs.slow ho ⟨hv.1, hv'.le⟩
  have hv4 : v ∈ Icc (4 / 5 : ℝ) 1 := ⟨by linarith, hv.2⟩
  rcases lt_or_ge u (15 / 17) with hu' | hu'
  · rcases lt_or_ge (shareAt v) (3 / 4) with hsh | hsh
    · have hlt := core_height_lt hc hs ht ⟨hu.1, hu'⟩ ⟨hv', hv.2⟩ hsh
      rw [h] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact hfar hv4.1 hsh hu'.le
  have hu4 : u ∈ Icc (4 / 5 : ℝ) 1 := ⟨by linarith, hu.2⟩
  rw [legOffset_ray hv4, legOffset_ray hu4]
  obtain ⟨-, hv1⟩ := shareAt_pos_mem hv4
  obtain ⟨hu0, hu1⟩ := shareAt_pos_mem hu4
  have hR := rayShare_mem (c := shareAt v) ⟨(shareAt_pos_mem hv4).1.le, hv1⟩
  have hS := rayShare_mem (c := shareAt u) ⟨hu0.le, hu1⟩
  rcases le_or_gt (shareAt v) (199 / 200) with hsh | hsh
  · have hle : u ≤ v := by
      rcases le_or_gt u v with h' | h'
      · exact h'
      exfalso
      have hmono := strictMonoOn_legZ hc hs hn hv hu h'
      have := turned_height_le hc ht hn hv4 hsh
      have hopp : plan.slotSign k (j + 2) = -plan.slotSign k j := by
        rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k j) with e | e <;>
          rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k (j + 2)) with e' | e' <;>
          simp only [IsTurned, DualModel.isUpper_add_two, e, e'] at ht hn ⊢ <;> linarith
      simp only [hopp, h] at hmono
      linarith
    have hST : rayShare (shareAt u) ≤ rayShare (shareAt v) :=
      monotoneOn_rayShare hu1 hv1 ((strictMono_of_deriv_pos deriv_shareAt_pos).monotone hle)
    have hpos : 0 < rayShare (shareAt v) :=
      (shareAt_pos_mem hv4).1.trans_le (shareAt_le_rayShare hv1)
    rcases le_or_gt (DualModel.side j * plan.faceOffset k (j + 2)) 0 with hneg | hneg
    · nlinarith [mul_pos hpos hT, mul_nonneg hS.1 (neg_nonneg.2 hneg)]
    · nlinarith [mul_le_mul_of_nonneg_right hST hneg.le, mul_lt_mul_of_pos_left hout hpos,
        mul_pos hpos hT]
  · have hR' : 199 / 200 ≤ rayShare (shareAt v) := hsh.le.trans (shareAt_le_rayShare hv1)
    nlinarith [mul_le_mul_of_nonneg_right hR' hT.le,
      mul_nonneg hS.1 hT.le, mul_le_mul_of_nonneg_left hout.le hS.1,
      mul_le_mul_of_nonneg_right hS.2 hT.le]

/-- **Left stays left**: two legs leaving a coupon in the same direction have their offsets in
their order at every common height. -/
theorem legOffset_lt (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (ho : plan.IsOrdered)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (h : plan.legZ k (j + 2) u = plan.legZ k j v) :
    0 < DualModel.side j * (plan.legOffset k j v - plan.legOffset k (j + 2) u) := by
  have h22 : j + 2 + 2 = j := by fin_cases j <;> rfl
  by_cases ht : plan.IsTurned k j
  · exact legOffset_lt_turned hc hs ho ht hu hv h
  by_cases ht' : plan.IsTurned k (j + 2)
  · have := legOffset_lt_turned hc hs ho ht' hv hu (by rw [h22]; exact h.symm)
    rw [h22, DualModel.side_add_two] at this
    linarith
  have hA := ho.apart k j ht ht'
  have hB := ho.apart k (j + 2) ht' (by rwa [h22])
  rw [DualModel.side_add_two] at hB
  rcases lt_or_ge u (15 / 17) with hu' | hu'
  · have hv' := core_iff_of_straight hc hs ht' ht ⟨hu.1, hu'⟩ hv h
    obtain rfl := eq_of_legZ_core hc hs ⟨hu.1, hu'⟩ ⟨hv.1, hv'⟩ h
    exact legOffset_lt_core hc hs.slow ho ⟨hu.1, hu'.le⟩
  rcases lt_or_ge v (15 / 17) with hv' | hv'
  · exact absurd (core_iff_of_straight (j := j + 2) hc hs (by rwa [h22]) ht' ⟨hv.1, hv'⟩ hu
      (by rw [h22]; exact h.symm)) hu'.not_gt
  have hv4 : v ∈ Icc (4 / 5 : ℝ) 1 := ⟨by linarith, hv.2⟩
  have hu4 : u ∈ Icc (4 / 5 : ℝ) 1 := ⟨by linarith, hu.2⟩
  rw [legOffset_ray hv4, legOffset_ray hu4]
  have := (shareAt_pos_mem hv4).1.trans_le (shareAt_le_rayShare (shareAt_pos_mem hv4).2)
  have := (shareAt_pos_mem hu4).1.trans_le (shareAt_le_rayShare (shareAt_pos_mem hu4).2)
  nlinarith

/-- **A turned leg back across the middle level stands over the middle of its face.** -/
theorem legOffset_eq_faceOffset (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (ht : plan.IsTurned k j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : 0 ≤ plan.slotSign k j * (plan.legZ k j u - middleLevel (plan.places.symm k))) :
    plan.legOffset k j u = plan.faceOffset k j := by
  obtain ⟨u₀, hu₀, hdown, -, -, -, hpast⟩ := exists_turn hc hs ht
  have hone : shareAt 1 = 1 := by
    rw [shareAt, squeezedShare, squeezeRate, Real.smoothTransition.one_of_one_le
      ((one_le_div (by norm_num [innerRadiusSq, outerRadiusSq])).2
        (by norm_num [innerRadiusSq, outerRadiusSq]))]
    norm_num
  have hlate : u₀ ≤ u ∧ 1 - band < shareAt u := by
    have hge : u₀ ≤ u := by
      by_contra hlt
      have hanti : StrictAntiOn (fun x => plan.slotSign k j * plan.legZ k j x) (Icc 0 u₀) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (continuousOn_const.mul ((plan.continuousOn_legZ k j).mono
            (Icc_subset_Icc le_rfl hu₀.2.le))) fun x hx => ?_
        rw [interior_Icc] at hx
        rw [deriv_const_mul_field]
        exact hdown x (Ioo_subset_Ico_self hx)
      have h₁ := hanti.antitoneOn (left_mem_Icc.2 (by linarith [hu₀.1]))
        ⟨hu.1, (not_le.1 hlt).le⟩ hu.1
      simp only [legZ_core (k := k) (j := j) hc hs.slow ⟨le_rfl, by norm_num⟩, DualModel.height,
        mul_zero, add_zero] at h₁
      have h₂ : plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) *
          plan.slotSign k j < 0 := ht
      linarith
    refine ⟨hge, ?_⟩
    by_contra hle
    rcases hu.2.eq_or_lt with rfl | hlt
    · exact hle (by rw [hone]; norm_num [band])
    · linarith [hpast u ⟨hge, hlt⟩ (by linarith)]
  rw [legOffset_ray ⟨by linarith [hlate.1, hu₀.1], hu.2⟩, rayShare_of_ge, one_mul]
  · simp only [band, shiftBound] at hlate ⊢
    linarith [hlate.2]
  · exact (shareAt_pos_mem ⟨by linarith [hlate.1, hu₀.1], hu.2⟩).2

variable (plan k j) in
/-- **The offset seen in the column.** -/
theorem read_leg_port (ht : plan.IsTurning) {u : ℝ}
    (h : |plan.legZ k j u - middleLevel (plan.places.symm k)| ≤ leanWidth) :
    ((bands ht).shape.read (plan.cellSpace k (leg j u))).2.1 =
      couponPort (plan := plan) (plan.places.symm k) + (plan.legOffset k j u -
        planForm (plan.across (plan.places.symm k)) (plan.upSpread (plan.places.symm k)) /
          plan.couponRate (plan.places.symm k) *
            (plan.legZ k j u - middleLevel (plan.places.symm k))) / 32 := by
  set l := plan.places.symm k
  rw [(bands ht).read_band (k := bandPos.symm l) (by rw [bandHeight_symm]; exact h)]
  have hd := dirAt_bands ht l
  simp only [bandHeight_symm, Bands.port, Bands.along, hd]
  simp only [bands, Equiv.apply_symm_apply, couponPort, legOffset, legZ, l, planForm,
    Prod.fst_sub, Prod.snd_sub]
  ring

end PatternPlan

end DefectTQFT.MoveBall

end
