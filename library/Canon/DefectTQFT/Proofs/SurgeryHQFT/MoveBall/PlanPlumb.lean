/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegRegimes
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanFront
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Plumb

/-!
# An untilted plan stands plumb in its column

In a plan without tilts whose rates have one size no leg turns, so every leg rises with its
direction.  In the band of its coupon the column sees a combination of the leg's shadow and of
the horizontal part of the model leg, so the leg stays on the side of its port, and along the
direction of the band it does not pass its shadow.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.IsFanned`: the numbers that give the sides.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.near_cellSpace`: a leg in its band.
* `DefectTQFT.MoveBall.PatternPlan.isPlumbed`: a system of the plan stands plumb.
* `DefectTQFT.MoveBall.PatternPlan.isRising`: it rises.
-/

open Set RibbonGraphB
open DefectTQFT.MoveBall (Bands EndTurns)

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg)

namespace Bands

/-- Next to a coupon the place from left to right, taken from that of the coupon. -/
theorem sidePlace_sub_port (b : Bands) {k : Fin 5} {x : ℝ × ℝ × ℝ}
    (h : |x.2.2 - bandHeight k| ≤ 1 / 50) (q : ℝ × ℝ) :
    b.shape.sidePlace x - b.port (bandHeight k) q =
      (planForm (b.dir k) ((x.1, x.2.1) - q) -
        b.leanSide k * Real.smoothSaturation leanWidth (x.2.2 - bandHeight k)) / 32 := by
  have hd := b.dirAt_band (h.trans (by norm_num : (1 : ℝ) / 50 ≤ 1 / 25))
  have hd' : b.dirAt (bandHeight k) = b.dir k := b.dirAt_band (by simp)
  have hsway : b.sway x.2.2 =
      b.leanSide k * Real.smoothSaturation leanWidth (x.2.2 - bandHeight k) := by
    simp only [sway, mul_assoc]
    rw [sum_bandWindow h]
  rw [sidePlace_shape, hsway]
  simp only [port, along, hd, hd', planForm, Prod.fst_sub, Prod.snd_sub]
  ring

end Bands

namespace PatternPlan

variable (plan : PatternPlan)

/-- The horizontal part of the end of a model leg, in the plane of a cell. -/
def flatShift (k : Fin 5) (j : Fin 4) : ℝ × ℝ :=
  cellSpread plan.places k ((leg j 1).1, (leg j 1).2.1, 0)

/-- **An untilted plan fans**: the rates have one size, no leg turns, and in each band the
shadows of the ends of the legs, and their horizontal parts moved a fifth beyond, are on the sides
of their ports; the inner part of a cell does not pass the shadows. -/
structure IsFanned : Prop where
  tilt_eq : ∀ l, plan.tilt l = 0
  rate : ∀ l, |plan.couponRate l| = 1 / 200
  straight : ∀ k j, ¬ plan.IsTurned k j
  right_pos : ∀ k, 0 < planForm (plan.across (plan.places.symm k))
    (cellSpread plan.places k (1, 0, 0))
  back_pos : ∀ k, 0 < planForm (plan.across (plan.places.symm k))
    (cellSpread plan.places k (0, 1, 0))
  core_le : ∀ k j, 3 * (planForm (plan.across (plan.places.symm k))
      (cellSpread plan.places k (1, 0, 0)) +
    planForm (plan.across (plan.places.symm k)) (cellSpread plan.places k (0, 1, 0)) +
    |planForm (plan.across (plan.places.symm k)) (plan.upSpread (plan.places.symm k))|) ≤
      500 * |planForm (plan.across (plan.places.symm k)) (plan.faceShift k j)|
  shadow : ∀ k j, 0 < DualModel.side j *
    planForm (plan.across (plan.places.symm k)) (plan.faceShift k j)
  flat : ∀ k j, 0 < DualModel.side j *
    (6 / 5 * planForm (plan.across (plan.places.symm k)) (plan.flatShift k j) -
      1 / 5 * planForm (plan.across (plan.places.symm k)) (plan.faceShift k j))

variable {plan}

theorem IsFanned.isSlow (hf : plan.IsFanned) : plan.IsSlow := fun l => by
  rw [hf.rate l]; norm_num

theorem IsFanned.rate_ne (hf : plan.IsFanned) (l : Fin 5) : plan.couponRate l ≠ 0 := fun h => by
  have := hf.rate l
  norm_num [h] at this

theorem IsFanned.isSteep (hf : plan.IsFanned) : plan.IsSteep :=
  ⟨hf.isSlow, fun l => (hf.rate l).ge, fun k j h => absurd h (hf.straight k j)⟩

theorem IsFanned.coreSign_eq (hf : plan.IsFanned) (k : Fin 5) (j : Fin 4) :
    plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) =
      plan.slotSign k j / 200 := by
  have h := abs_of_nonneg (not_lt.1 (hf.straight k j))
  rw [abs_coreSign, hf.rate] at h
  linear_combination (-plan.slotSign k j) * h -
    plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) *
      plan.slotSign_mul_self k j

/-- Along a ray the combination that the column sees is on the side of the port. -/
theorem ray_combination_pos {S σ s P H : ℝ} (hP : 0 < S * P)
    (hH : 0 < S * (6 / 5 * H - 1 / 5 * P)) (hs : 0 < s)
    (hσ : σ ∈ Icc (0 : ℝ) (s / 500)) :
    0 < S * (s * P - 600 * σ * (P - H)) := by
  have e : S * (s * P - 600 * σ * (P - H)) =
      (s - 500 * σ) * (S * P) + 500 * σ * (S * (6 / 5 * H - 1 / 5 * P)) := by
    ring
  have h₁ : 0 ≤ s - 500 * σ := by linarith [hσ.2]
  rw [e]
  rcases h₁.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h hP) (mul_nonneg (by linarith [hσ.1]) hH.le)
  · rw [← h, zero_mul, zero_add]
    exact mul_pos (by linarith) hH

variable (ht : plan.IsTurning) (hc : plan.IsCoreTilt) (hf : plan.IsFanned)
include hc hf

omit ht in
/-- A leg near its coupon: its band is seen through the spread of the cell. -/
theorem near_cellSpace_core (k : Fin 5) (j : Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hlt : u < 15 / 17) :
    0 < DualModel.side j * (planForm (plan.across (plan.places.symm k))
        ((plan.cellSpace k (leg j u)).1 - (place (plan.places.symm k) 0).1,
          (plan.cellSpace k (leg j u)).2.1 - (place (plan.places.symm k) 0).2) -
      planForm (plan.across (plan.places.symm k)) (plan.upSpread (plan.places.symm k)) /
          plan.couponRate (plan.places.symm k) * Real.smoothSaturation leanWidth
        ((plan.cellSpace k (leg j u)).2.2 - middleLevel (plan.places.symm k))) ∧
    |planForm (plan.across (plan.places.symm k))
        ((plan.cellSpace k (leg j u)).1 - (place (plan.places.symm k) 0).1,
          (plan.cellSpace k (leg j u)).2.1 - (place (plan.places.symm k) 0).2)| ≤
      |planForm (plan.across (plan.places.symm k)) (plan.faceShift k j)| := by
  set l := plan.places.symm k with hl
  set Y := plan.across l with hY
  have hS : DualModel.side j * DualModel.side j = 1 := by
    fin_cases j <;> simp [DualModel.side]
  have hr₀ := hf.rate_ne l
  have hr := (radiusSq_leg_le j ⟨hu.1, hlt.le⟩).trans (by norm_num [innerRadiusSq] :
    (9 : ℝ) / 50 ≤ innerRadiusSq)
  have hh := DualModel.abs_height (j := j) hu.1
  have hz' : |(leg j u).2.2| ≤ 3 / 10 := by
    rw [DualModel.leg_snd_snd, hh]; linarith
  rw [plan.cellSpace_core k hc hf.isSlow (leg_mem_solid j hu) hr, ← hl]
  simp only [add_sub_cancel_left]
  have hrw : |plan.couponRate l * (leg j u).2.2 / 50| ≤ leanWidth := by
    rw [abs_div, abs_mul, hf.rate, abs_of_pos (show (0 : ℝ) < 50 by norm_num), leanWidth,
      div_le_iff₀ (by norm_num)]
    nlinarith [abs_nonneg (leg j u).2.2]
  rw [Real.smoothSaturation.of_abs_le (by norm_num [leanWidth]) hrw]
  have hsplit : cellSpread plan.places k (leg j u) =
      (leg j u).1 • cellSpread plan.places k (1, 0, 0) +
        ((leg j u).2.1 • cellSpread plan.places k (0, 1, 0) +
          (leg j u).2.2 • plan.upSpread l) := by
    rw [upSpread, hl, Equiv.apply_symm_apply, ← cellSpread_smul, ← cellSpread_smul,
      ← cellSpread_smul, ← cellSpread_add, ← cellSpread_add]
    congr 1
    ext <;> simp
  have e : planForm Y ((cellSpread plan.places k (leg j u)).1 / 50,
      (cellSpread plan.places k (leg j u)).2 / 50) -
      planForm Y (plan.upSpread l) / plan.couponRate l *
        (plan.couponRate l * (leg j u).2.2 / 50) =
      ((leg j u).1 * planForm Y (cellSpread plan.places k (1, 0, 0)) +
        (leg j u).2.1 * planForm Y (cellSpread plan.places k (0, 1, 0))) / 50 := by
    rw [hsplit]
    simp only [planForm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring
  rw [e]
  have p₁ := hf.right_pos k
  have p₂ := hf.back_pos k
  have p₃ := hf.core_le k j
  rw [← hl, ← hY] at p₁ p₂ p₃
  set a := DualModel.height j u
  have hrad := DualModel.tenth_le_radius a
  have hrad' : DualModel.radius a ≤ 3 / 10 :=
    hrad.2.trans (max_le (by norm_num) (by rw [hh]; linarith))
  have hs₀ : Real.sin (DualModel.angle a) ≤ 0 ∧ 0 ≤ Real.cos (DualModel.angle a) := by
    have := Real.smoothTransition.nonneg (10 * a + 2)
    have := Real.smoothTransition.le_one (10 * a + 2)
    have := Real.smoothTransition.nonneg (10 * a - 1)
    have := Real.smoothTransition.le_one (10 * a - 1)
    have := Real.pi_pos
    have h₁ : DualModel.angle a ≤ 0 ∧ -(Real.pi / 2) ≤ DualModel.angle a := by
      rw [DualModel.angle]; constructor <;> nlinarith
    exact ⟨Real.sin_nonpos_of_nonpos_of_neg_pi_le h₁.1 (by linarith [h₁.2]),
      Real.cos_nonneg_of_mem_Icc ⟨h₁.2, by linarith [h₁.1]⟩⟩
  have e' : DualModel.side j *
      (((leg j u).1 * planForm Y (cellSpread plan.places k (1, 0, 0)) +
        (leg j u).2.1 * planForm Y (cellSpread plan.places k (0, 1, 0))) / 50) =
      DualModel.radius a * (-Real.sin (DualModel.angle a) *
        planForm Y (cellSpread plan.places k (1, 0, 0)) + Real.cos (DualModel.angle a) *
        planForm Y (cellSpread plan.places k (0, 1, 0))) / 50 := by
    simp only [leg, DualModel.turn]
    linear_combination (DualModel.radius a * (-Real.sin (DualModel.angle a) *
        planForm Y (cellSpread plan.places k (1, 0, 0)) + Real.cos (DualModel.angle a) *
        planForm Y (cellSpread plan.places k (0, 1, 0))) / 50) * hS
  rw [e']
  have hsq := Real.sin_sq_add_cos_sq (DualModel.angle a)
  refine ⟨div_pos (mul_pos (DualModel.radius_pos a) ?_) (by norm_num), ?_⟩
  · rcases hs₀.2.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs₀.1]) p₁.le) (mul_pos h p₂)
    · rw [← h, zero_mul, add_zero]
      refine mul_pos (neg_pos.2 (hs₀.1.lt_of_ne fun e => ?_)) p₁
      rw [← h, e] at hsq
      norm_num at hsq
  · have hside : |DualModel.side j| = 1 := by fin_cases j <;> simp [DualModel.side]
    have hw₁ : |(leg j u).1| ≤ 3 / 10 ∧ |(leg j u).2.1| ≤ 3 / 10 := by
      simp only [leg, DualModel.turn, abs_mul, abs_neg, hside,
        abs_of_pos (DualModel.radius_pos (DualModel.height j u))]
      exact ⟨by nlinarith [Real.abs_sin_le_one (DualModel.angle a), DualModel.radius_pos a,
          abs_nonneg (Real.sin (DualModel.angle a))],
        by nlinarith [Real.abs_cos_le_one (DualModel.angle a), DualModel.radius_pos a,
          abs_nonneg (Real.cos (DualModel.angle a))]⟩
    have e'' : planForm Y ((cellSpread plan.places k (leg j u)).1 / 50,
        (cellSpread plan.places k (leg j u)).2 / 50) =
        ((leg j u).1 * planForm Y (cellSpread plan.places k (1, 0, 0)) +
          (leg j u).2.1 * planForm Y (cellSpread plan.places k (0, 1, 0)) +
          (leg j u).2.2 * planForm Y (plan.upSpread l)) / 50 := by
      rw [hsplit]
      simp only [planForm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e'', abs_div, abs_of_pos (show (0 : ℝ) < 50 by norm_num), div_le_iff₀ (by norm_num)]
    refine (abs_add_three _ _ _).trans ?_
    simp only [abs_mul, abs_of_pos p₁, abs_of_pos p₂]
    have h₁ := mul_le_mul_of_nonneg_right hw₁.1 p₁.le
    have h₂ := mul_le_mul_of_nonneg_right hw₁.2 p₂.le
    have h₃ := mul_le_mul_of_nonneg_right hz' (abs_nonneg (planForm Y (plan.upSpread l)))
    linarith

omit ht in
/-- A leg on its ray: its band is seen through the shadow and the horizontal part of its end. -/
theorem near_cellSpace_ray (k : Fin 5) (j : Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hge : 15 / 17 ≤ u) :
    0 < DualModel.side j * (planForm (plan.across (plan.places.symm k))
        ((plan.cellSpace k (leg j u)).1 - (place (plan.places.symm k) 0).1,
          (plan.cellSpace k (leg j u)).2.1 - (place (plan.places.symm k) 0).2) -
      planForm (plan.across (plan.places.symm k)) (plan.upSpread (plan.places.symm k)) /
          plan.couponRate (plan.places.symm k) * Real.smoothSaturation leanWidth
        ((plan.cellSpace k (leg j u)).2.2 - middleLevel (plan.places.symm k))) ∧
    |planForm (plan.across (plan.places.symm k))
        ((plan.cellSpace k (leg j u)).1 - (place (plan.places.symm k) 0).1,
          (plan.cellSpace k (leg j u)).2.1 - (place (plan.places.symm k) 0).2)| ≤
      |planForm (plan.across (plan.places.symm k)) (plan.faceShift k j)| := by
  set l := plan.places.symm k with hl
  set Y := plan.across l with hY
  have hr₀ := hf.rate_ne l
  have hlean : ∀ t, planForm Y (plan.upSpread l) / plan.couponRate l * t =
      600 * (plan.slotSign k j * t) *
        (planForm Y (plan.faceShift k j) - planForm Y (plan.flatShift k j)) := by
    intro t
    have hsplit : plan.faceShift k j =
        plan.flatShift k j + (leg j 1).2.2 • plan.upSpread l := by
      rw [upSpread, hl, Equiv.apply_symm_apply, flatShift, faceShift, ← cellSpread_smul,
        ← cellSpread_add]
      congr 1
      ext <;> simp
    rw [hsplit, planForm_add, planForm_smul, leg_one_height, add_sub_cancel_left,
      div_mul_eq_mul_div,
      div_eq_iff hr₀]
    have e := hf.coreSign_eq k j
    rw [← hl] at e
    linear_combination (-200 * planForm Y (plan.upSpread l) * plan.slotSign k j * t) * e -
      planForm Y (plan.upSpread l) * t * plan.slotSign_mul_self k j
  rw [DualModel.leg_eq_smul (by linarith), cellSpace_ray]
  obtain ⟨hc₀, hc₁⟩ := squeezedShare_mem_Icc (θ := 3 * (1 / 20 + 17 / 60 * u))
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hc₂ : 0 < PatternPlan.squeezedShare (3 * (1 / 20 + 17 / 60 * u)) :=
    mul_pos (by linarith) (squeezeRate_pos _)
  rw [show 3 * (1 / 20 + 17 / 60 * u) *
      squeezeRate ((3 * (1 / 20 + 17 / 60 * u)) ^ 2 * (2 / 9)) =
    squeezedShare (3 * (1 / 20 + 17 / 60 * u)) from rfl]
  set c := squeezedShare (3 * (1 / 20 + 17 / 60 * u))
  rw [hlean]
  have hP := hf.shadow k j
  have hH := hf.flat k j
  rw [← hl] at hP hH
  have hlw : (0 : ℝ) < leanWidth := by norm_num [leanWidth]
  have key : ∀ t : ℝ, plan.slotSign k j * Real.smoothSaturation leanWidth t =
      Real.smoothSaturation leanWidth (plan.slotSign k j * t) := fun t => by
    rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k j) with e | e <;> rw [e] <;>
      simp [Real.smoothSaturation.neg]
  rw [key]
  rcases le_or_gt band (1 - c) with hd | hd
  · rw [plan.cellMap_ray_middle k j ⟨hc₀, hc₁⟩ hd, ← hl]
    simp only [hf.tilt_eq, add_sub_cancel_left]
    obtain ⟨s₀, s₁⟩ := rayShare_mem (c := c) ⟨hc₀, hc₁⟩
    obtain ⟨q₀, q₁⟩ := push_mem (d := 1 - c) (by linarith)
    have hspos : 0 < rayShare c := by rw [rayShare]; linarith
    have hsat : Real.smoothSaturation tiltRange
        (rayShare c * planForm 0 (plan.faceShift k j)) = 0 := by
      rw [show planForm 0 (plan.faceShift k j) = 0 by simp [planForm], mul_zero,
        Real.smoothSaturation.of_abs_le (by norm_num [tiltRange]) (by norm_num [tiltRange])]
    rw [hsat, add_zero, add_sub_cancel_left]
    set s := rayShare c
    set a := faceSlot plan.places k j
    have hlz : plan.slotSign k j * (leg a 1).2.2 = 1 / 3 := by
      rw [leg_one_height, ← mul_div_assoc]
      show plan.slotSign k j * plan.slotSign k j / 3 = _
      rw [plan.slotSign_mul_self]
    have hform : planForm Y (s * (plan.faceShift k j).1, s * (plan.faceShift k j).2) =
        s * planForm Y (plan.faceShift k j) := planForm_smul Y (plan.faceShift k j) s
    rw [hform]
    refine ⟨ray_combination_pos hP hH hspos ?_, ?_⟩
    swap
    · rw [abs_mul, abs_of_pos hspos]
      exact mul_le_of_le_one_left (abs_nonneg _) s₁
    have e : plan.slotSign k j * ((s * (leg a 1).2.2 + push (1 - c) *
        rise (quadSlope l) a) / 200) =
        s / 600 + push (1 - c) * (plan.slotSign k j * rise (quadSlope l) a) / 200 := by
      linear_combination (s / 200) * hlz
    rw [e]
    set t := s / 600 + push (1 - c) * (plan.slotSign k j * rise (quadSlope l) a) / 200
    have ht' : t ≤ s / 600 := by
      have : plan.slotSign k j * rise (quadSlope l) a ≤ 0 :=
        (outward_mul_rise (isSlope_quadSlope l) a).trans (by norm_num)
      nlinarith
    have ht₀ : 0 ≤ t := by
      rcases le_or_gt c (199 / 200) with h | h
      · have : push (1 - c) = 0 := push_eq_zero (by linarith)
        simp only [t, this, zero_mul, zero_div, add_zero]
        linarith
      · have h₁ : -(3 / 2) ≤ plan.slotSign k j * rise (quadSlope l) a :=
          (abs_le.1 (by rw [abs_mul, plan.abs_slotSign, one_mul]
                        exact (isSlope_quadSlope l).abs_rise_le a)).1
        have : 199 / 200 ≤ s := by
          have : c ≤ s := le_add_of_nonneg_right q₀
          linarith
        simp only [shiftBound] at q₁
        simp only [t]
        nlinarith
    exact ⟨Real.smoothSaturation.nonneg hlw ht₀,
      ((Real.smoothSaturation.le_self _ ht₀).trans ht').trans (by linarith)⟩
  · have hend : 1 - shiftBound / 2 ≤ c := by
      simp only [band, shiftBound] at hd ⊢; linarith
    rw [plan.cellMap_ray_end k j hend hc₁, ← hl]
    simp only [add_sub_cancel_left]
    have hσ : Real.smoothSaturation leanWidth (plan.slotSign k j *
        (fibreHeight plan.tiltMap l (along (quadSlope l) (leg (faceSlot plan.places k j) 1)
          ((1 - c) * rise (quadSlope l) (faceSlot plan.places k j))) - middleLevel l)) ∈
        Icc (0 : ℝ) (1 / 500) := by
      refine ⟨Real.smoothSaturation.nonneg hlw ?_, ((le_abs_self _).trans
        (Real.smoothSaturation.abs_le hlw _)).trans (by norm_num [leanWidth])⟩
      have h := slotSign_mul_legZ_pos hc hf.isSteep (hf.straight k j) hu
      rw [legZ, DualModel.leg_eq_smul (by linarith), cellSpace_ray, ← hl] at h
      change 0 < _ * ((cellMap _ _ (c • _)).2.2 - _) at h
      rw [plan.cellMap_ray_end k j hend hc₁, ← hl] at h
      exact h.le
    exact ⟨by simpa only [one_mul] using ray_combination_pos hP hH one_pos hσ, le_rfl⟩

/-- **A leg in the band of its coupon** is on the side of its port and does not pass its
shadow. -/
theorem near_cellSpace (k : Fin 5) (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hz : |(plan.cellSpace k (leg j u)).2.2 - middleLevel (plan.places.symm k)| < 1 / 50) :
    0 < DualModel.side j * ((bands ht).shape.sidePlace (plan.cellSpace k (leg j u)) -
      (bands ht).port (bandHeight (bandPos.symm (plan.places.symm k)))
        ((bands ht).centre (bandPos.symm (plan.places.symm k)))) ∧
    |planForm (plan.across (plan.places.symm k))
        (((plan.cellSpace k (leg j u)).1, (plan.cellSpace k (leg j u)).2.1) -
          place (plan.places.symm k) 0)| ≤
      |planForm (plan.across (plan.places.symm k)) (plan.faceShift k j)| := by
  set l := plan.places.symm k with hl
  set Y := plan.across l with hY
  have hm := bandHeight_symm l
  have hsub := (bands ht).sidePlace_sub_port (k := bandPos.symm l)
    (x := plan.cellSpace k (leg j u)) (hm.symm ▸ hz.le) ((bands ht).centre (bandPos.symm l))
  rw [hm] at hsub ⊢
  simp only [bands, Equiv.apply_symm_apply] at hsub ⊢
  rw [hsub]
  suffices h : 0 < DualModel.side j * (planForm Y ((plan.cellSpace k (leg j u)).1 - (place l 0).1,
      (plan.cellSpace k (leg j u)).2.1 - (place l 0).2) -
      planForm Y (plan.upSpread l) / plan.couponRate l * Real.smoothSaturation leanWidth
        ((plan.cellSpace k (leg j u)).2.2 - middleLevel l)) ∧
      |planForm Y ((plan.cellSpace k (leg j u)).1 - (place l 0).1,
        (plan.cellSpace k (leg j u)).2.1 - (place l 0).2)| ≤ |planForm Y (plan.faceShift k j)| by
    rw [← mul_div_assoc]
    exact ⟨div_pos h.1 (by norm_num), h.2⟩
  rcases lt_or_ge u (15 / 17) with hlt | hge
  exacts [near_cellSpace_core hc hf k j hu hlt, near_cellSpace_ray hc hf k j hu hge]

omit ht in
/-- A straight leg grows in its direction up to the level of its face. -/
theorem slotSign_mul_legZ_le (k : Fin 5) (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    plan.slotSign k j * plan.legZ k j u ≤
      plan.slotSign k j * faceLevel (plan.places.symm k) (faceSlot plan.places k j) := by
  have hmono : StrictMonoOn (fun x => plan.slotSign k j * plan.legZ k j x) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_const.mul (plan.continuousOn_legZ k j)) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [deriv_const_mul_field]
    exact legZ_deriv_straight hc hf.isSteep (hf.straight k j) (Ioo_subset_Ico_self hx)
  rw [← plan.legZ_one]
  exact hmono.monotoneOn hu (right_mem_Icc.2 zero_le_one) hu.2

variable {P : Finset (Fin 5)} (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) (σ i : Bool)

omit ht hc hf in
theorem legSpace_system (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c u =
      plan.cellSpace (missed P i c.1) (leg c.2 u) :=
  plan.cellChart_squeezedCells_eq _ ho (leg_mem_solid c.2 hu)

/-- **A system of an untilted plan stands plumb in the column of the plan**, when the faces that
reach an end are over its spots and the turns keep those. -/
theorem isPlumbed (E : EndTurns)
    (hend : ∀ top, Function.Injective ((bands ht).endPort top) ∧ E.ratio top ≠ 0 ∧
      ∀ n, E.root top n = 1 / 2 + E.ratio top * (bands ht).endPort top n)
    (hlow : ∀ k j, faceLevel (plan.places.symm k) (faceSlot plan.places k j) < 17 / 40 →
      ∃ n, plan.faceSpot k j = freeSpot false n)
    (hhigh : ∀ k j, 143 / 40 < faceLevel (plan.places.symm k) (faceSlot plan.places k j) →
      ∃ n, plan.faceSpot k j = freeSpot true n)
    (cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ) :
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsPlumbed (bands ht) E cut
      (fun t => bandPos.symm (plan.places.symm (missed P i t)))
      (fun c => plan.faceSpot (missed P i c.1) c.2) := by
  let T := (squeezedCells plan.isTilt_tiltMap ho).system σ i
  have hfar : ∀ c : Fin T.card × Fin 4, ∀ u ∈ T.legTimes cut c,
      1 / 50 ≤ |(T.legSpace c u).2.2 - middleLevel (plan.places.symm (missed P i c.1))| →
      T.legSpace c u = ((plan.faceSpot (missed P i c.1) c.2).1,
        (plan.faceSpot (missed P i c.1) c.2).2, (T.legSpace c u).2.2) := by
    intro c u hu h
    rw [show T.legSpace c u = _ from legSpace_system ho σ i c hu.1] at h ⊢
    have e := plan.cellSpace_leg_vertical _ hc hf.isSlow c.2 hu.1 (lt_of_lt_of_le (by norm_num) h)
    exact Prod.ext (congrArg (fun x : ℝ × ℝ => x.1) e :)
      (Prod.ext (congrArg (fun x : ℝ × ℝ => x.2) e :) rfl)
  refine ⟨bandPos.symm.injective.comp (plan.places.symm.injective.comp (missed P i).injective),
    fun c u hu h => hfar c u hu (by rwa [bandHeight_symm] at h), fun c u hu h => ?_, fun c => ?_,
    fun c u hu => ?_⟩
  · rw [bandHeight_symm] at h
    rw [show T.legSpace c u = _ from legSpace_system ho σ i c hu.1] at h ⊢
    obtain ⟨h₁, h₂⟩ := near_cellSpace ht hc hf (missed P i c.1) c.2 hu.1 h
    refine ⟨h₁, ?_⟩
    have hal : ∀ l v, (bands ht).along (bandHeight (bandPos.symm l)) v =
        planForm (plan.across l) v := fun l v => by
      simp only [Bands.along, (bands ht).dirAt_band
        (show |bandHeight (bandPos.symm l) - bandHeight (bandPos.symm l)| ≤ 1 / 25 by simp)]
      simp [bands, planForm]
    rw [hal, hal]
    convert h₂ using 3 <;> simp [bands, faceSpot]
  · rw [bandHeight_symm, show T.legSpace c 0 = _ from
      legSpace_system ho σ i c ⟨le_rfl, zero_le_one⟩]
    have h := legZ_core (k := missed P i c.1) (j := c.2) hc hf.isSlow
      (u := 0) ⟨le_rfl, by norm_num⟩
    rw [legZ] at h
    rw [h, add_sub_cancel_left, abs_div, abs_mul, hf.rate, DualModel.abs_height le_rfl]
    norm_num
  · rcases le_or_gt (17 / 40 : ℝ) (T.legSpace c u).2.2 with h₀ | h₀
    · rcases le_or_gt (T.legSpace c u).2.2 (143 / 40) with h₁ | h₁
      · rw [(bands ht).turnedRead_middle E ⟨h₀, h₁⟩]
        rfl
      · have hm : middleLevel (plan.places.symm (missed P i c.1)) ≤ 7 / 2 := by
          generalize plan.places.symm (missed P i c.1) = l
          fin_cases l <;> norm_num [middleLevel]
        have hz := slotSign_mul_legZ_le hc hf (missed P i c.1) c.2 hu.1
        have hz' := slotSign_mul_legZ_pos hc hf.isSteep (hf.straight (missed P i c.1) c.2) hu.1
        have he : plan.legZ (missed P i c.1) c.2 u = (T.legSpace c u).2.2 :=
          congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (legSpace_system ho σ i c hu.1).symm
        rw [he] at hz hz'
        obtain ⟨n, hn⟩ := hhigh (missed P i c.1) c.2 (by
          rcases (abs_eq zero_le_one).1 (plan.abs_slotSign (missed P i c.1) c.2) with e | e <;>
            rw [e] at hz hz' <;> linarith)
        rw [hfar c u hu (by rw [le_abs']; right; linarith), hn]
        rcases le_or_gt (357 / 100 : ℝ) (T.legSpace c u).2.2 with h₂ | h₂
        · obtain ⟨hi, hr, hroot⟩ := hend true
          exact (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1)
            ((bands ht).turnedRead_end E (top := true) hi hroot hr n h₂).1).trans
              ((bands ht).sidePlace_end (top := true) h₂ n).symm
        · linarith
    · have hm : 1 / 2 ≤ middleLevel (plan.places.symm (missed P i c.1)) := by
        generalize plan.places.symm (missed P i c.1) = l
        fin_cases l <;> norm_num [middleLevel]
      have hz := slotSign_mul_legZ_le hc hf (missed P i c.1) c.2 hu.1
      have hz' := slotSign_mul_legZ_pos hc hf.isSteep (hf.straight (missed P i c.1) c.2) hu.1
      have he : plan.legZ (missed P i c.1) c.2 u = (T.legSpace c u).2.2 :=
        congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (legSpace_system ho σ i c hu.1).symm
      rw [he] at hz hz'
      obtain ⟨n, hn⟩ := hlow (missed P i c.1) c.2 (by
        rcases (abs_eq zero_le_one).1 (plan.abs_slotSign (missed P i c.1) c.2) with e | e <;>
          rw [e] at hz hz' <;> linarith)
      rw [hfar c u hu (by rw [le_abs']; left; linarith), hn]
      obtain ⟨hi, hr, hroot⟩ := hend false
      have h₂ : (T.legSpace c u).2.2 ≤ 43 / 100 := by linarith
      exact (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1)
            ((bands ht).turnedRead_end E (top := false) hi hroot hr n h₂).1).trans
              ((bands ht).sidePlace_end (top := false) h₂ n).symm

/-- **A system of an untilted plan rises** when each leg reaches its face in its direction. -/
theorem isRising (E : EndTurns)
    (hout : ∀ t j, outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (t, j)) =
      plan.slotSign (missed P i t) j)
    (cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ) :
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsRising
      ((bands ht).shape.turnedRead E) cut := by
  let T := (squeezedCells plan.isTilt_tiltMap ho).system σ i
  intro c u hu hu1
  have hev : T.legHeight ((bands ht).shape.turnedRead E) c =ᶠ[nhds u]
      fun v => columnLevel (plan.legZ (missed P i c.1) c.2 v) := by
    filter_upwards [(DualModel.contDiff_leg c.2).continuous.continuousAt.eventually
      (plan.cellChart_squeezedCells_eventuallyEq (missed P i c.1) ho
        (DualModel.leg_mem_openTetrahedron c.2 ⟨hu.1.1, hu1⟩))] with v hv
    exact congrArg (fun x : ℝ × ℝ × ℝ => columnLevel x.2.2) hv
  have hd := ((hasDerivAt_columnLevel _).differentiableAt.hasDerivAt).comp u
    (differentiableAt_legZ (plan := plan) (k := missed P i c.1) (j := c.2) ⟨hu.1.1, hu1⟩).hasDerivAt
  rw [hev.deriv_eq, show deriv (fun v => columnLevel (plan.legZ (missed P i c.1) c.2 v)) u = _
    from hd.deriv, ← mul_assoc, mul_comm (outward _), mul_assoc, hout c.1 c.2]
  exact mul_pos (deriv_columnLevel_pos _)
    (legZ_deriv_straight hc hf.isSteep (hf.straight _ _) ⟨hu.1.1, hu1⟩)

end PatternPlan

end DefectTQFT.MoveBall

end
