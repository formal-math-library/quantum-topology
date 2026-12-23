/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ColumnSquash
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegTangent

/-!
# Where the squeezed legs of a plan lie

A squeezed leg stays over the fixed disc of the column.  It is either next to the level of its
coupon or stands exactly over the middle of the shadow of its face.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.cellSpace_leg_regime`: the two kinds of points of a leg.
* `DefectTQFT.MoveBall.PatternPlan.cellSpace_leg_mem_core`: they are over the disc.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg)

/-- Short of the blending a leg is in the ball where the squeeze is linear. -/
theorem radiusSq_leg_le (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (15 / 17)) :
    radiusSq (leg j u) ≤ 9 / 50 := by
  set z := DualModel.height j u
  have hz : |z| = 1 / 20 + 17 / 60 * u := DualModel.abs_height hu.1
  obtain ⟨r₀, r₁⟩ := DualModel.tenth_le_radius z
  have hr : DualModel.radius z ≤ 3 / 10 :=
    r₁.trans (max_le (by norm_num) (by linarith [hu.2]))
  have e : radiusSq (leg j u) =
      (DualModel.side j * DualModel.radius z) ^ 2 *
        (Real.sin (DualModel.angle z) ^ 2 + Real.cos (DualModel.angle z) ^ 2) + z ^ 2 := by
    simp only [radiusSq, leg, DualModel.turn]
    ring
  rw [e, Real.sin_sq_add_cos_sq, mul_one, mul_pow, ← sq_abs (DualModel.side j),
    DualModel.abs_side, one_pow, one_mul, ← sq_abs z]
  nlinarith [abs_nonneg z, hu.2]

theorem leg_mem_solid (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : leg j u ∈ solid := by
  rcases hu.2.lt_or_eq with h | rfl
  · exact fun i => (DualModel.leg_mem_openTetrahedron j ⟨hu.1, h⟩ i).le
  · simpa using smul_leg_one_mem j (c := 1) ⟨zero_le_one, le_rfl⟩

theorem squeezedShare_mem_Icc {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1) :
    PatternPlan.squeezedShare θ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := squeezeRate_mem (θ ^ 2 * (2 / 9))
  exact ⟨mul_nonneg h.1 (by linarith), (mul_le_of_le_one_right h.1 h₁).trans h.2⟩

theorem abs_place_le (l : Fin 5) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    |(place l v).1| ≤ 4 ∧ |(place l v).2| ≤ 4 := by
  have h := DualModel.sum_bary v
  simp only [Fin.sum_univ_four] at h
  have b := fun a => abs_position_le (quad l a)
  have t := fun a => And.intro (abs_le.1 (b a).1) (abs_le.1 (b a).2)
  have n := fun a => hv a
  simp only [place, Fin.sum_univ_four, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [mul_nonneg (n 0) (sub_nonneg.2 (t 0).1.1), mul_nonneg (n 0) (sub_nonneg.2 (t 0).1.2),
      mul_nonneg (n 1) (sub_nonneg.2 (t 1).1.1), mul_nonneg (n 1) (sub_nonneg.2 (t 1).1.2),
      mul_nonneg (n 2) (sub_nonneg.2 (t 2).1.1), mul_nonneg (n 2) (sub_nonneg.2 (t 2).1.2),
      mul_nonneg (n 3) (sub_nonneg.2 (t 3).1.1), mul_nonneg (n 3) (sub_nonneg.2 (t 3).1.2),
      mul_nonneg (n 0) (sub_nonneg.2 (t 0).2.1), mul_nonneg (n 0) (sub_nonneg.2 (t 0).2.2),
      mul_nonneg (n 1) (sub_nonneg.2 (t 1).2.1), mul_nonneg (n 1) (sub_nonneg.2 (t 1).2.2),
      mul_nonneg (n 2) (sub_nonneg.2 (t 2).2.1), mul_nonneg (n 2) (sub_nonneg.2 (t 2).2.2),
      mul_nonneg (n 3) (sub_nonneg.2 (t 3).2.1), mul_nonneg (n 3) (sub_nonneg.2 (t 3).2.2)]

theorem place_zero_mem (l : Fin 5) :
    ((place l 0).1 - 4 / 5) ^ 2 + (place l 0).2 ^ 2 ≤ 6 / 5 := by
  fin_cases l <;> simp [place, bary, Fin.sum_univ_four, quad, position] <;> norm_num

/-- The middle of the shadow of each face is over the fixed disc. -/
theorem place_leg_one_mem (l : Fin 5) (a : Fin 4) :
    ((place l (leg a 1)).1 - 4 / 5) ^ 2 + (place l (leg a 1)).2 ^ 2 ≤ 29 / 5 := by
  have hb : ∀ i, bary (leg a 1) i = if i = a then 0 else 1 / 3 := fun i => by
    have := bary_smul_leg_one 1 a i
    rw [one_smul] at this
    rw [this]
    split <;> norm_num
  simp only [place, hb, Fin.sum_univ_four]
  fin_cases l <;> fin_cases a <;> simp [quad, position] <;> norm_num

namespace PatternPlan

variable (plan : PatternPlan) (k : Fin 5)

theorem add_faceShift (j : Fin 4) : place (plan.places.symm k) 0 + plan.faceShift k j =
    place (plan.places.symm k) (leg (faceSlot plan.places k j) 1) := by
  rw [faceShift, ← place_reslot, reslot_leg_one]

/-- **A point of a squeezed leg** is next to the level of its coupon or stands over the middle of
the shadow of its face. -/
theorem cellSpace_leg_regime (hc : plan.IsCoreTilt) (hs : plan.IsSlow) (j : Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    |(plan.cellSpace k (leg j u)).2.2 - middleLevel (plan.places.symm k)| ≤ 1 / 100 ∨
      ((plan.cellSpace k (leg j u)).1, (plan.cellSpace k (leg j u)).2.1) =
        place (plan.places.symm k) 0 + plan.faceShift k j := by
  rcases le_or_gt u (15 / 17) with h | h
  · left
    have hw := leg_mem_solid j hu
    have hz : |(leg j u).2.2| ≤ 1 := abs_vertical_le hw
    rw [plan.cellSpace_core k hc hs hw
      ((radiusSq_leg_le j ⟨hu.1, h⟩).trans (by norm_num [innerRadiusSq])),
      add_sub_cancel_left, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 50 by norm_num),
      div_le_iff₀ (by norm_num)]
    exact (mul_le_mul (hs _) hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [DualModel.leg_eq_smul (by linarith), cellSpace_ray]
  set θ := 3 * (1 / 20 + 17 / 60 * u)
  change |(cellMap _ _ (squeezedShare θ • _)).2.2 - _| ≤ _ ∨
    ((cellMap _ _ (squeezedShare θ • _)).1, (cellMap _ _ (squeezedShare θ • _)).2.1) = _
  obtain ⟨c₀, c₁⟩ := squeezedShare_mem_Icc
    (θ := θ) ⟨by simp only [θ]; linarith [hu.1], by simp only [θ]; linarith [hu.2]⟩
  set c := squeezedShare θ
  rcases le_or_gt band (1 - c) with hd | hd
  · left
    rw [plan.cellMap_ray_middle k j ⟨c₀, c₁⟩ hd]
    obtain ⟨s₀, s₁⟩ := rayShare_mem (c := c) ⟨c₀, c₁⟩
    obtain ⟨p₀, p₁⟩ := push_mem (d := 1 - c) (by linarith)
    set a := faceSlot plan.places k j
    have ha : |(leg a 1).2.2| ≤ 1 :=
      abs_vertical_le (leg_mem_solid a ⟨zero_le_one, le_rfl⟩)
    have h₁ : |rayShare c * (leg a 1).2.2| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg s₀]
      exact mul_le_one₀ s₁ (abs_nonneg _) ha
    have h₂ : |push (1 - c) * rise (quadSlope (plan.places.symm k)) a| ≤
        shiftBound * (3 / 2) := by
      rw [abs_mul, abs_of_nonneg p₀]
      exact mul_le_mul p₁ ((isSlope_quadSlope _).abs_rise_le a) (abs_nonneg _)
        (by norm_num [shiftBound])
    simp only [shiftBound] at h₂
    have h₃ := Real.smoothSaturation.abs_le (show (0 : ℝ) < tiltRange by norm_num [tiltRange])
      (rayShare c * planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j))
    rw [show 2 * tiltRange = (1 : ℝ) / 250 by norm_num [tiltRange]] at h₃
    obtain ⟨a₀, a₁⟩ := abs_le.1 h₁
    obtain ⟨b₀, b₁⟩ := abs_le.1 h₂
    obtain ⟨d₀, d₁⟩ := abs_le.1 h₃
    rw [abs_le]
    constructor <;> dsimp only <;> linarith
  · right
    rw [plan.cellMap_ray_end k j (c := c) (by simp only [band, shiftBound] at hd ⊢; linarith) c₁]
    rfl

/-- **A squeezed leg stays over the fixed disc.** -/
theorem cellSpace_leg_mem_core (hc : plan.IsCoreTilt) (hs : plan.IsSlow) (j : Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : plan.cellSpace k (leg j u) ∈ core := by
  set l := plan.places.symm k
  have hC := place_zero_mem l
  have hB : ((place l 0 + plan.faceShift k j).1 - 4 / 5) ^ 2 +
      (place l 0 + plan.faceShift k j).2 ^ 2 ≤ 29 / 5 :=
    plan.add_faceShift k j ▸ place_leg_one_mem _ _
  simp only [Prod.fst_add, Prod.snd_add] at hB
  rcases le_or_gt u (15 / 17) with h | h
  · have hw := leg_mem_solid j hu
    rw [plan.cellSpace_core k hc hs hw
      ((radiusSq_leg_le j ⟨hu.1, h⟩).trans (by norm_num [innerRadiusSq]))]
    have hp := abs_place_le l (reslot_mem plan.places k hw)
    rw [place_reslot] at hp
    obtain ⟨p₁, p₂⟩ := hp
    simp only [Prod.fst_add, Prod.snd_add] at p₁ p₂
    obtain ⟨a₀, a₁⟩ := abs_le.1 p₁
    obtain ⟨b₀, b₁⟩ := abs_le.1 p₂
    have c₁ : |(place l 0).1 - 4 / 5| ≤ 6 / 5 :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (place l 0).2]) (by norm_num)
    have c₂ : |(place l 0).2| ≤ 6 / 5 :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((place l 0).1 - 4 / 5)]) (by norm_num)
    obtain ⟨e₀, e₁⟩ := abs_le.1 c₁
    obtain ⟨f₀, f₁⟩ := abs_le.1 c₂
    show centreDistSq _ < _
    simp only [centreDistSq]
    nlinarith
  · rw [DualModel.leg_eq_smul (by linarith), cellSpace_ray]
    obtain ⟨c₀, c₁⟩ := squeezedShare_mem_Icc (θ := 3 * (1 / 20 + 17 / 60 * u))
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    change cellMap _ _ (squeezedShare (3 * (1 / 20 + 17 / 60 * u)) • _) ∈ core
    set c := squeezedShare (3 * (1 / 20 + 17 / 60 * u))
    have hp := plan.place_straighten_ray k j (c := c) ⟨c₀, c₁⟩
    obtain ⟨s₀, s₁⟩ := rayShare_mem (c := c) ⟨c₀, c₁⟩
    show centreDistSq _ < _
    simp only [centreDistSq, cellMap, layerMap, hp, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    set s := rayShare c
    nlinarith [mul_nonneg (mul_nonneg s₀ (sub_nonneg.2 s₁)) (add_nonneg
      (sq_nonneg (plan.faceShift k j).1) (sq_nonneg (plan.faceShift k j).2)),
      mul_le_mul_of_nonneg_left hB s₀, mul_le_mul_of_nonneg_left hC (sub_nonneg.2 s₁)]

/-- Between the heights of two coupons or beyond them a leg stands over the middle of its face. -/
theorem cellSpace_leg_vertical (hc : plan.IsCoreTilt) (hs : plan.IsSlow) (j : Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1)
    (h : 1 / 100 < |(plan.cellSpace k (leg j u)).2.2 - middleLevel (plan.places.symm k)|) :
    ((plan.cellSpace k (leg j u)).1, (plan.cellSpace k (leg j u)).2.1) =
      place (plan.places.symm k) 0 + plan.faceShift k j :=
  (plan.cellSpace_leg_regime k hc hs j hu).resolve_left h.not_ge

end PatternPlan

end DefectTQFT.MoveBall

end
