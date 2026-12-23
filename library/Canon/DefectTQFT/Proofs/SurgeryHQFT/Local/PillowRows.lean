/-
The ribbons of the pillow at three heights of the cube.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowHeights

/-!
# Rows of the pillow

At the height between a turn of the loop and the coupon on the same side of the plane the drawing
of the pillow has three crossings: the loop on its way to the plane, the loop at the coupon and the
ribbon of the end.  In the plane it has the loop and the two middle ribbons.  The loop on its way
to the plane is leftmost and falls, the others rise.

## Main definitions

* `DefectTQFT.Pillow.rowLevel`: the height on a side of the plane.
* `DefectTQFT.Pillow.IsRow`: a list of the crossings at a height.

## Main results

* `DefectTQFT.Pillow.isRow_side`, `DefectTQFT.Pillow.isRow_middle`: the three rows.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Pillow

open Flatten
open DualModel hiding height

/-! ### The bend of the loop -/

theorem contDiff_bentHeight (c : ℝ) : ContDiff ℝ ∞ (bentHeight c) :=
  contDiff_id.add (contDiff_footWeight.mul (contDiff_const.mul (contDiff_const.sub
    (contDiff_const.mul contDiff_id))))

theorem bentHeight_one_hundredth : bentHeight (1 / 3) (1 / 100) = 33 / 100 := by
  rw [bentHeight, footWeight_eq_one le_rfl]
  norm_num

/-- Below the height of its end the bend of the loop rises. -/
theorem deriv_bentHeight_pos_of_lt {u m : ℝ} (hum : u ≤ m) (hm : m ≤ 1 / 100)
    (h : bentHeight (1 / 3) m < 33 / 100) : 0 < deriv (bentHeight (1 / 3)) u := by
  by_contra hle
  rw [not_lt] at hle
  have h₀ := middle_lt_of_deriv_le_zero (show u ≤ 1 / 4 by linarith) hle
  have ha : AntitoneOn (bentHeight (1 / 3)) (Icc u (1 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (contDiff_bentHeight _).continuous.continuousOn
      ((contDiff_bentHeight _).differentiable (by simp)).differentiableOn fun v hv => ?_
    rw [interior_Icc] at hv
    exact ((strictAntiOn_deriv_bentHeight ⟨h₀.le, hum.trans hm⟩ ⟨(h₀.trans hv.1).le, hv.2.le⟩
      hv.1).trans_le hle).le
  have := ha ⟨hum, hm⟩ (right_mem_Icc.2 (hum.trans hm)) hm
  rw [bentHeight_one_hundredth] at this
  linarith

/-- **The bend of the loop passes the height once**, rising. -/
theorem exists_bend_level : ∃ m ∈ Ioo (0 : ℝ) (1 / 100), bentHeight (1 / 3) m = 7 / 25 ∧
    0 < deriv (bentHeight (1 / 3)) m ∧
    ∀ m' ∈ Icc (0 : ℝ) (1 / 100), bentHeight (1 / 3) m' = 7 / 25 → m' = m := by
  have hc := (contDiff_bentHeight (1 / 3)).continuous
  have h0 : bentHeight (1 / 3) 0 = 0 := by simp [bentHeight, footWeight_eq_zero]
  obtain ⟨m, hm, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 100 by norm_num)
    hc.continuousOn (show (7 / 25 : ℝ) ∈ Icc _ _ by
      rw [h0, bentHeight_one_hundredth]; norm_num)
  have hlt : m < 1 / 100 := lt_of_le_of_ne hm.2 fun e => by
    rw [e, bentHeight_one_hundredth] at he
    norm_num at he
  have hpos : 0 < m := lt_of_le_of_ne hm.1 fun e => by
    rw [← e, h0] at he
    norm_num at he
  have hmono : ∀ {a : ℝ}, a ≤ 1 / 100 → bentHeight (1 / 3) a = 7 / 25 →
      StrictMonoOn (bentHeight (1 / 3)) (Icc 0 a) := fun {a} ha e => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    exact deriv_bentHeight_pos_of_lt hu.2.le ha (by rw [e]; norm_num)
  refine ⟨m, ⟨hpos, hlt⟩, he, deriv_bentHeight_pos_of_lt le_rfl hm.2 (by rw [he]; norm_num),
    fun m' hm' he' => ?_⟩
  rcases le_total m' m with hle | hle
  · exact (hmono hm.2 he).injOn ⟨hm'.1, hle⟩ ⟨hm.1, le_rfl⟩ (he'.trans he.symm)
  · exact (hmono hm'.2 he').injOn ⟨hm'.1, le_rfl⟩ ⟨hm.1, hle⟩ (he'.trans he.symm)

/-! ### The legs at the height -/

/-- The time at which the upper legs reach the height in their linear parts. -/
def riseTime : ℝ :=
  21 / 85

theorem riseTime_mem : riseTime ∈ Icc (0 : ℝ) 1 := by
  constructor <;> norm_num [riseTime]

theorem riseTime_le_topTime : riseTime ≤ topTime := by
  norm_num [riseTime, topTime]

/-- The two upper legs rise through the height in their linear parts. -/
theorem flatLeg_rise {j : Fin 4} (hj : j = 1 ∨ j = 3) :
    (flatLeg j riseTime).2.2 = 7 / 25 ∧ 0 < (deriv (flatLeg j) riseTime).2.2 ∧
      flatLeg j riseTime = flatAffine (legAt j (3 / 25)) := by
  have hu : isUpper j = true := by rcases hj with rfl | rfl <;> rfl
  have hz : DualModel.height j riseTime = 3 / 25 := by
    norm_num [DualModel.height, hu, outward, riseTime]
  have he := flatLeg_eq_affine (j := j) riseTime_mem (Or.inr (by norm_num [riseTime]))
  rw [hz] at he
  refine ⟨by rw [he, flatAffine_height]; norm_num, ?_, he⟩
  rw [deriv_height_of_affine riseTime_mem (Or.inr (by norm_num [riseTime])), hu]
  norm_num [outward]

/-- **The legs at the height**: the loop falls through it on its way to its foot. -/
theorem exists_fallTime : ∃ b ∈ Icc (0 : ℝ) 1, (flatLeg 1 b).2.2 = 7 / 25 ∧
    (deriv (flatLeg 1) b).2.2 < 0 ∧ across (flatLeg 1 b) < across (flatLeg 1 riseTime) ∧
    ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (flatLeg j t).2.2 = 7 / 25 →
      ((j = 1 ∨ j = 3) ∧ t = riseTime) ∨ (j = 1 ∧ t = b) := by
  obtain ⟨m, hm, he, hd, huniq⟩ := exists_bend_level
  have hb : 4 / 5 < 1 - 80 / 17 * m := by linarith [hm.2]
  have hm' : 17 / 80 * (1 - (1 - 80 / 17 * m)) = m := by ring
  have hbend : flatLeg 1 (1 - 80 / 17 * m) = bendPoint 1 m := by
    rw [flatLeg_eq_bend (j := 1) hb.le 1 rfl, hm']
  have hh : (flatLeg 1 (1 - 80 / 17 * m)).2.2 = 7 / 25 := by
    rw [hbend]
    simpa [bendPoint, bentHeight] using he
  refine ⟨_, ⟨by linarith, by linarith [hm.1]⟩, hh, ?_, ?_, fun j t ht hj => ?_⟩
  · rw [show (1 : Fin 4) = Fin.castSucc 1 from rfl, deriv_height_of_bend hb, hm']
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  · -- at one height the bend is left of the linear part
    obtain ⟨hr, -, er⟩ := flatLeg_rise (j := 1) (Or.inl rfl)
    obtain ⟨-, -, hlo, -⟩ := bend_room ⟨hm.1.le, hm.2.le⟩ 1
    obtain ⟨-, -, hb'⟩ := upper_room (j := 1) rfl (show (1 / 20 : ℝ) ≤ 3 / 25 by norm_num)
      (by norm_num)
    rw [max_eq_left (by norm_num)] at hb'
    have hlt := (hlo rfl).2 hm.2
    rw [across, across, hh, hr, hbend, er]
    linarith
  · rcases flatLeg_cases (j := j) ht with ⟨z, e, rfl, -, -⟩ | ⟨i, m', rfl, hm₁, e, et⟩ <;>
      rw [e] at hj
    · left
      rw [flatAffine_height] at hj
      cases hu : isUpper j
      · linarith [((height_mem ht).2 hu).1.2]
      · refine ⟨by fin_cases j <;> simp [isUpper] at hu ⊢, ?_⟩
        simp [DualModel.height, hu, outward] at hj
        rw [riseTime]
        linarith
    · right
      obtain rfl : i = 1 := by
        by_contra hi
        linarith [(bend_height ⟨hm₁.1, hm₁.2.le⟩ i).2.2.1 hi hm₁.2]
      refine ⟨rfl, ?_⟩
      have := huniq m' ⟨hm₁.1, hm₁.2.le⟩ (by simpa [bendPoint, bentHeight] using hj)
      linarith

/-! ### The ribbons -/

/-- The height of a point of a ribbon and the sign of its slope, read on the leg. -/
theorem strand_arcTime (up : Bool) {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hj : j = 3 → t ≤ topTime) :
    (strand (arcOfLeg up j) (arcTime up j t)).2.2 =
        1 / 2 + outward up * (flatLeg j t).2.2 / (2 * cubeLevel) ∧
      (strand (arcOfLeg up j) (arcTime up j t)).2.1 = (readBack (flatLeg j t)).2.1 ∧
      ∃ c > 0, (deriv (strand (arcOfLeg up j)) (arcTime up j t)).2.2 =
        c * (outward (isUpper j) * (deriv (flatLeg j) t).2.2) := by
  obtain ⟨e₁, e₂, -⟩ := arc_arcTime up ht hj
  refine ⟨?_, ?_, (if j = 3 then topTime else 2) / (2 * cubeLevel), ?_, ?_⟩
  · rw [strand_height, e₁]
    cases up <;> simp [onSide, outward]
  · rw [strand, e₁, readBack_onSide]
    cases up <;> simp [flipCube]
  · refine div_pos ?_ (by norm_num [cubeLevel])
    split_ifs <;> norm_num [topTime]
  · rw [deriv_strand_height, e₂, arcRate]
    by_cases hj3 : j = 3 <;> cases up <;> cases isUpper j <;>
      simp [onSide, outward, hj3] <;> ring

/-- A point of a ribbon at a height off the plane is on that side. -/
theorem exists_leg_at (r : Fin 5) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (up : Bool) {h : ℝ}
    (hh : 0 < h) (e : (strand r u).2.2 = 1 / 2 + outward up * h / (2 * cubeLevel)) :
    ∃ j t, t ∈ Icc (0 : ℝ) 1 ∧ r = arcOfLeg up j ∧ u = arcTime up j t ∧
      (flatLeg j t).2.2 = h := by
  obtain ⟨up', j, t, ht, hj, rfl, rfl, -, -, -⟩ := arc_cases r hu
  rw [(strand_arcTime up' ht hj).1] at e
  have hc : (2 * cubeLevel : ℝ) ≠ 0 := by norm_num [cubeLevel]
  have e' : outward up' * (flatLeg j t).2.2 = outward up * h :=
    (div_left_inj' hc).1 (add_left_cancel e)
  have h₀ := (flatLeg_room (j := j) ht).2.2
  obtain rfl : up' = up := by
    cases up <;> cases up' <;> simp [outward] at e' ⊢ <;> linarith
  exact ⟨j, t, ht, rfl, rfl, mul_left_cancel₀ (outward_ne_zero _) e'⟩

/-- At one height the reading keeps the order across. -/
theorem readBack_snd_fst_lt {q q' : ℝ × ℝ × ℝ} (h : |q.2.2| = |q'.2.2|)
    (hlt : across q < across q') : (readBack q).2.1 < (readBack q').2.1 := by
  rw [readBack_eq, readBack_eq, h]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hlt _) (sub_pos.2 (leftEdge_lt_rightEdge _))

/-- A list `w` of all crossings at the height `z`, from left to right, with their slopes. -/
def IsRow (z : ℝ) {n : ℕ} (w : Fin n → Fin 5 × Bool) : Prop :=
  ∃ s : Fin n → ℝ,
    (∀ k, s k ∈ Icc (0 : ℝ) 1 ∧ (strand (w k).1 (s k)).2.2 = z ∧
      0 < outward (w k).2 * (deriv (strand (w k).1) (s k)).2.2) ∧
    StrictMono (fun k => (strand (w k).1 (s k)).2.1) ∧
    ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, (strand r u).2.2 = z → ∃ k, r = (w k).1 ∧ u = s k

/-- The height between the turn of the loop and the coupon on a side of the plane. -/
def rowLevel (up : Bool) : ℝ :=
  1 / 2 + outward up * (7 / 25) / (2 * cubeLevel)

/-- The crossings at the height of a side. -/
def sideRow (up : Bool) : Fin 3 → Fin 5 × Bool :=
  ![(1, false), (1, true), (arcOfLeg up 3, true)]

/-- The crossings in the plane. -/
def middleRow : Fin 3 → Fin 5 × Bool :=
  ![(1, false), (2, true), (3, true)]

theorem strictMono_three {f : Fin 3 → ℝ} (h₀ : f 0 < f 1) (h₁ : f 1 < f 2) : StrictMono f :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [h₀, h₁]

/-- **The row on a side.** -/
theorem isRow_side (up : Bool) : IsRow (rowLevel up) (sideRow up) := by
  obtain ⟨b, hb, hh, hd, hx, hall⟩ := exists_fallTime
  obtain ⟨g₁, d₁, -⟩ := flatLeg_rise (j := 1) (Or.inl rfl)
  obtain ⟨g₃, d₃, -⟩ := flatLeg_rise (j := 3) (Or.inr rfl)
  have hjT : (3 : Fin 4) = 3 → riseTime ≤ topTime := fun _ => riseTime_le_topTime
  have hj1 : ∀ {t : ℝ}, (1 : Fin 4) = 3 → t ≤ topTime := fun h => absurd h (by decide)
  obtain ⟨a₀, y₀, c₀, hc₀, v₀⟩ := strand_arcTime up (j := 1) hb hj1
  obtain ⟨a₁, y₁, c₁, hc₁, v₁⟩ := strand_arcTime up (j := 1) riseTime_mem hj1
  obtain ⟨a₂, y₂, c₂, hc₂, v₂⟩ := strand_arcTime up (j := 3) riseTime_mem hjT
  refine ⟨![arcTime up 1 b, arcTime up 1 riseTime, arcTime up 3 riseTime], ?_,
    strictMono_three ?_ ?_, fun r u hu e => ?_⟩
  · rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨⟨arcTime_mem up hb hj1, ?_, ?_⟩, ⟨arcTime_mem up riseTime_mem hj1, ?_, ?_⟩,
      ⟨arcTime_mem up riseTime_mem hjT, ?_, ?_⟩⟩
    · exact a₀.trans (by rw [hh]; rfl)
    · refine lt_of_lt_of_eq (mul_pos_of_neg_of_neg (show outward false < 0 by norm_num [outward])
        ?_) rfl
      refine lt_of_eq_of_lt v₀ ?_
      exact mul_neg_of_pos_of_neg hc₀ (by simpa [isUpper, outward] using hd)
    · exact a₁.trans (by rw [g₁]; rfl)
    · refine lt_of_lt_of_eq (mul_pos (show 0 < outward true by norm_num [outward]) ?_) rfl
      refine lt_of_lt_of_eq ?_ v₁.symm
      exact mul_pos hc₁ (by simpa [isUpper, outward] using d₁)
    · exact a₂.trans (by rw [g₃]; rfl)
    · refine lt_of_lt_of_eq (mul_pos (show 0 < outward true by norm_num [outward]) ?_) rfl
      refine lt_of_lt_of_eq ?_ v₂.symm
      exact mul_pos hc₂ (by simpa [isUpper, outward] using d₃)
  · refine lt_of_eq_of_lt y₀ (lt_of_lt_of_eq ?_ y₁.symm)
    exact readBack_snd_fst_lt (by rw [hh, g₁]) hx
  · refine lt_of_eq_of_lt y₁ (lt_of_lt_of_eq ?_ y₂.symm)
    refine readBack_snd_fst_lt (by rw [g₁, g₃]) ?_
    have h₁ := (flatLeg_room (j := 1) riseTime_mem).2.1
    have h₃ := (flatLeg_room (j := 3) riseTime_mem).2.1
    simp [side] at h₁ h₃
    linarith
  · obtain ⟨j, t, ht, rfl, rfl, e'⟩ := exists_leg_at r hu up (by norm_num) e
    rcases hall j t ht e' with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨0, rfl, rfl⟩

/-- **The row in the plane.** -/
theorem isRow_middle : IsRow (1 / 2) middleRow := by
  have hm : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hg : ∀ i : Fin 3, flatLeg i.castSucc 1 = bendPoint i 0 := fun i => by
    rw [flatLeg_eq_bend (by norm_num) i rfl]
    norm_num
  have hg0 : ∀ i : Fin 3, (flatLeg i.castSucc 1).2.2 = 0 := fun i => by
    rw [hg i]
    simp [bendPoint, footWeight_eq_zero]
  have hjT : ∀ i : Fin 3, i.castSucc = 3 → (1 : ℝ) ≤ topTime := fun i h =>
    absurd h (Fin.castSucc_lt_last i).ne
  have hpt : ∀ i : Fin 3, arcTime true i.castSucc 1 ∈ Icc (0 : ℝ) 1 ∧
      (strand (arcOfLeg true i.castSucc) (arcTime true i.castSucc 1)).2.2 = 1 / 2 ∧
      (strand (arcOfLeg true i.castSucc) (arcTime true i.castSucc 1)).2.1 =
        (readBack (flatLeg i.castSucc 1)).2.1 ∧
      ∃ c > 0, (deriv (strand (arcOfLeg true i.castSucc)) (arcTime true i.castSucc 1)).2.2 =
        c * -(outward (isUpper i.castSucc)) := fun i => by
    obtain ⟨a, y, c, hc, v⟩ := strand_arcTime true hm (hjT i)
    refine ⟨arcTime_mem true hm (hjT i), by rw [a, hg0]; simp, y, c * (17 / 80), by positivity, ?_⟩
    rw [v, deriv_flatLeg_foot]
    ring
  obtain ⟨s₁, z₁, y₁, c₁, hc₁, v₁⟩ := hpt 1
  obtain ⟨s₂, z₂, y₂, c₂, hc₂, v₂⟩ := hpt 2
  obtain ⟨s₀, z₀, y₀, c₀, hc₀, v₀⟩ := hpt 0
  refine ⟨![arcTime true 1 1, arcTime true 2 1, arcTime true 0 1], ?_, strictMono_three ?_ ?_,
    fun r u hu e => ?_⟩
  · rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨⟨s₁, z₁, ?_⟩, ⟨s₂, z₂, ?_⟩, ⟨s₀, z₀, ?_⟩⟩
    · refine lt_of_lt_of_eq (mul_pos_of_neg_of_neg (show outward false < 0 by norm_num [outward])
        (lt_of_eq_of_lt v₁ ?_)) rfl
      simpa [isUpper, outward] using hc₁
    · refine lt_of_lt_of_eq (mul_pos (show 0 < outward true by norm_num [outward])
        (lt_of_lt_of_eq ?_ v₂.symm)) rfl
      simpa [isUpper, outward] using hc₂
    · refine lt_of_lt_of_eq (mul_pos (show 0 < outward true by norm_num [outward])
        (lt_of_lt_of_eq ?_ v₀.symm)) rfl
      simpa [isUpper, outward] using hc₀
  · refine lt_of_eq_of_lt y₁ (lt_of_lt_of_eq ?_ y₂.symm)
    refine readBack_snd_fst_lt (by rw [hg0, hg0]) ?_
    obtain ⟨-, -, hlo, -⟩ := bend_room (show (0 : ℝ) ∈ Icc 0 (1 / 100) by norm_num) 1
    obtain ⟨-, -, -, hb⟩ := bend_room (show (0 : ℝ) ∈ Icc 0 (1 / 100) by norm_num) 2
    have h₁ := (hlo rfl).1
    have h₂ := hb (by decide)
    rw [across, across, hg0, hg0, hg, hg]
    linarith
  · refine lt_of_eq_of_lt y₂ (lt_of_lt_of_eq ?_ y₀.symm)
    refine readBack_snd_fst_lt (by rw [hg0, hg0]) ?_
    have h₂ := (flatLeg_room (j := Fin.castSucc (2 : Fin 3)) hm).2.1
    have h₀ := (flatLeg_room (j := Fin.castSucc (0 : Fin 3)) hm).2.1
    simp [side] at h₀ h₂ ⊢
    linarith
  · obtain ⟨up, j, t, ht, hj, rfl, rfl, -, -, -⟩ := arc_cases r hu
    rw [(strand_arcTime up ht hj).1] at e
    have hc : (2 * cubeLevel : ℝ) ≠ 0 := by norm_num [cubeLevel]
    have h0 : (flatLeg j t).2.2 = 0 := by
      simpa [div_eq_zero_iff, outward_ne_zero, hc] using e
    have hne : ¬(t < 1 ∨ j = 3) := fun h => ((flatLeg_height ht).1 h).ne' h0
    rw [not_or, not_lt] at hne
    obtain rfl := le_antisymm ht.2 hne.1
    have htime : arcTime up j 1 = arcTime true j 1 := by
      simp only [arcTime, hne.2, if_false]
      split_ifs <;> norm_num
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show j ≠ Fin.last 3 from hne.2)
    rw [htime]
    fin_cases i
    · exact ⟨2, by cases up <;> rfl, rfl⟩
    · exact ⟨0, by cases up <;> rfl, rfl⟩
    · exact ⟨1, by cases up <;> rfl, rfl⟩

end DefectTQFT.Pillow

end
