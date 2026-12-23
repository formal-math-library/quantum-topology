/-
The turn of a column in the drawing with a valley.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ColumnTrack

/-!
# The turn of the upper column of the second half

This column leaves the coupon across the glued disc downwards, turns aside within `ε / 20` of the
middle and rises from there to its field.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.turnTime`: the time at a distance from the middle.
* `DefectTQFT.FRS.Horseshoe.turnLift`: the height of the turn.

## Main results

* `DefectTQFT.FRS.Horseshoe.turn_levels`, `DefectTQFT.FRS.Horseshoe.turn_apart`: where it runs.
* `DefectTQFT.FRS.Horseshoe.turn_rates`: its velocity.
-/

open Set Real RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

/-- The time of an upper column at the distance `e` along the core from the middle. -/
def turnTime (e : ℝ) : ℝ :=
  1 - √(1 - 2 * e / π)

/-- The height of the turn at the distance `e` from the middle. -/
def turnLift (ε e : ℝ) : ℝ :=
  middleLift ε (-e)

variable {ε l s₀ s δ t u e : ℝ}

theorem columnWay_turnTime (he : e ≤ π / 2) : columnWay (turnTime e) = π / 2 - e := by
  have : 0 ≤ 1 - 2 * e / π := by
    rw [sub_nonneg, div_le_one pi_pos]
    linarith
  rw [turnTime, columnWay, sub_sub_cancel, sq_sqrt this]
  field_simp

theorem turnTime_lt {e' : ℝ} (he' : e' ≤ π / 2) (h : e < e') : turnTime e < turnTime e' := by
  have h1 : 2 * e / π < 2 * e' / π := div_lt_div_of_pos_right (by linarith) pi_pos
  have h2 : 0 ≤ 1 - 2 * e' / π := by
    rw [sub_nonneg, div_le_one pi_pos]
    linarith
  exact sub_lt_sub_left (sqrt_lt_sqrt h2 (by linarith)) _

theorem turnTime_handle (s : ℝ) : turnTime (π * s / 2) = 1 - √(1 - s) := by
  rw [turnTime, show 2 * (π * s / 2) / π = s by field_simp]

theorem turnTime_pole : turnTime (π / 2) = 1 := by
  rw [turnTime, show 2 * (π / 2) / π = 1 by field_simp, sub_self, sqrt_zero, sub_zero]

/-! ### The height -/

theorem turnLift_eq (ε e : ℝ) :
    turnLift ε e = valleyShift ε (π / 2 + middleStep ε e) - e * sin (middleTurnAngle ε e) := by
  rw [turnLift, middleLift, middleTurnAngle_neg, middleStep_neg, valleyShift_middle_neg]
  ring

theorem turnLift_of_le (hε : 0 < ε) (he : |e| ≤ ε / 80) : turnLift ε e = ε / 4 - e := by
  rw [turnLift, (middleStep_middleLift_of_le hε (by rwa [abs_neg])).2]
  ring

theorem monotoneOn_valleyShift (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    MonotoneOn (fun D => valleyShift ε (π / 2 + D)) (Icc 0 (π / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun D hD => ?_) (fun D hD => ?_)
    fun D hD => ?_
  · obtain ⟨d, hd, -⟩ := exists_hasDerivAt_valleyShift hε hε1 hD
    exact hd.continuousAt.continuousWithinAt
  · obtain ⟨d, hd, -⟩ := exists_hasDerivAt_valleyShift hε hε1 (interior_subset hD)
    exact hd.differentiableAt.differentiableWithinAt
  · obtain ⟨d, hd, h0, -, -⟩ := exists_hasDerivAt_valleyShift hε hε1 (interior_subset hD)
    rw [hd.deriv]
    exact h0

/-- **The height of the turn** is between those of its ends at `ε / 20`. -/
theorem turnLift_mem (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (he : e ∈ Icc 0 (ε / 20)) :
    turnLift ε e ∈ Icc (ε / 5) (turnLift ε (ε / 20)) := by
  have hπ := pi_gt_three
  obtain ⟨e0, e1⟩ := he
  obtain ⟨d0, d1⟩ := middleStep_le ε e0
  have hs : 0 ≤ sin (middleTurnAngle ε e) :=
    sin_nonneg_of_mem_Icc ⟨(middleTurnAngle_mem ε e).1,
      (middleTurnAngle_mem ε e).2.trans (by linarith [pi_pos])⟩
  have hs' : e * sin (middleTurnAngle ε e) ≤ e := mul_le_of_le_one_right e0 (sin_le_one _)
  have h20 : turnLift ε (ε / 20) = valleyShift ε (π / 2 + ε / 20) := by
    rw [turnLift_eq, middleStep, middleTurnAngle_of_ge hε (le_abs.2 (Or.inl le_rfl)), sin_zero,
      cos_zero, mul_zero, mul_one, sub_zero]
  have hm := monotoneOn_valleyShift hε hε1 ⟨d0, by linarith⟩ ⟨by positivity, by linarith⟩
    (d1.trans e1)
  beta_reduce at hm
  rw [h20, turnLift_eq]
  exact ⟨by linarith [valleyShift_ge hε (π / 2 + middleStep ε e)],
    by linarith [mul_nonneg e0 hs]⟩

/-- **The rates of the turn.** -/
theorem exists_hasDerivAt_turnLift (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (he : e ∈ Ioo 0 (π / 2)) :
    ∃ a c, HasDerivAt (middleStep ε) a e ∧ HasDerivAt (turnLift ε) c e ∧
      (e ≤ ε / 80 → c < 0) ∧ (ε / 80 < e → 0 < a) := by
  obtain ⟨a, ha, -, a1⟩ := exists_hasDerivAt_middleStep hε he.1
  obtain ⟨d0, d1⟩ := middleStep_le ε he.1.le
  obtain ⟨q, hq, -, -, -⟩ :=
    exists_hasDerivAt_valleyShift hε hε1 (D := middleStep ε e) ⟨d0, d1.trans he.2.le⟩
  have hψ : HasDerivAt (middleTurnAngle ε) (deriv (middleTurnAngle ε) e) e :=
    ((contDiff_middleTurnAngle hε).differentiable (by simp) e).hasDerivAt
  have h : HasDerivAt (turnLift ε) (q * a - (sin (middleTurnAngle ε e) +
      e * (cos (middleTurnAngle ε e) * deriv (middleTurnAngle ε) e))) e := by
    refine (((hq.comp (h := middleStep ε) e ha).sub ((hasDerivAt_id' e).mul hψ.sin)
      ).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv (by ring)
    simp [turnLift_eq]
  refine ⟨a, _, ha, h, fun hle => ?_, a1⟩
  have hle' : |e| ≤ ε / 80 := by rwa [abs_of_pos he.1]
  have hmax : IsLocalMax (middleTurnAngle ε) e := Eventually.of_forall fun y => by
    rw [middleTurnAngle_of_le hε hle']
    exact (middleTurnAngle_mem ε y).2
  have ha0 : a = 0 := by
    rw [ha.unique ((hasDerivAt_id' e).mul hψ.cos), hmax.deriv_eq_zero,
      middleTurnAngle_of_le hε hle', cos_pi_div_two]
    ring
  rw [ha0, hmax.deriv_eq_zero, middleTurnAngle_of_le hε hle', sin_pi_div_two]
  norm_num

theorem strictMonoOn_middleStep (hε : 0 < ε) :
    StrictMonoOn (middleStep ε) (Ici (ε / 80)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (contDiff_middleStep hε).continuous.continuousOn
    fun d hd => ?_
  rw [interior_Ici] at hd
  obtain ⟨a, ha, -, a1⟩ := exists_hasDerivAt_middleStep hε (d := d) (by linarith [mem_Ioi.1 hd])
  rw [ha.deriv]
  exact a1 hd

/-! ### The column -/

/-- Within `7 / 20` of the middle the turning column is the turn. -/
theorem columnCurve_turn (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (h₀ : s₀ < 1)
    (hs₀ : (1 - s₀) ^ 2 ≤ ε / 256) (ht : t ≤ 1) (he : |π / 2 - columnWay t| ≤ 7 / 20) :
    columnCurve ε l s₀ true true t = columnUndo ε (0, π / 2 + middleStep ε (π / 2 - columnWay t),
      turnLift ε (π / 2 - columnWay t)) := by
  have ho : middleOffset true t = -(π / 2 - columnWay t) := by simp [middleOffset, side]
  rw [columnCurve_middle hε hε1 true h₀ (lt_of_lt_columnWay hε hs₀ ht
      (by linarith [(abs_le.1 he).2, pi_gt_three])).le (by rwa [ho, abs_neg]), ho,
    middleStep_neg, sub_neg_eq_add]
  rfl

variable (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64) (h₀ : s₀ < 1)
  (hs₀ : (1 - s₀) ^ 2 ≤ ε / 256) (hs : 0 < s) (hsε : s ≤ ε / 4000)
include hε hε1 hl hlε h₀ hs₀ hs hsε

omit hl hlε h₀ hs₀ in
/-- The distance from the middle of a point of the column. -/
theorem turnDistance_mem (ht : t ∈ Icc (columnStart ε s true) 1) :
    π / 2 - columnWay t ∈ Icc (π * s / 2) (π / 2) ∧
      (columnStart ε s true < t → π * s / 2 < π / 2 - columnWay t) := by
  have h1 := columnWay_columnStart (ε := ε) hε (show s ≤ 1 by linarith) true
  simp only [if_true] at h1
  have hm := columnStart_mem hε hε1 (s := s) ⟨hs.le, by linarith⟩ true
  refine ⟨⟨?_, by linarith [columnWay_nonneg t]⟩, fun h => ?_⟩
  · linarith [strictAntiOn_columnWay.antitoneOn (mem_Iic.2 hm.2.le) (mem_Iic.2 ht.2) ht.1]
  · linarith [strictAntiOn_columnWay (mem_Iic.2 hm.2.le) (mem_Iic.2 ht.2) h]

/-- **The levels of the turning column.** -/
theorem turn_levels (ht : t ∈ Icc (columnStart ε s true) 1) :
    let z := (columnCurve ε l s₀ true true t).2.2
    columnLevel ε (-(ε / 8)) < z ∧
      (π / 2 - columnWay t ≤ ε / 20 → z ≤ columnLevel ε (turnLift ε (ε / 20))) ∧
      (ε / 20 < π / 2 - columnWay t → columnLevel ε (turnLift ε (ε / 20)) < z) ∧
      (t < 1 → z < (columnCurve ε l s₀ true true 1).2.2) := by
  intro z
  have hπ := pi_gt_three
  obtain ⟨⟨e0, e1⟩, -⟩ := turnDistance_mem hε hε1 hs hsε ht
  have hps : 0 < π * s / 2 := by positivity
  set t₂ := turnTime (ε / 20) with ht₂
  have hw₂ : columnWay t₂ = π / 2 - ε / 20 := columnWay_turnTime (by linarith)
  have hps' : π * s / 2 < ε / 20 := by nlinarith [pi_lt_d2]
  have h₂1 : t₂ < 1 := turnTime_pole ▸ turnTime_lt le_rfl (by linarith)
  have hσ₂ : columnStart ε s true ≤ t₂ := by
    simp only [columnStart, if_true, ← turnTime_handle]
    exact (turnTime_lt (by linarith) hps').le
  have hmono := strictMonoOn_columnHeight (σ := t₂) hε hε1 hl hlε h₀ hs₀
    (show s ∈ Ioc 0 (1 / 2) from ⟨hs, by linarith⟩) true true hσ₂ (fun _ _ => hw₂.le)
  have hz₂ : (columnCurve ε l s₀ true true t₂).2.2 = columnLevel ε (turnLift ε (ε / 20)) := by
    rw [columnCurve_turn hε hε1 h₀ hs₀ h₂1.le (by
      rw [hw₂, sub_sub_cancel, abs_of_pos (by positivity)]; linarith), hw₂, sub_sub_cancel]
    rfl
  have hlow : columnLevel ε (-(ε / 8)) < columnLevel ε (turnLift ε (ε / 20)) :=
    strictMono_columnLevel hε (by
      linarith [(turnLift_mem hε hε1 (show ε / 20 ∈ Icc 0 (ε / 20) from
        ⟨by positivity, le_rfl⟩)).1])
  rcases le_or_gt (π / 2 - columnWay t) (ε / 20) with h | h
  · obtain ⟨m1, m2⟩ := turnLift_mem hε hε1 (e := π / 2 - columnWay t) ⟨by linarith, h⟩
    have e : z = columnLevel ε (turnLift ε (π / 2 - columnWay t)) := by
      simp only [z, columnCurve_turn (l := l) hε hε1 h₀ hs₀ ht.2
        (by rw [abs_of_nonneg (by linarith)]; linarith)]
      rfl
    have hle : z ≤ columnLevel ε (turnLift ε (ε / 20)) :=
      e ▸ (strictMono_columnLevel hε).monotone m2
    refine ⟨e ▸ strictMono_columnLevel hε (by linarith), fun _ => hle,
      fun h' => absurd h (not_le.2 h'), fun _ => ?_⟩
    calc z ≤ (columnCurve ε l s₀ true true t₂).2.2 := hz₂ ▸ hle
      _ < _ := hmono (left_mem_Icc.2 h₂1.le) (right_mem_Icc.2 h₂1.le) h₂1
  · have ht₂t : t₂ < t := by
      by_contra hn
      linarith [strictAntiOn_columnWay.antitoneOn (mem_Iic.2 ht.2) (mem_Iic.2 h₂1.le)
        (not_lt.1 hn)]
    have hgt : columnLevel ε (turnLift ε (ε / 20)) < z :=
      hz₂ ▸ hmono (left_mem_Icc.2 h₂1.le) ⟨ht₂t.le, ht.2⟩ ht₂t
    exact ⟨hlow.trans hgt, fun h' => absurd h' (not_le.2 h), fun _ => hgt,
      fun h1 => hmono ⟨ht₂t.le, ht.2⟩ (right_mem_Icc.2 h₂1.le) h1⟩

/-- **The turning column keeps off the coupon across the glued disc.** -/
theorem turn_apart (hδ : 0 < δ) (hδε : δ ≤ ε / 32) (ht : t ∈ Icc (columnStart ε s true) 1) :
    let z := (columnCurve ε l s₀ true true t).2.2
    let y := (columnCurve ε l s₀ true true t).2.1
    let z₀ := columnLevel ε (ε / 4 - π * s / 2)
    (π / 2 - columnWay t ≤ ε / 80 → z ≤ z₀ ∧ (columnStart ε s true < t → z < z₀)) ∧
      (y = 1 / 2 → z ≤ z₀) ∧
      (columnStart ε s true < t → z < z₀ ∨ handleSide δ 1 < y) := by
  intro z y z₀
  have hπ := pi_gt_three
  obtain ⟨⟨e0, e1⟩, e2⟩ := turnDistance_mem hε hε1 hs hsε ht
  set e := π / 2 - columnWay t with he
  have hps : 0 < π * s / 2 := by positivity
  have hps' : π * s / 2 < ε / 2000 := by nlinarith [pi_lt_d2]
  have hform : e ≤ 7 / 20 → z = columnLevel ε (turnLift ε e) ∧
      y = columnAcross (π / 2 + middleStep ε e) := fun h => by
    simp only [z, y, columnCurve_turn (l := l) hε hε1 h₀ hs₀ ht.2
      (by rw [abs_of_nonneg (by linarith)]; exact h)]
    exact ⟨rfl, rfl⟩
  have hfirst : e ≤ ε / 80 → z ≤ z₀ ∧ (columnStart ε s true < t → z < z₀) := fun h => by
    rw [(hform (by linarith)).1, turnLift_of_le hε (by rwa [abs_of_nonneg (by linarith)])]
    exact ⟨(strictMono_columnLevel hε).monotone (by linarith),
      fun h' => strictMono_columnLevel hε (by linarith [e2 h'])⟩
  have hside : δ / 32 ≤ ε / 1024 := by linarith
  have hfar : ε / 20 < e → handleSide δ 1 < y := fun h => by
    obtain ⟨_, x, _, hc, -, hx, -, -, hxb⟩ := columnCurve_above (s₀ := s₀) hε hε1 hl hlε h₀ hs₀
      true ht.2 (by linarith)
    simp only [y, hc, columnUndo_mk, handleSide]
    have := hxb rfl h
    exact strictMonoOn_columnAcross ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith [hx.2]⟩ (by linarith)
  refine ⟨hfirst, fun hy => ?_, fun h' => ?_⟩
  · rcases le_or_gt e (ε / 80) with h | h
    · exact (hfirst h).1
    exfalso
    rcases le_or_gt e (ε / 20) with h1 | h1
    · have hst : 0 < middleStep ε e := by
        have := strictMonoOn_middleStep hε self_mem_Ici (mem_Ici.2 h.le) h
        rwa [(middleStep_middleLift_of_le hε (d := ε / 80)
          (by rw [abs_of_pos (by positivity)])).1] at this
      have hle := (middleStep_le ε (show 0 ≤ e by linarith)).2
      have := strictMonoOn_columnAcross (a := π / 2) (b := π / 2 + middleStep ε e)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      rw [columnAcross_half, ← (hform (by linarith)).2, hy] at this
      exact lt_irrefl _ this
    · have h2 := hfar h1
      rw [hy, handleSide] at h2
      have := strictMonoOn_columnAcross (a := π / 2) (b := π / 2 + δ / 16 * (1 - 1 / 2))
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      rw [columnAcross_half] at this
      linarith
  · rcases le_or_gt e (ε / 80) with h | h
    · exact Or.inl ((hfirst h).2 h')
    rcases le_or_gt e (ε / 20) with h1 | h1
    swap
    · exact Or.inr (hfar h1)
    obtain ⟨hz, hy⟩ := hform (by linarith)
    obtain ⟨d0, d1⟩ := middleStep_le ε (show 0 ≤ e by linarith)
    rcases le_or_gt (middleStep ε e) (ε / 960) with hsm | hbig
    · refine Or.inl (hz ▸ strictMono_columnLevel hε ?_)
      rw [turnLift_eq, valleyShift_middle hε (by
        rw [add_sub_cancel_left, abs_of_nonneg d0]; exact hsm)]
      obtain ⟨m1, m2⟩ := middleTurnAngle_mem ε e
      set ψ := middleTurnAngle ε e
      have hc : cos ψ ≤ 1 / 12 := by
        by_contra hn
        have : ε / 960 < e * cos ψ :=
          calc ε / 960 = ε / 80 * (1 / 12) := by ring
            _ < e * cos ψ := mul_lt_mul'' h (not_le.1 hn) (by positivity) (by norm_num)
        exact absurd hsm (not_le.2 this)
      have hsin : 1 / 2 ≤ sin ψ := by
        nlinarith [sin_sq_add_cos_sq ψ, sin_nonneg_of_mem_Icc (x := ψ) ⟨m1, by linarith⟩,
          cos_nonneg_of_mem_Icc (x := ψ) ⟨by linarith, m2⟩]
      have : ε / 80 * (1 / 2) ≤ e * sin ψ := mul_le_mul h.le hsin (by norm_num) (by linarith)
      linarith
    · refine Or.inr (hy ▸ ?_)
      exact strictMonoOn_columnAcross ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)

/-- **Where the turning column returns to a level it is further aside.** -/
theorem turn_order (ht : t ∈ Icc (columnStart ε s true) 1)
    (hu : u ∈ Icc (columnStart ε s true) 1) (htu : t < u)
    (hz : (columnCurve ε l s₀ true true t).2.2 = (columnCurve ε l s₀ true true u).2.2) :
    (columnCurve ε l s₀ true true t).2.1 < (columnCurve ε l s₀ true true u).2.1 := by
  have hπ := pi_gt_three
  obtain ⟨⟨a0, a1⟩, -⟩ := turnDistance_mem hε hε1 hs hsε ht
  obtain ⟨⟨c0, c1⟩, -⟩ := turnDistance_mem hε hε1 hs hsε hu
  set e := π / 2 - columnWay t with he
  set e' := π / 2 - columnWay u with he'
  have hps : 0 < π * s / 2 := by positivity
  have hee : e < e' := by
    linarith [strictAntiOn_columnWay (mem_Iic.2 ht.2) (mem_Iic.2 hu.2) htu]
  obtain ⟨-, t1, t2, -⟩ := turn_levels hε hε1 hl hlε h₀ hs₀ hs hsε ht
  obtain ⟨-, -, u2, -⟩ := turn_levels hε hε1 hl hlε h₀ hs₀ hs hsε hu
  rcases le_or_gt e (ε / 20) with h | h
  swap
  · exfalso
    have hw₂ : columnWay t ≤ π / 2 - ε / 20 := by linarith
    have := strictMonoOn_columnHeight (σ := t) hε hε1 hl hlε h₀ hs₀
      (show s ∈ Ioc 0 (1 / 2) from ⟨hs, by linarith⟩) true true ht.1 (fun _ _ => hw₂)
      (left_mem_Icc.2 ht.2) ⟨htu.le, hu.2⟩ htu
    exact this.ne hz
  rcases le_or_gt e' (ε / 20) with h' | h'
  swap
  · exfalso
    linarith [t1 h, u2 h']
  rw [columnCurve_turn (l := l) hε hε1 h₀ hs₀ ht.2 (by rw [abs_of_nonneg (by linarith)]; linarith),
    columnCurve_turn (l := l) hε hε1 h₀ hs₀ hu.2 (by rw [abs_of_nonneg (by linarith)]; linarith)]
    at hz ⊢
  simp only [columnUndo_mk, ← he, ← he'] at hz ⊢
  rcases le_or_gt e' (ε / 80) with h8 | h8
  · exfalso
    rw [turnLift_of_le hε (by rw [abs_of_nonneg (by linarith)]; linarith),
      turnLift_of_le hε (by rw [abs_of_nonneg (by linarith)]; linarith)] at hz
    linarith [strictMono_columnLevel hε (show ε / 4 - e' < ε / 4 - e by linarith)]
  obtain ⟨d0, d1⟩ := middleStep_le ε (show 0 ≤ e by linarith)
  obtain ⟨f0, f1⟩ := middleStep_le ε (show 0 ≤ e' by linarith)
  refine strictMonoOn_columnAcross ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
  refine (add_lt_add_iff_left _).2 ?_
  rcases le_or_gt e (ε / 80) with h9 | h9
  · rw [(middleStep_middleLift_of_le hε (by rwa [abs_of_nonneg (by linarith)])).1]
    have := strictMonoOn_middleStep hε self_mem_Ici (mem_Ici.2 h8.le) h8
    rwa [(middleStep_middleLift_of_le hε (d := ε / 80)
      (by rw [abs_of_pos (by positivity)])).1] at this
  · exact strictMonoOn_middleStep hε (mem_Ici.2 h9.le) (mem_Ici.2 h8.le) hee

/-- **The velocity of the turning column.** -/
theorem turn_rates (ht : t ∈ Icc (columnStart ε s true) 1) :
    let v := deriv (columnCurve ε l s₀ true true) t
    (v.2.2 = 0 → 0 < v.2.1) ∧ (π / 2 - columnWay t ≤ ε / 80 → v.2.2 < 0) ∧
      (ε / 20 < π / 2 - columnWay t → 0 < v.2.2) := by
  intro v
  have hπ := pi_gt_three
  have hsh : s ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hs, by linarith⟩
  obtain ⟨⟨e0, e1⟩, -⟩ := turnDistance_mem hε hε1 hs hsε ht
  set e := π / 2 - columnWay t with he
  have hps : 0 < π * s / 2 := by positivity
  have hd : HasDerivAt (columnCurve ε l s₀ true true) v t :=
    (((contDiffOn_columnCurve hε hε1 true true).contDiffAt
      ((isOpen_columnSlabTimes ε l s₀ true true).mem_nhds (Icc_subset_columnSlabTimes hε hε1 hl hlε
        h₀ hs₀ hsh true true ht))).differentiableAt (by simp)).hasDerivAt
  rcases lt_or_ge (ε / 20) e with h | h
  · obtain ⟨p, p0, hp⟩ := exists_hasDerivAt_columnHeight hε hε1 hl hlε h₀ hs₀ true true ht.2
      (columnWay_le_start hε hε1 hsh true ht).2 (fun _ _ => by linarith)
    have hv : v.2.2 = p := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd).unique hp
    exact ⟨fun h0 => absurd (hv ▸ h0) p0.ne', fun h' => by linarith, fun _ => hv ▸ p0⟩
  obtain ⟨a, c, ha, hc, c0, a0⟩ :=
    exists_hasDerivAt_turnLift hε hε1 (e := e) ⟨by linarith, by linarith⟩
  obtain ⟨d, d0, hA⟩ := exists_hasDerivAt_columnAcross (x := π / 2 + middleStep ε e) (by
    obtain ⟨q0, q1⟩ := middleStep_le ε (show 0 ≤ e by linarith)
    constructor <;> linarith)
  have hin : HasDerivAt (fun y => π / 2 - columnWay y) (π * (1 - t)) t :=
    ((hasDerivAt_columnWay t).const_sub (π / 2)).congr_deriv (neg_neg _)
  have hk : 0 < π * (1 - t) := by
    refine mul_pos pi_pos (sub_pos.2 ?_)
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · simp [he, columnWay] at h
      linarith
    · exact h1
  have hT : HasDerivAt (columnCurve ε l s₀ true true)
      (5 / 12 * 0, d * (a * (π * (1 - t))), c * (π * (1 - t)) / (50 * ε)) t := by
    refine (hasDerivAt_columnUndo (x := fun y => π / 2 + middleStep ε (π / 2 - columnWay y)) hA
      (hasDerivAt_const t (0 : ℝ)) ((ha.comp t hin).const_add _) (hc.comp t hin)
      ).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y in 𝓝 t, |π / 2 - columnWay y| < 7 / 20 :=
      hin.continuousAt.abs.eventually (Iio_mem_nhds (by
        show |e| < 7 / 20
        rw [abs_of_nonneg (by linarith)]; linarith))
    have hev' : ∀ᶠ y in 𝓝 t, y < 1 := Iio_mem_nhds (by nlinarith)
    filter_upwards [hev, hev'] with y hy hy'
    exact columnCurve_turn hε hε1 h₀ hs₀ hy'.le hy.le
  rw [show v = _ from hd.unique hT]
  refine ⟨fun h0 => ?_, fun h8 => ?_, fun h' => absurd h (not_le.2 h')⟩
  · have hne : ε / 80 < e := by
      by_contra hn
      have := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (c0 (not_lt.1 hn)) hk)
        (show 0 < 50 * ε by positivity)
      exact this.ne h0
    exact mul_pos d0 (mul_pos (a0 hne) hk)
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (c0 h8) hk) (by positivity)

end DefectTQFT.FRS.Horseshoe

end
