/-
The velocities of the edge and of its turned picture stay apart along segments.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.EdgePicture.Apart

/-!
# The edge and its turned picture: the velocities

The velocities of a ribbon at one point in the two pictures span a segment which misses the
origin, so that the ribbons stay regular along the affine family between the pictures.

## Main results

* `DefectTQFT.FRS.edgeTurn_regular`: the ribbons stay regular.
* `DefectTQFT.FRS.deriv_turnedHeight_ends`: the vertical velocities where a ribbon meets a coupon.
-/

open Set Real Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

variable {s : ℝ}

theorem deriv_turn_three (s : ℝ) :
    deriv (turnedAcross 3) s = -(deriv turnSide (straightDepth s) * deriv straightDepth s) ∧
      deriv (turnedHeight 3) s = deriv turnRise (straightDepth s) * deriv straightDepth s := by
  have hd := (contDiff_straightDepth.differentiable (by simp) s).hasDerivAt
  have hA := ((contDiff_turnSide.differentiable (by simp) _).hasDerivAt.comp s hd).const_sub 10
  have hB := ((contDiff_turnRise.differentiable (by simp) _).hasDerivAt.comp s hd).const_add 20
  rw [show turnedAcross 3 = fun s => 10 - (turnSide ∘ straightDepth) s from
      funext fun s => (turn_three s).1,
    show turnedHeight 3 = fun s => 20 + (turnRise ∘ straightDepth) s from
      funext fun s => (turn_three s).2]
  exact ⟨hA.deriv, hB.deriv⟩

theorem deriv_turn_five (s : ℝ) :
    deriv (turnedAcross 5) s =
        deriv turnSide (straightDepth (1 - s)) * -deriv straightDepth (1 - s) ∧
      deriv (turnedHeight 5) s =
        -(deriv turnRise (straightDepth (1 - s)) * -deriv straightDepth (1 - s)) := by
  have hd : HasDerivAt (fun s => straightDepth (1 - s)) (-deriv straightDepth (1 - s)) s := by
    have h := (contDiff_straightDepth.differentiable (by simp) (1 - s)).hasDerivAt.comp s
      ((hasDerivAt_id' s).const_sub 1)
    rw [mul_neg, mul_one] at h
    exact h
  have hA := ((contDiff_turnSide.differentiable (by simp) _).hasDerivAt.comp s hd).const_add 10
  have hB := ((contDiff_turnRise.differentiable (by simp) _).hasDerivAt.comp s hd).const_sub 20
  rw [show turnedAcross 5 = fun s => 10 + (turnSide ∘ fun s => straightDepth (1 - s)) s from
      funext fun s => (turn_five s).1,
    show turnedHeight 5 = fun s => 20 - (turnRise ∘ fun s => straightDepth (1 - s)) s from
      funext fun s => (turn_five s).2]
  exact ⟨hA.deriv, hB.deriv⟩

theorem deriv_turnedAcross_four (hs : 0 ≤ s) :
    deriv (turnedAcross 4) s = deriv turnRise (1 + 17 / 2 * s) * (17 / 2) := by
  have h := (((contDiff_turnRise.differentiable (by simp) _).hasDerivAt.comp s
    (((hasDerivAt_id' s).const_mul (17 / 2 : ℝ)).const_add 1)).const_add 10).deriv
  rw [mul_one] at h
  refine Eq.trans (EventuallyEq.deriv_eq ?_) h
  filter_upwards [eventually_gt_nhds (show -(2 / 17) < s by linarith)] with t ht
  exact turnedAcross_four ht.le

theorem deriv_turnedHeight_four (h : 1 + 17 / 2 * s ∈ Ioo (41 / 16 : ℝ) 8) :
    deriv (turnedHeight 4) s = deriv turnSide (1 + 17 / 2 * s) * (17 / 2) := by
  have hd := (((contDiff_turnSide.differentiable (by simp) _).hasDerivAt.comp s
    (((hasDerivAt_id' s).const_mul (17 / 2 : ℝ)).const_add 1)).const_add 20).deriv
  rw [mul_one] at hd
  refine Eq.trans (EventuallyEq.deriv_eq ?_) hd
  filter_upwards [(show Continuous fun t : ℝ => 1 + 17 / 2 * t by fun_prop).continuousAt
    (Ioo_mem_nhds h.1 h.2)] with t ht
  exact turnedHeight_four_middle (Ioo_subset_Icc_self ht)

theorem deriv_turn_right {r : Fin 6} (hr : r = 0 ∨ r = 1 ∨ r = 2) (hs : s ≤ 1) :
    deriv (turnedAcross r) s = deriv (fun s => (straightPoint r s).1) s ∧
      deriv (turnedHeight r) s = deriv (fun s => (straightPoint r s).2) s := by
  constructor <;> refine EventuallyEq.deriv_eq ?_ <;>
    filter_upwards [eventually_lt_nhds (show s < 4 / 3 by linarith)] with t ht
  · exact congrArg Prod.fst (turn_right hr ht.le)
  · exact congrArg Prod.snd (turn_right hr ht.le)

theorem straightPoint_two_deriv (s : ℝ) :
    deriv (fun s => (straightPoint 2 s).1) s = -(15 / 2) ∧
      deriv (fun s => (straightPoint 2 s).2) s =
        deriv edgeTurnHeight (28 - 15 / 2 * s) * -(15 / 2) := by
  have h : HasDerivAt (fun s : ℝ => 28 - 15 / 2 * s) (-(15 / 2 * 1)) s :=
    ((hasDerivAt_id' s).const_mul _).const_sub 28
  rw [mul_one] at h
  exact ⟨h.deriv,
    ((contDiff_edgeTurnHeight.differentiable (by simp) _).hasDerivAt.comp s h).deriv⟩

/-- **The ribbons stay regular** between the two pictures. -/
theorem edgeTurn_regular (r : Fin 6) (hs : s ∈ Icc (0 : ℝ) 1) :
    (0 : ℝ × ℝ) ∉ segment ℝ (deriv (edgeAcross r) s, deriv (edgeHeight r) s)
      (deriv (turnedAcross r) s, deriv (turnedHeight r) s) := by
  have hd : ∀ {a b : ℝ}, DifferentiableAt ℝ (smoothStep a b) s := fun {a b} =>
    (contDiff_smoothStep a b).differentiable (by simp) s
  have hm : ∀ {a b : ℝ}, a < b → 0 ≤ deriv (smoothStep a b) s := fun h =>
    (monotone_smoothStep h).deriv_nonneg
  have hp : ((deriv (edgeAcross r) s, deriv (edgeHeight r) s) : ℝ × ℝ) ≠ 0 := fun e =>
    edge_regular r hs (Prod.ext_iff.1 e).2 (Prod.ext_iff.1 e).1
  fin_cases r
  · refine zero_notMem_segment_of_pos 0 1 ?_ ?_
    · simp [edgeHeight, deriv_quadHeight]
    · simp [(deriv_turn_right (r := 0) (by simp) hs.2).2, straightPoint]
  · refine zero_notMem_segment_of_pos 0 1 ?_ ?_
    · simp [edgeHeight, deriv_quadHeight]
    · simp [(deriv_turn_right (r := 1) (by simp) hs.2).2, straightPoint]
  · obtain ⟨e₁, e₂⟩ := deriv_turn_right (r := 2) (by simp) hs.2
    rw [(straightPoint_two_deriv s).1] at e₁
    refine zero_notMem_segment_of_mul_nonneg hp (fun e => ?_) ?_ fun _ h => ?_
    · have := (Prod.ext_iff.1 e).1
      simp [e₁] at this
    · simp only [Fin.reduceFinMk, e₁, edgeAcross]
      rw [deriv_const_sub, deriv_const_mul _ hd]
      nlinarith [hm (a := (3 / 4 : ℝ)) (b := 11 / 12) (by norm_num)]
    · simp [e₁] at h
  · simp only [Fin.reduceFinMk] at hp ⊢
    obtain ⟨e₁, e₂⟩ := deriv_turn_three s
    have hd0 := deriv_straightDepth_neg s
    rcases lt_or_ge s (1 / 3) with h | h
    · refine zero_notMem_segment_of_pos 0 (-1) ?_ ?_
      · simp only [edgeHeight, deriv_quadHeight, zero_mul, zero_add]
        linarith
      · simp only [e₂, zero_mul, zero_add]
        nlinarith [deriv_turnRise_pos (seven_lt_straightDepth h)]
    have hv : straightDepth s ∈ Ioc (0 : ℝ) 7 :=
      ⟨by linarith [(straightDepth_mem hs).1], straightDepth_le_seven h⟩
    have hA := deriv_turnSide_nonneg ⟨hv.1.le, hv.2⟩
    have key : deriv (turnedAcross 3) s = 0 → 4 / 7 < s ∧ 0 < deriv (turnedHeight 3) s :=
      fun e => by
      rw [e₁] at e
      have hi := le_of_deriv_turnSide_eq_zero hv (by simpa [hd0.ne] using e)
      rw [e₂, deriv_turnRise_inner ⟨hv.1.le, hi⟩]
      exact ⟨four_sevenths_lt hi, by linarith⟩
    refine zero_notMem_segment_of_mul_nonneg hp (fun e => ?_) ?_ fun ep eq => ?_
    · linarith [(key (Prod.ext_iff.1 e).1).2, (Prod.ext_iff.1 e).2,
        show (0 : ℝ × ℝ).2 = 0 from rfl]
    · simp only [e₁, edgeAcross]
      rw [deriv_const_add, deriv_const_mul _ hd]
      exact mul_nonneg (mul_nonneg (by norm_num) (hm (by norm_num)))
        (by nlinarith)
    · obtain ⟨h47, hy⟩ := key eq
      have h67 : 6 / 7 ≤ s := by
        by_contra hne
        simp only [edgeAcross] at ep
        rw [deriv_const_add, deriv_const_mul _ hd] at ep
        linarith [deriv_smoothStep_pos (a := 5 / 7 - 1 / 7) (b := 5 / 7 + 1 / 7) (t := s)
          (by norm_num) ⟨by linarith, by linarith [not_le.1 hne]⟩]
      refine mul_pos ?_ hy
      simp only [edgeHeight, deriv_quadHeight]
      linarith
  · simp only [Fin.reduceFinMk] at hp ⊢
    have e₁ := deriv_turnedAcross_four hs.1
    have key : deriv (turnedAcross 4) s = 0 → 0 < deriv (turnedHeight 4) s := fun e => by
      have hB : deriv turnRise (1 + 17 / 2 * s) = 0 := by simpa [e₁] using e
      have h7 : 1 + 17 / 2 * s ≤ 7 :=
        not_lt.1 fun hlt => (deriv_turnRise_pos hlt).ne' hB
      have hi : 45 / 16 < 1 + 17 / 2 * s := not_le.1 fun hle => by
        linarith [deriv_turnRise_inner (v := 1 + 17 / 2 * s) ⟨by linarith [hs.1], hle⟩]
      rw [deriv_turnedHeight_four ⟨by linarith, by linarith⟩]
      linarith [sin_le_deriv_turnSide (v := 1 + 17 / 2 * s) ⟨by linarith [hs.1], h7⟩,
        sin_edgeTurnAngle_pos (q := (1 + 17 / 2 * s) ^ 2) ⟨by nlinarith, by nlinarith⟩]
    refine zero_notMem_segment_of_mul_nonneg hp (fun e => ?_) ?_ fun _ eq => ?_
    · linarith [key (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2,
        show (0 : ℝ × ℝ).2 = 0 from rfl]
    · simp only [e₁, edgeAcross]
      rw [deriv_const_add, deriv_const_mul _ hd]
      rcases le_or_gt s (5 / 8) with h | h
      · rw [IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => by
          rw [smoothStep_of_le (by norm_num) h]
          exact smoothStep_nonneg _ _ x)]
        simp
      refine mul_nonneg (mul_nonneg (by norm_num) (hm (by norm_num))) (mul_nonneg ?_ (by norm_num))
      rcases le_or_gt (1 + 17 / 2 * s) 7 with h7 | h7
      · refine le_trans ?_ (cos_le_deriv_turnRise (by linarith))
        rw [edgeTurnAngle_of_mem ⟨by nlinarith, by nlinarith⟩, cos_pi_div_two]
      · exact (deriv_turnRise_pos h7).le
    · refine mul_pos ?_ (key eq)
      simp [edgeHeight, deriv_quadHeight]
  · simp only [Fin.reduceFinMk] at hp ⊢
    obtain ⟨e₁, e₂⟩ := deriv_turn_five s
    have hd0 := deriv_straightDepth_neg (1 - s)
    rcases lt_or_ge (2 / 3) s with h | h
    · refine zero_notMem_segment_of_pos 0 (-1) ?_ ?_
      · simp only [edgeHeight, deriv_quadHeight, zero_mul, zero_add]
        linarith
      · simp only [e₂, zero_mul, zero_add]
        nlinarith [deriv_turnRise_pos (seven_lt_straightDepth (s := 1 - s) (by linarith))]
    have hv : straightDepth (1 - s) ∈ Ioc (0 : ℝ) 7 :=
      ⟨by linarith [(straightDepth_mem (s := 1 - s) ⟨by linarith, by linarith [hs.1]⟩).1],
        straightDepth_le_seven (by linarith)⟩
    have hA := deriv_turnSide_nonneg ⟨hv.1.le, hv.2⟩
    have key : deriv (turnedAcross 5) s = 0 → s < 3 / 7 ∧ 0 < deriv (turnedHeight 5) s :=
      fun e => by
      rw [e₁] at e
      have hi := le_of_deriv_turnSide_eq_zero hv (by simpa [hd0.ne] using e)
      rw [e₂, deriv_turnRise_inner ⟨hv.1.le, hi⟩]
      exact ⟨by linarith [four_sevenths_lt hi], by linarith⟩
    have hE : deriv (edgeAcross 5) s = 5 * deriv (smoothStep (1 / 7) (3 / 7)) s := by
      refine (EventuallyEq.deriv_eq ((eventually_lt_nhds (show s < 9 / 10 by linarith)).mono
        fun t ht => edgeAcross_five_le ht.le)).trans ?_
      rw [deriv_const_add, deriv_const_mul _ hd]
    refine zero_notMem_segment_of_mul_nonneg hp (fun e => ?_) ?_ fun ep eq => ?_
    · linarith [(key (Prod.ext_iff.1 e).1).2, (Prod.ext_iff.1 e).2,
        show (0 : ℝ × ℝ).2 = 0 from rfl]
    · simp only [e₁, hE]
      exact mul_nonneg (mul_nonneg (by norm_num) (hm (by norm_num)))
        (mul_nonneg hA (by linarith))
    · obtain ⟨h37, hy⟩ := key eq
      have h17 : s ≤ 1 / 7 := by
        by_contra hne
        simp only [hE] at ep
        linarith [deriv_smoothStep_pos (a := (1 / 7 : ℝ)) (b := 3 / 7) (t := s)
          (by norm_num) ⟨not_le.1 hne, h37⟩]
      refine mul_pos ?_ hy
      simp only [edgeHeight, deriv_quadHeight]
      linarith

/-- The vertical velocities of the turned ribbons where they meet the coupons. -/
theorem deriv_turnedHeight_ends :
    deriv (turnedHeight 0) 1 = 19 ∧ deriv (turnedHeight 1) 0 = 19 ∧
      0 < deriv (turnedHeight 2) 0 ∧ 0 < deriv (turnedHeight 2) 1 ∧ deriv (turnedHeight 3) 1 = 1 ∧
      0 < deriv (turnedHeight 4) 0 ∧ 0 < deriv (turnedHeight 4) 1 ∧
      deriv (turnedHeight 5) 0 = 1 := by
  obtain ⟨d₁, d₂, d₃, d₄⟩ := deriv_edgeTurnHeight
  have dd : deriv straightDepth 1 = -1 := by
    have h : HasDerivAt straightDepth (0 + (-1) + 18 * ((3 : ℕ) * (1 - 1) ^ (3 - 1) * (-1))) 1 :=
      ((hasDerivAt_const 1 (1 : ℝ)).add ((hasDerivAt_id' 1).const_sub 1)).add
        ((((hasDerivAt_id' 1).const_sub 1).pow 3).const_mul 18)
    simpa using h.deriv
  have d1 : straightDepth 1 = 1 := by norm_num [straightDepth]
  have four : ∀ {s : ℝ} {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' (11 + 17 / 2 * s) →
      turnedHeight 4 =ᶠ[𝓝 s] (fun t => f (11 + 17 / 2 * t)) →
      deriv (turnedHeight 4) s = f' * (17 / 2) := fun {s f f'} hf he => by
    have h := (hf.comp s (((hasDerivAt_id' s).const_mul (17 / 2 : ℝ)).const_add 11)).deriv
    rw [mul_one] at h
    exact he.deriv_eq.trans h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [(deriv_turn_right (r := 0) (by simp) (le_refl (1 : ℝ))).2, straightPoint]
  · simp [(deriv_turn_right (r := 1) (by simp) zero_le_one).2, straightPoint]
  · rw [(deriv_turn_right (r := 2) (by simp) zero_le_one).2, (straightPoint_two_deriv 0).2]
    norm_num [d₂]
  · rw [(deriv_turn_right (r := 2) (by simp) le_rfl).2, (straightPoint_two_deriv 1).2]
    norm_num [d₄]
  · rw [(deriv_turn_three 1).2, d1, dd, deriv_turnRise_inner (by norm_num)]
    norm_num
  · rw [four (f := fun u => 40 - edgeTurnHeight u) (f' := -deriv edgeTurnHeight 11)]
    · rw [d₁]
      norm_num
    · norm_num
      exact (contDiff_edgeTurnHeight.differentiable (by simp) _).hasDerivAt.const_sub 40
    · filter_upwards [Ioo_mem_nhds (show (-(2 / 17) : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 9 by norm_num)] with t ht
      rw [turnedHeight_four_inner ⟨by linarith [ht.1], by linarith [ht.2]⟩, edgeTurnHeight,
        edgeTurnLift_eq_zero (by linarith [ht.2]),
        show 10 + (1 + 17 / 2 * t) = 11 + 17 / 2 * t by ring]
      ring
  · rw [four (f := edgeTurnHeight) (f' := deriv edgeTurnHeight (39 / 2))]
    · rw [d₃]
      norm_num
    · norm_num
      exact contDiff_edgeTurnHeight.differentiable (by simp) _
    · filter_upwards [eventually_gt_nhds (show (9 / 10 : ℝ) < 1 by norm_num)] with t ht
      rw [turnedHeight_four_outer (by linarith),
        show 10 + (1 + 17 / 2 * t) = 11 + 17 / 2 * t by ring]
  · rw [(deriv_turn_five 0).2, sub_zero, d1, dd, deriv_turnRise_inner (by norm_num)]
    norm_num

end DefectTQFT.FRS

end
