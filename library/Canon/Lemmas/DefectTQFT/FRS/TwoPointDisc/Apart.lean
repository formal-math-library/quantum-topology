/-
The curves and squares of the two-point drawing are apart.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Curves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The curves of the two-point drawing are apart

The legs lie over the two poles outside the loop, the arcs on the loop; each is regular and
simple, they are disjoint, and they meet the squares only at their attached ends.

## Main results

* `DefectTQFT.TwoPointDisc.stroke_leg`, `DefectTQFT.TwoPointDisc.stroke_arc`: depth and fibre.
* `DefectTQFT.TwoPointDisc.stroke_injective`: the curves are simple and disjoint.
* `DefectTQFT.TwoPointDisc.stroke_squarePt`: they meet the squares at their ends.
* `DefectTQFT.TwoPointDisc.deriv_stroke_ne_zero`: they are regular.
* `DefectTQFT.TwoPointDisc.stroke_mem`: they lie inside the disc.
-/

open Set Real Filter
open RibbonGraphB (level)
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.TwoPointDisc

variable {L : ℝ}

theorem fin_two_eq (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

theorem fin_four_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

theorem legParam_attach_mem (hL : L ∈ Icc (1 / 25 : ℝ) 1) (b : Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    legParam L (attachParam (legSlope b)) s ∈ Icc (attachParam (legSlope b)) L ∧
      legParam L (attachParam (legSlope b)) s ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := attachParam_mem b
  have h := legParam_mem h0 (by linarith [hL.1]) hs (δ₀ := attachParam (legSlope b)) (L := L)
  exact ⟨h, h0.trans_le h.1, h.2.trans hL.2⟩

/-- The legs lie over the poles in the collar. -/
theorem stroke_leg (hL : L ∈ Icc (1 / 25 : ℝ) 1) (b : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    depth (legPt L b s) = 1 - legParam L (attachParam (legSlope b)) s ∧
      proj (legPt L b s) = (0, if b then 1 else -1) := by
  obtain ⟨-, h⟩ := legParam_attach_mem hL b hs
  refine ⟨depth_radial (Ioc_subset_Icc_self h) (lenSq_cos_sin _), ?_⟩
  cases b
  · exact proj_south (Ioc_subset_Icc_self h)
  · exact proj_north (Ioc_subset_Icc_self h)

/-- The arcs lie on the loop. -/
theorem stroke_arc (b : Bool) (s : ℝ) : depth (arcPt b s) = 1 :=
  (depth_radial ⟨le_rfl, zero_le_one⟩ (lenSq_cos_sin _)).trans (sub_zero 1)

theorem depth_legPt_lt_one (hL : L ∈ Icc (1 / 25 : ℝ) 1) (b : Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : depth (legPt L b s) < 1 := by
  rw [(stroke_leg hL b hs).1]
  linarith [(legParam_attach_mem hL b hs).2.1]

theorem dir_polarPt {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) : dir (polarPt δ t) = (cos t, sin t) :=
  dir_radial (lenSq_cos_sin t) (radiusSq_pos_of_nonneg hδ (sin_sq_mem t))

theorem exists_eq_add_of_cos_sin {θ φ : ℝ} (hc : cos θ = cos φ) (hs : sin θ = sin φ) :
    ∃ n : ℤ, θ = φ + 2 * π * n := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨n, by linarith⟩

/-- The range of the directions of an arc. -/
theorem arcAngle_mem (b : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    arcAngle b s ∈ Icc (arcEnds b).2 (arcEnds b).1 := by
  have h := arcEnds_lt b
  constructor <;> · unfold arcAngle; nlinarith [hs.1, hs.2]

theorem arcAngle_window :
    -(π / 2) < arctan (-(1 / 10)) ∧ arctan (-(1 / 10)) < arctan (1 / 10) ∧
      arctan (1 / 10) < arctan (11 / 10) ∧ arctan (11 / 10) < arctan (13 / 10) ∧
        arctan (13 / 10) < π / 2 :=
  ⟨neg_pi_div_two_lt_arctan _, arctan_strictMono (by norm_num), arctan_strictMono (by norm_num),
    arctan_strictMono (by norm_num), arctan_lt_pi_div_two _⟩

theorem arcPt_injective (b b' : Bool) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : arcPt b s = arcPt b' s') : b = b' ∧ s = s' := by
  have hd := congrArg dir h
  rw [arcPt, arcPt, dir_polarPt le_rfl, dir_polarPt le_rfl, Prod.mk.injEq] at hd
  obtain ⟨n, hn⟩ := exists_eq_add_of_cos_sin hd.1 hd.2
  have h1 := arcAngle_mem b hs
  have h2 := arcAngle_mem b' hs'
  obtain ⟨w0, w1, w2, w3, w4⟩ := arcAngle_window
  have hp := pi_pos
  have hn0 : n = 0 := by
    by_contra hne
    rcases Int.lt_or_lt_of_ne hne with hlt | hlt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      cases b <;> cases b' <;> simp only [arcEnds, Bool.false_eq_true, if_true, if_false, mem_Icc]
        at h1 h2 <;> nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hlt
      cases b <;> cases b' <;> simp only [arcEnds, Bool.false_eq_true, if_true, if_false, mem_Icc]
        at h1 h2 <;> nlinarith
  subst hn0
  simp only [Int.cast_zero, mul_zero, add_zero] at hn
  have hb : b = b' := by
    cases b <;> cases b' <;> first
      | rfl
      | (simp only [arcEnds, Bool.false_eq_true, if_true, if_false, mem_Icc] at h1 h2; nlinarith)
  subst hb
  refine ⟨rfl, mul_left_cancel₀ (sub_ne_zero.2 (arcEnds_lt b).ne) ?_⟩
  simp only [arcAngle] at hn
  linarith

theorem legPt_injective (hL : L ∈ Icc (1 / 25 : ℝ) 1) (b b' : Bool) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : legPt L b s = legPt L b' s') :
    b = b' ∧ s = s' := by
  obtain rfl : b = b' := by
    have e := congrArg proj h
    rw [(stroke_leg hL b hs).2, (stroke_leg hL b' hs').2] at e
    cases b <;> cases b' <;> first | rfl | norm_num at e
  have e := congrArg depth h
  rw [(stroke_leg hL b hs).1, (stroke_leg hL b hs').1, sub_right_inj] at e
  exact ⟨rfl, (strictAnti_legParam (attachParam_mem b).1
    (by linarith [(attachParam_mem b).2, hL.1])).injective e⟩

theorem legPt_ne_arcPt (hL : L ∈ Icc (1 / 25 : ℝ) 1) (b b' : Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (s' : ℝ) : legPt L b s ≠ arcPt b' s' := fun h => by
  have := depth_legPt_lt_one hL b hs
  rw [h, stroke_arc] at this
  exact lt_irrefl _ this

/-- **The curves are simple and disjoint.** -/
theorem stroke_injective (hL : L ∈ Icc (1 / 25 : ℝ) 1) {i i' : Fin 4} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : stroke L i s = stroke L i' s') :
    i = i' ∧ s = s' := by
  rcases fin_four_eq i with rfl | rfl | rfl | rfl <;>
    rcases fin_four_eq i' with rfl | rfl | rfl | rfl <;> simp only [stroke, Matrix.cons_val] at h
  all_goals first
    | exact ⟨rfl, (legPt_injective hL _ _ hs hs' h).2⟩
    | exact ⟨rfl, (arcPt_injective _ _ hs hs' h).2⟩
    | exact absurd (legPt_injective hL _ _ hs hs' h).1 (by decide)
    | exact absurd (arcPt_injective _ _ hs hs' h).1 (by decide)
    | exact absurd h (legPt_ne_arcPt hL _ _ hs _)
    | exact absurd h.symm (legPt_ne_arcPt hL _ _ hs' _)

theorem squarePt_bounds {c : Fin 2} {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    (squarePt c q).1 ∈ Icc (9 / 200 : ℝ) (11 / 200) ∧
      (squarePt c q).2 ∈ Icc (squareHeight c - 1 / 200) (squareHeight c + 1 / 200) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> · simp only [squarePt]; linarith

theorem squarePt_injective {c c' : Fin 2} {q q' : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare)
    (hq' : q' ∈ RibbonGraphB.unitSquare) (h : squarePt c q = squarePt c' q') :
    c = c' ∧ q = q' := by
  obtain rfl : c = c' := by
    have h1 := (squarePt_bounds (c := c) hq).2
    have h2 := (squarePt_bounds (c := c') hq').2
    rw [h] at h1
    rcases fin_two_eq c with rfl | rfl <;> rcases fin_two_eq c' with rfl | rfl <;> first
      | rfl
      | (simp [squareHeight] at h1 h2; linarith [h1.1, h1.2, h2.1, h2.2])
  simp only [squarePt, Prod.mk.injEq] at h
  exact ⟨rfl, Prod.ext (by linarith [h.1]) (by linarith [h.2])⟩

theorem lenSq_squarePt_lt (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    lenSq (squarePt c q) < 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := squarePt_bounds (c := c) hq
  rcases fin_two_eq c with rfl | rfl <;> simp [squareHeight] at h3 h4 <;> unfold lenSq <;> nlinarith

/-- Inside the squares the loop is straight. -/
theorem exists_slope_of_arcPt_eq {b : Bool} {s : ℝ} {c : Fin 2} {q : ℝ × ℝ}
    (hq : q ∈ RibbonGraphB.unitSquare) (h : arcPt b s = squarePt c q) :
    ∃ (φ : ℝ) (n : ℤ), φ ∈ Icc (arctan (20 * (squareHeight c - 1 / 200)))
        (arctan (20 * (squareHeight c + 1 / 200))) ∧
      arcAngle b s = φ + 2 * π * n ∧ squarePt c q = (1 / 20, tan φ / 20) := by
  obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := squarePt_bounds (c := c) hq
  obtain ⟨x, hx⟩ : ∃ x, x = (squarePt c q).1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (squarePt c q).2 := ⟨_, rfl⟩
  rw [← hx] at hx1 hx2
  rw [← hy] at hy1 hy2
  have hx0 : 0 < x := by linarith
  have hsq : squarePt c q = (x, y) := Prod.ext hx.symm hy.symm
  have hr := lenSq_radial (δ := 0) (lenSq_cos_sin (arcAngle b s))
    (radiusSq_pos_of_nonneg le_rfl (sin_sq_mem _)).le
  have hρ : 0 < √(radiusSq 0 (sin (arcAngle b s) ^ 2)) :=
    sqrt_pos.2 (radiusSq_pos_of_nonneg le_rfl (sin_sq_mem _))
  have hX : √(radiusSq 0 (sin (arcAngle b s) ^ 2)) * cos (arcAngle b s) = x :=
    (congrArg Prod.fst h).trans hx.symm
  have hY : √(radiusSq 0 (sin (arcAngle b s) ^ 2)) * sin (arcAngle b s) = y :=
    (congrArg Prod.snd h).trans hy.symm
  have ht : (y / x) ^ 2 ≤ 3 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    rcases fin_two_eq c with rfl | rfl <;> simp [squareHeight] at hy1 hy2 <;> nlinarith
  have hcos : 0 < cos (arcAngle b s) := pos_of_mul_pos_right (hX ▸ hx0) hρ.le
  have htan : tan (arcAngle b s) = y / x := by
    rw [tan_eq_sin_div_cos, ← hX, ← hY, mul_div_mul_left _ _ hρ.ne']
  obtain ⟨n, hn⟩ : ∃ n : ℤ, arcAngle b s = arctan (y / x) + 2 * π * n := by
    refine exists_eq_add_of_cos_sin ?_ ?_
    · rw [cos_arctan, ← htan, ← inv_sqrt_one_add_tan_sq hcos, one_div]
    · rw [sin_arctan, ← htan, ← tan_div_sqrt_one_add_tan_sq hcos]
  have hp : arcPt b s = polarPt 0 (arctan (y / x)) := by
    rw [arcPt, hn, polarPt, polarPt, mul_comm (2 * π) (n : ℝ), cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi]
  rw [h, hsq, loopPt_arctan ht, Prod.mk.injEq] at hp
  refine ⟨arctan (y / x), n, ⟨arctan_strictMono.monotone ?_, arctan_strictMono.monotone ?_⟩, hn,
    by rw [hsq, tan_arctan, Prod.mk.injEq]; exact hp⟩
  · rw [show y / x = 20 * y by rw [hp.1]; ring]
    linarith
  · rw [show y / x = 20 * y by rw [hp.1]; ring]
    linarith

/-- An arc meets the squares at its ends only. -/
theorem arcPt_squarePt {b : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {c : Fin 2} {q : ℝ × ℝ}
    (hq : q ∈ RibbonGraphB.unitSquare) (h : arcPt b s = squarePt c q) :
    ∃ e : Bool, s = level e ∧ q.2 = level (!e) ∧
      c = (if b = e then 1 else 0) := by
  obtain ⟨φ, n, hφ, hn, hq'⟩ := exists_slope_of_arcPt_eq hq h
  have h1 := arcAngle_mem b hs
  obtain ⟨w0, w1, w2, w3, w4⟩ := arcAngle_window
  have hp := pi_pos
  rw [show arcAngle b s = φ + 2 * π * n from hn] at h1
  have hφ' : φ ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨(neg_pi_div_two_lt_arctan _).trans_le hφ.1, hφ.2.trans_lt (arctan_lt_pi_div_two _)⟩
  have hns : (n = 0 ∨ n = -1) ∧ (b = true → n = 0) := by
    have hlo : -2 < (n : ℝ) := by
      cases b <;> simp only [arcEnds, Bool.false_eq_true, if_true, if_false, mem_Icc] at h1 <;>
        by_contra hc <;> push Not at hc <;> nlinarith [hφ'.1, hφ'.2]
    have hhi : (n : ℝ) < 1 := by
      cases b <;> simp only [arcEnds, Bool.false_eq_true, if_true, if_false, mem_Icc] at h1 <;>
        by_contra hc <;> push Not at hc <;> nlinarith [hφ'.1, hφ'.2]
    have hlo' : (-2 : ℤ) < n := by exact_mod_cast hlo
    have hhi' : n < (1 : ℤ) := by exact_mod_cast hhi
    refine ⟨by omega, fun hb => ?_⟩
    subst hb
    by_contra hc
    obtain rfl : n = -1 := by omega
    simp only [arcEnds, if_true, mem_Icc, Int.cast_neg, Int.cast_one] at h1
    linarith [hφ'.2]
  have hy : (squarePt c q).2 = tan φ / 20 := by rw [hq']
  simp only [squarePt] at hy
  -- the four ends
  have fin : ∀ (e : Bool) (t : ℝ), φ = arctan t → arcAngle b s = arcAngle b (level e) →
      t / 20 = squareHeight c + (1 - 2 * level (!e)) / 200 →
      c = (if b = e then 1 else 0) →
      ∃ e : Bool, s = level e ∧ q.2 = level (!e) ∧ c = (if b = e then 1 else 0) := by
    intro e t ht hs' ht' hc
    refine ⟨e, mul_left_cancel₀ (sub_ne_zero.2 (arcEnds_lt b).ne) ?_, ?_, hc⟩
    · simp only [arcAngle] at hs'
      linarith
    · rw [ht, tan_arctan, ht'] at hy
      linarith
  cases b
  · obtain ⟨hn0 | hn0, -⟩ := hns <;> subst hn0 <;>
      simp only [arcEnds, Bool.false_eq_true, if_false, mem_Icc, Int.cast_zero, Int.cast_neg,
        Int.cast_one, mul_zero, add_zero] at h1 hn <;> rcases fin_two_eq c with rfl | rfl <;>
      norm_num [squareHeight] at hφ
    · linarith [hφ.1, hφ.2]
    · have e : φ = arctan (-(1 / 10)) :=
        le_antisymm h1.2 ((arctan_neg _).trans_le hφ.1)
      refine fin false _ e ?_ (by norm_num [level, squareHeight]) (by simp)
      rw [hn, e]
      simp [level, arcAngle_zero, arcEnds]
    · have e : φ = arctan (13 / 10) := le_antisymm hφ.2 (by linarith [h1.1])
      refine fin true _ e ?_ (by norm_num [level, squareHeight]) (by simp)
      rw [hn, e]
      simp [level, arcAngle_one, arcEnds]
      ring
    · linarith [hφ.1, hφ.2]
  · obtain rfl := hns.2 rfl
    simp only [arcEnds, if_true, mem_Icc, Int.cast_zero, mul_zero, add_zero] at h1 hn
    rcases fin_two_eq c with rfl | rfl <;> norm_num [squareHeight] at hφ
    · have e : φ = arctan (11 / 10) := le_antisymm h1.2 hφ.1
      refine fin false _ e ?_ (by norm_num [level, squareHeight]) (by simp)
      rw [hn, e]
      simp [level, arcAngle_zero, arcEnds]
    · have e : φ = arctan (1 / 10) := le_antisymm hφ.2 h1.1
      refine fin true _ e ?_ (by norm_num [level, squareHeight]) (by simp)
      rw [hn, e]
      simp [level, arcAngle_one, arcEnds]

/-- The height of the lower leg stays below `1/50`. -/
theorem legHeight_south_lt {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    legHeight southAngle δ < 1 / 50 := by
  obtain ⟨δt, ht, -, -, hup, hdown, -, hmax⟩ := exists_turn
  have hd : DifferentiableOn ℝ (legHeight southAngle) (Icc 0 1) := fun x hx =>
    ((contDiffAt_legHeight contDiff_southAngle hx).differentiableAt
      (by simp)).differentiableWithinAt
  refine lt_of_le_of_lt ?_ hmax
  rcases le_total δ δt with h | h
  · exact (monotoneOn_of_deriv_nonneg (convex_Icc 0 δt)
      (hd.continuousOn.mono (Icc_subset_Icc_right (by linarith [ht.2])))
      (hd.mono (interior_subset.trans (Icc_subset_Icc_right (by linarith [ht.2]))))
      (fun x hx => (hup x (by rw [interior_Icc] at hx; exact ⟨hx.1.le, hx.2⟩)).le))
      ⟨hδ.1, h⟩ ⟨ht.1.le.trans' (by norm_num), le_rfl⟩ h
  · exact (antitoneOn_of_deriv_nonpos (convex_Icc δt 1)
      (hd.continuousOn.mono (Icc_subset_Icc_left (by linarith [ht.1])))
      (hd.mono (interior_subset.trans (Icc_subset_Icc_left (by linarith [ht.1]))))
      (fun x hx => (hdown x (by rw [interior_Icc] at hx; exact ⟨hx.1, hx.2.le⟩)).le))
      ⟨le_rfl, by linarith [ht.2]⟩ ⟨h, hδ.2⟩ h

/-- The straight part of a leg is beyond its square. -/
theorem lt_fst_of_straight (b : Bool) {δ : ℝ} (h : attachParam (legSlope b) < δ) :
    21 / 400 < √((δ + (1 - δ) * ((1 + legSlope b ^ 2) / 400)) / (1 + legSlope b ^ 2)) := by
  refine (attachParam_spec b).ge.trans_lt (sqrt_lt_sqrt ?_ ?_)
  · have := (attachParam_mem b).1
    have := (attachParam_mem b).2
    exact div_nonneg (by nlinarith) (by positivity)
  · refine div_lt_div_of_pos_right ?_ (by positivity)
    have := legSlope_sq_le b
    nlinarith

/-- A leg meets a square at its end only. -/
theorem legPt_squarePt (hL : L ∈ Icc (1 / 25 : ℝ) 1) {b : Bool} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {c : Fin 2} {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare)
    (h : legPt L b s = squarePt c q) :
    s = 1 ∧ q.2 = 0 ∧ c = (if b then 0 else 1) := by
  obtain ⟨hδ, hδ'⟩ := legParam_attach_mem hL b hs
  obtain ⟨h0, h1⟩ := attachParam_mem b
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = legParam L (attachParam (legSlope b)) s := ⟨_, rfl⟩
  rw [← hδe] at hδ hδ'
  have hx := (squarePt_bounds (c := c) hq).1
  have hy := (squarePt_bounds (c := c) hq).2
  have hp : squarePt c q = polarPt δ (legAngle b δ) := by rw [hδe, ← h]; rfl
  rcases hδ.1.eq_or_lt with he | he
  · -- the attaching end
    have hsL : attachParam (legSlope b) < L := by linarith [hL.1]
    have hs1 : s = 1 := (strictAnti_legParam h0 hsL).injective
      ((hδe.symm.trans he.symm).trans (legParam_one (by linarith [hL.1]) h0).symm)
    subst hs1
    rw [legPt_one (by linarith [hL.1])] at h
    have h' := congrArg Prod.snd h
    simp only [squarePt] at h'
    cases b <;> rcases fin_two_eq c with rfl | rfl <;> simp [legSlope, squareHeight] at h' ⊢ <;>
      linarith [hq.2.1, hq.2.2]
  exfalso
  rcases le_or_gt δ (1 / 500) with hsm | hbig
  · -- the straight part
    rw [legAngle_of_le b hsm, polarPt_arctan _ (legSlope_sq_le b)] at hp
    have hgt := lt_fst_of_straight b he
    have hup : √((δ + (1 - δ) * ((1 + legSlope b ^ 2) / 400)) / (1 + legSlope b ^ 2)) <
        11 / 100 := by
      rw [sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
      cases b <;> norm_num [legSlope] <;> linarith [hδ'.1]
    rw [hp] at hy
    simp only [Prod.smul_mk, smul_eq_mul, mem_Icc] at hy
    obtain ⟨w, hw⟩ : ∃ w, w = √((δ + (1 - δ) * ((1 + legSlope b ^ 2) / 400)) /
        (1 + legSlope b ^ 2)) := ⟨_, rfl⟩
    rw [← hw] at hy hgt hup
    cases b <;> rcases fin_two_eq c with rfl | rfl <;> simp [legSlope, squareHeight] at hy <;>
        linarith [hy.1, hy.2]
  · -- beyond it
    have hR := radiusSq_pos_of_nonneg hδ'.1.le (sin_sq_mem (legAngle b δ))
    have hδ1 : δ ≤ 1 := hδ'.2
    cases b
    · -- the lower leg
      rcases fin_two_eq c with rfl | rfl
      · have := legHeight_south_lt ⟨hδ'.1.le, hδ'.2⟩
        rw [show legHeight southAngle δ = (squarePt 0 q).2 from (congrArg Prod.snd hp).symm] at this
        norm_num [squareHeight] at hy
        linarith [hy.1, hy.2]
      · have hlen : lenSq (squarePt 1 q) = radiusSq δ (sinSq (squarePt 1 q)) := by
          rw [hp, polarPt, lenSq_radial (lenSq_cos_sin _) hR.le,
            sinSq_radial (lenSq_cos_sin _) hR]
        norm_num [squareHeight] at hy
        obtain ⟨hy1, hy2⟩ := hy
        have hpos : 0 < lenSq (squarePt 1 q) := by
          unfold lenSq
          nlinarith [hx.1]
        have hu : sinSq (squarePt 1 q) ≤ 3 / 4 := by
          rw [sinSq, div_le_iff₀ hpos, lenSq]
          nlinarith [hx.1]
        have hu0 := (sinSq_mem (squarePt 1 q)).1
        rw [radiusSq, loopSq_of_le hu] at hlen
        have h2 : (1 / 20 : ℝ) ^ 2 ≤ (1 / 20) ^ 2 / (1 - sinSq (squarePt 1 q)) :=
          le_div_self (by positivity) (by linarith) (by linarith)
        have h3 : lenSq (squarePt 1 q) ≤ (11 / 200) ^ 2 + (1 / 200) ^ 2 := by
          unfold lenSq
          nlinarith [hx.1, hx.2]
        nlinarith
    · -- the upper leg
      have hang := northAngle_mem δ
      have hsin : sin alpha ≤ sin (northAngle δ) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [alpha_pos, pi_pos]) hang.2 hang.1
      have hsa : sin alpha ^ 2 = 676 / 1117 := by
        rw [alpha, sin_arctan, div_pow, sq_sqrt (by positivity)]
        norm_num
      have hsapos : 0 ≤ sin alpha :=
        sin_nonneg_of_nonneg_of_le_pi alpha_pos.le (by linarith [alpha_lt, pi_pos])
      obtain ⟨u, hu⟩ : ∃ u, u = sin (northAngle δ) ^ 2 := ⟨_, rfl⟩
      have hu1 : 676 / 1117 ≤ u := by
        rw [hu, ← hsa]
        exact pow_le_pow_left₀ hsapos hsin 2
      have hum : u ∈ Icc (0 : ℝ) 1 := hu ▸ sin_sq_mem _
      have hG : 676 / 176400 ≤ u * loopSq u := by
        refine le_trans ?_ (strictMonoOn_mul_loopSq.monotoneOn
          ⟨by norm_num, by norm_num⟩ hum hu1)
        rw [loopSq_of_le (by norm_num)]
        norm_num
      have hy2 : (squarePt c q).2 = √(radiusSq δ u) * sin (northAngle δ) := by
        rw [hp, hu]
        rfl
      have hsq : (squarePt c q).2 ^ 2 = u * δ + (1 - δ) * (u * loopSq u) := by
        rw [hy2, mul_pow, sq_sqrt (radiusSq_pos_of_nonneg hδ'.1.le hum).le, ← hu, radiusSq]
        ring
      have hylo : (squarePt c q).2 ≤ 13 / 200 ∧ -(1 / 200) ≤ (squarePt c q).2 := by
        rcases fin_two_eq c with rfl | rfl <;> norm_num [squareHeight] at hy ⊢ <;>
          constructor <;> linarith [hy.1, hy.2]
      nlinarith

/-- The squares at which the curves end. -/
def endSquare : Fin 4 → Fin 2 := ![0, 1, 1, 0]

/-- The squares at which the arcs start. -/
def startSquare : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- **The curves meet the squares at their ends only.** -/
theorem stroke_squarePt (hL : L ∈ Icc (1 / 25 : ℝ) 1) {i : Fin 4} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {c : Fin 2} {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare)
    (h : stroke L i s = squarePt c q) :
    (s = 1 ∧ q.2 = 0 ∧ c = endSquare i) ∨
      (2 ≤ i ∧ s = 0 ∧ q.2 = 1 ∧ c = startSquare i) := by
  rcases fin_four_eq i with rfl | rfl | rfl | rfl <;> simp only [stroke, Matrix.cons_val] at h
  · obtain ⟨h1, h2, h3⟩ := legPt_squarePt hL hs hq h
    exact Or.inl ⟨h1, h2, by simpa [endSquare] using h3⟩
  · obtain ⟨h1, h2, h3⟩ := legPt_squarePt hL hs hq h
    exact Or.inl ⟨h1, h2, by simpa [endSquare] using h3⟩
  all_goals
    obtain ⟨e, h1, h2, h3⟩ := arcPt_squarePt hs hq h
    cases e <;> simp [level, startSquare, endSquare] at h1 h2 h3 ⊢ <;> simp [h1, h2, h3]

theorem deriv_legPt_ne_zero (hL : L ∈ Icc (1 / 25 : ℝ) 1) (b : Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : deriv (legPt L b) s ≠ 0 := fun h => by
  have hL0 : 0 < L := by linarith [hL.1]
  have hd : HasDerivAt (legPt L b) 0 s :=
    h ▸ ((contDiff_legPt hL0 b).differentiable (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun u => depth (legPt L b u)) 0 s := by
    simpa [Function.comp_def] using
      ((contDiff_depth.differentiable (by simp)) (legPt L b s)).hasFDerivAt.comp_hasDerivAt s hd
  have h2 : HasDerivWithinAt (fun u => depth (legPt L b u))
      (-(legParam L (attachParam (legSlope b)) s * log (attachParam (legSlope b) / L)))
      (Icc 0 1) s :=
    ((hasDerivAt_legParam L _ s).const_sub 1).hasDerivWithinAt.congr
      (fun u hu => (stroke_leg hL b hu).1) (stroke_leg hL b hs).1
  have := (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ h1.hasDerivWithinAt h2
  linarith [legParam_deriv_neg (attachParam_mem b).1
    (by linarith [(attachParam_mem b).2, hL.1] : attachParam (legSlope b) < L) s]

theorem deriv_arcPt_ne_zero (b : Bool) (s : ℝ) : deriv (arcPt b) s ≠ 0 := fun h => by
  have hd : HasDerivAt (arcPt b) 0 s :=
    h ▸ ((contDiff_arcPt b).differentiable (by simp) s).hasDerivAt
  have hpos : 0 < lenSq (arcPt b s) := by
    rw [arcPt, polarPt, lenSq_radial (lenSq_cos_sin _)
      (radiusSq_pos_of_nonneg le_rfl (sin_sq_mem _)).le]
    exact radiusSq_pos_of_nonneg le_rfl (sin_sq_mem _)
  have h1 : HasDerivAt (fun u => dir (arcPt b u)) 0 s := by
    simpa [Function.comp_def] using ((contDiffAt_dir hpos).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s hd
  have h2 : HasDerivAt (fun u => dir (arcPt b u))
      (-sin (arcAngle b s) * ((arcEnds b).2 - (arcEnds b).1),
        cos (arcAngle b s) * ((arcEnds b).2 - (arcEnds b).1)) s := by
    rw [show (fun u => dir (arcPt b u)) = fun u => (cos (arcAngle b u), sin (arcAngle b u)) from
      funext fun u => dir_polarPt le_rfl _]
    exact ((hasDerivAt_cos _).comp s (hasDerivAt_arcAngle b s)).prodMk
      ((hasDerivAt_sin _).comp s (hasDerivAt_arcAngle b s))
  have e := h1.unique h2
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at e
  have hne : (arcEnds b).2 - (arcEnds b).1 ≠ 0 := sub_ne_zero.2 (arcEnds_lt b).ne
  have hs0 := (mul_eq_zero.1 e.1.symm).resolve_right hne
  have hc0 := (mul_eq_zero.1 e.2.symm).resolve_right hne
  have := sin_sq_add_cos_sq (arcAngle b s)
  rw [neg_eq_zero.1 hs0, hc0] at this
  norm_num at this

/-- **The curves are regular.** -/
theorem deriv_stroke_ne_zero (hL : L ∈ Icc (1 / 25 : ℝ) 1) (i : Fin 4) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : deriv (stroke L i) s ≠ 0 := by
  rcases fin_four_eq i with rfl | rfl | rfl | rfl
  exacts [deriv_legPt_ne_zero hL true hs, deriv_legPt_ne_zero hL false hs,
    deriv_arcPt_ne_zero true s, deriv_arcPt_ne_zero false s]

theorem lenSq_arcPt_lt (b : Bool) (s : ℝ) : lenSq (arcPt b s) < 1 := by
  rw [arcPt, polarPt, lenSq_radial (lenSq_cos_sin _)
    (radiusSq_pos_of_nonneg le_rfl (sin_sq_mem _)).le, radiusSq]
  linarith [loopSq_le (sin_sq_mem (arcAngle b s)).2]

theorem lenSq_legPt (hL : L ∈ Icc (1 / 25 : ℝ) 1) (b : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    lenSq (legPt L b s) ≤ 1 ∧ (L < 1 ∨ s ≠ 0 → lenSq (legPt L b s) < 1) := by
  obtain ⟨hδ, hδ'⟩ := legParam_attach_mem hL b hs
  rw [legPt, polarPt, lenSq_radial (lenSq_cos_sin _)
    (radiusSq_pos_of_nonneg hδ'.1.le (sin_sq_mem _)).le, radiusSq]
  set δ := legParam L (attachParam (legSlope b)) s with hd
  have hl := loopSq_le (sin_sq_mem (legAngle b δ)).2
  refine ⟨by nlinarith [hδ'.2], fun h => ?_⟩
  have hlt : δ < 1 := by
    rcases h with h | h
    · exact hδ.2.trans_lt h
    · refine lt_of_lt_of_le ?_ hL.2
      exact (strictAnti_legParam (attachParam_mem b).1
        (by linarith [(attachParam_mem b).2, hL.1]) (hs.1.lt_of_ne' h)).trans_eq (legParam_zero _ _)
  nlinarith

/-- **The curves lie inside the disc**, the legs from the circle only at their starts. -/
theorem stroke_mem (hL : L ∈ Icc (1 / 25 : ℝ) 1) (i : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    lenSq (stroke L i s) ≤ 1 ∧ (L < 1 ∨ s ≠ 0 ∨ 2 ≤ i → lenSq (stroke L i s) < 1) := by
  rcases fin_four_eq i with rfl | rfl | rfl | rfl <;> simp only [stroke, Matrix.cons_val]
  · exact ⟨(lenSq_legPt hL true hs).1, fun h => (lenSq_legPt hL true hs).2 (by simpa using h)⟩
  · exact ⟨(lenSq_legPt hL false hs).1, fun h => (lenSq_legPt hL false hs).2 (by simpa using h)⟩
  · exact ⟨(lenSq_arcPt_lt true s).le, fun _ => lenSq_arcPt_lt true s⟩
  · exact ⟨(lenSq_arcPt_lt false s).le, fun _ => lenSq_arcPt_lt false s⟩

end DefectTQFT.TwoPointDisc

end
