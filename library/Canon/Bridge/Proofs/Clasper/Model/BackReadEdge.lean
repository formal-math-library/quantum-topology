/-
Hairpins in the boxes around the bands, read back into the boxes of edges.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackEdge
import Canon.Bridge.Proofs.Clasper.Model.ForthData

/-!
# Hairpins read back into the box of an edge

The map `Clasper.ModelBridge.edgeMap` of the box of an edge followed by the map back
`Clasper.ModelBridge.endRead` moves the points of the plane of a hairpin, near the hairpin, only
along the axis: by `Clasper.ModelBridge.edgeRun`, the identity up to the middle of the arm.

## Main results

* `Clasper.ModelBridge.edgeRun`, `edgeRun_eq_self`, `strictMono_edgeRun`
* `Clasper.ModelBridge.endRead_edgeMap`: the reading of the planes of the hairpins.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent edgeTurn profileQuot profileQuot_mul profileQuot_pos half_le_profile
  profile_eq_of_le)
open Canon.ClaspModel (clamp clamp_props)

variable {x : ℝ}

/-- The reparametrisation of a hairpin along its axis by the maps there and back. -/
def edgeRun (a : ℝ) : ℝ := 10 - armRun (edgeU (-a))

theorem strictMono_edgeRun : StrictMono edgeRun := fun a b h => by
  have := strictMono_armRun (strictMono_edgeU (neg_lt_neg h))
  show 10 - armRun (edgeU (-a)) < 10 - armRun (edgeU (-b))
  linarith

theorem armRun_edgeU (h : -2 ≤ x) : armRun (edgeU x) = 10 + x := by
  have e : edgeU (-2) = 427 / 200 := by rw [edgeU_eq_outer (by norm_num)]; norm_num
  rw [armRun_eq_edgeX (e ▸ strictMono_edgeU.monotone h), edgeX_props.2.1]

theorem edgeRun_eq_self {a : ℝ} (h : a ≤ 2) : edgeRun a = a := by
  rw [edgeRun, armRun_edgeU (by linarith)]
  ring

/-- Over the middle of an edge the scale of the circle is at most `3`. -/
theorem circScale_le_three (h : -13 / 100 ≤ x) (h' : x ≤ 2) : circScale x ≤ 3 := by
  have hq : 3 / 5 ≤ profileQuot (-x) := by
    rcases le_or_gt (-x) (-1) with ha | ha
    · have := profileQuot_mul (-x)
      rw [profile_eq_of_le ha] at this
      rcases eq_or_ne (-x + 3 / 2) 0 with h0 | h0
      · rw [profileQuot, Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
      · rw [mul_eq_right₀ h0] at this
        rw [this]; norm_num
    · have h0 := Real.smoothTransition.nonneg (2 * -x + 2)
      have h1 := Real.smoothTransition.le_one (2 * -x + 2)
      have h2 : 3 / 5 ≤ (1 : ℝ) / (-x + 3 / 2) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      rw [profileQuot, ← mul_one_div (Real.smoothTransition (2 * -x + 2))]
      nlinarith [mul_le_mul_of_nonneg_left h2 h0]
  rw [circScale, (clamp_props (by norm_num) (by norm_num) x).1
    (abs_le.2 ⟨by linarith, by linarith⟩), Real.sqrt_le_left (by norm_num),
    div_le_iff₀ (profileQuot_pos _)]
  linarith

/-- The scale across the band of the own hairpin is at most `3 / 2` of what halves it. -/
theorem ownScale_le (h : x ≤ 0) : ownScale x ≤ 3 / 2 * (1 + tilt x) := by
  have h0 := tilt_nonneg x
  rcases le_or_gt x (-13 / 100) with hx | hx
  · rw [ownScale, mix_eq_left (by norm_num) hx]
    norm_num [breadth]
    linarith
  · rw [ownScale, tilt_eq_one (by linarith)]
    refine mix_le ?_ (by linarith [circScale_le_three hx.le (by linarith : x ≤ 2)])
    rw [tilt_eq_one (by linarith)]
    norm_num [breadth]

/-- Along the outer part of an edge the heights of all arms agree. -/
theorem armRise_edgeU (k : Constituent) (h : -61 / 10 ≤ x) (h' : x ≤ -2) (y : ℝ) :
    armRise k (edgeU x) y = 24 + 2 * x + 3 / 2 * y := by
  have hu := edgeU_eq_outer (x := x) (by linarith)
  by_cases hk : k = .node
  · have hX : nodeX (edgeU x / reach) = 24 + 2 * x := by
      rw [show edgeU x = 417 / 200 + (24 + 2 * x) / 400 by rw [hu]; ring,
        ← reach_mul_nodeU (by linarith : (29 : ℝ) / 20 ≤ 24 + 2 * x),
        mul_div_cancel_left₀ _ reach_pos.ne', nodeX_props.2.1]
    simp only [armRise, armLift, armSlope, hk, if_true, hX]
    ring
  · have hX : endX (edgeU x) = 10 + x := by
      rw [show edgeU x = 419 / 200 + (10 + x) / 200 by rw [hu]; ring,
        ← endU_eq_line (by linarith : (8 : ℝ) / 5 ≤ 10 + x), ← endUExt_eq (by linarith),
        endX_props.2.1]
    have hs : step 1 (8 / 5) (10 + x) = 1 := step_eq_one (by norm_num) (by linarith)
    simp only [armRise, armLift, armSlope, hk, if_false, hX, hs]
    ring

/-- Where nothing is clamped the straightening is undone. -/
theorem halfSolve_halfStages (k : Constituent) {p : V} (h : -61 / 10 ≤ p 0)
    (hw : |halfScale p 1| ≤ 17 / 10)
    (hr : |rawHeight (p 0) (halfScale p 1) (halfScale p 2)| ≤ 3 / 5) :
    halfSolve k (halfStages p) = halfScale p := by
  have hv : clamp (17 / 10) (9 / 5) (halfScale p 1) = halfScale p 1 :=
    (clamp_props (by norm_num) (by norm_num) _).1 hw
  have hh : clamp (3 / 5) (9 / 10) (rawHeight (p 0) (halfScale p 1) (halfScale p 2)) =
      rawHeight (p 0) (halfScale p 1) (halfScale p 2) :=
    (clamp_props (by norm_num) (by norm_num) _).1 hr
  have h0 : halfScale p 0 = p 0 := by simp [halfScale]
  have hs : halfStages p = !₂[edgeU (p 0), halfScale p 1,
      rawHeight (p 0) (halfScale p 1) (halfScale p 2)] := by
    rw [halfStages, halfShear, h0, hv, hh]
  have g0 := (gain_pos (p 0) (halfScale p 1)).ne'
  have key : (1 - tilt (p 0)) * armRise k (edgeU (p 0)) (halfScale p 1 / breadth) =
      (1 - tilt (p 0)) * (24 + 2 * p 0 + 3 / 2 * (halfScale p 1 / breadth)) := by
    rcases le_or_gt (p 0) (-2) with hx | hx
    · rw [armRise_edgeU k h hx]
    · simp [tilt_eq_one hx.le]
  rw [hs]
  ext i
  fin_cases i <;> simp [halfSolve, solveHeight, h0, hv, edgeX_props.2.1]
  rw [key, rawHeight, hv]
  field_simp
  ring

/-- The plane of the own hairpin goes back into that plane, moved along the axis. -/
theorem halfBack_halfStages_flat (k : Constituent) {p : V} (h : -61 / 10 ≤ p 0) (h' : p 0 ≤ 0)
    (hy : |p 1| ≤ 8 / 5) (hz : p 2 = 0) :
    halfBack k (halfStages p) = !₂[armRun (edgeU (p 0)) - 10, p 1, 0] := by
  have hz0 : squeeze 0 = 0 := squeeze_eq_self (by norm_num)
  have hs0 : settle 0 = 0 := settle_eq_self (by norm_num)
  have hsq := (abs_squeeze_lt (p 1)).le
  have hl := tilt_nonneg (p 0)
  have hl' := tilt_le_one (p 0)
  have hW : halfScale p 1 = ownScale (p 0) * squeeze (p 1) / (1 + tilt (p 0)) := by
    simp [halfScale, hz, hz0]
  have hW2 : halfScale p 2 = 0 := by simp [halfScale, hz, hz0]
  have hw : |halfScale p 1| ≤ 17 / 10 := by
    rw [hW, abs_div, abs_mul, abs_of_pos (ownScale_pos _),
      abs_of_pos (by linarith : 0 < 1 + tilt (p 0)), div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul (ownScale_le h') hsq (abs_nonneg _) (by linarith)]
  have hv : clamp (17 / 10) (9 / 5) (halfScale p 1) = halfScale p 1 :=
    (clamp_props (by norm_num) (by norm_num) _).1 hw
  have hr : |rawHeight (p 0) (halfScale p 1) (halfScale p 2)| ≤ 3 / 5 := by
    have e : rawHeight (p 0) (halfScale p 1) (halfScale p 2) =
        -(tilt (p 0) * (bend (edgeU (p 0)) (halfScale p 1) * halfScale p 1)) + (1 - tilt (p 0)) *
          ((24 + 2 * p 0 + 3 / 2 * (halfScale p 1 / breadth)) / 100) := by
      rw [rawHeight, hv, hW2]; ring
    obtain ⟨b1, b2⟩ := abs_le.1 (abs_bend_mul_le (u := edgeU (p 0)) hv)
    obtain ⟨w1, w2⟩ := abs_le.1 hw
    rw [e, abs_le]
    norm_num [breadth]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left b1 hl, mul_le_mul_of_nonneg_left b2 hl,
        mul_nonneg (sub_nonneg.2 hl') (by linarith : 0 ≤ p 0 + 61 / 10)]
  have hc := (circScale_pos (-p 0)).ne'
  have ho := (ownScale_pos (p 0)).ne'
  rw [halfBack, halfSolve_halfStages k h hw hr]
  ext i
  fin_cases i
  · simp [halfSettle, halfUnscale, halfScale]
  · have : ((1 + tilt (p 0)) * halfScale p 1 - tilt (p 0) * halfScale p 2 +
        (1 - tilt (p 0)) * breadth * (halfScale p 2 / circScale (-p 0))) / ownScale (p 0) =
          squeeze (p 1) := by
      rw [hW, hW2]; field_simp; ring
    simp [halfSettle, halfUnscale, show halfScale p 0 = p 0 by simp [halfScale], this,
      settle_squeeze hy]
  · simp [halfSettle, halfUnscale, hW2, hs0]

/-- Near the middle the plane of the other hairpin goes back to itself. -/
theorem halfBack_halfStages_upright (k : Constituent) {p : V} (h : -2 ≤ p 0) (h' : p 0 ≤ 0)
    (hy : p 1 = 0) (hz : |p 2| ≤ 8 / 5) :
    halfBack k (halfStages p) = !₂[p 0, 0, p 2] := by
  have hz0 : squeeze 0 = 0 := squeeze_eq_self (by norm_num)
  have hs0 : settle 0 = 0 := settle_eq_self (by norm_num)
  have hl := tilt_eq_one h
  have hc := circScale_pos (-p 0)
  have hW : halfScale p 1 = circScale (-p 0) * squeeze (p 2) / 2 := by
    simp [halfScale, hy, hz0, hl]; norm_num
  have hW2 : halfScale p 2 = circScale (-p 0) * squeeze (p 2) := by simp [halfScale]
  have hw : |halfScale p 1| ≤ 17 / 10 := by
    rw [hW, abs_div, abs_mul, abs_of_pos hc, abs_two]
    nlinarith [mul_le_mul (circScale_le_three (x := -p 0) (by linarith) (by linarith))
      (abs_squeeze_lt (p 2)).le (abs_nonneg _) (by norm_num)]
  have hv : clamp (17 / 10) (9 / 5) (halfScale p 1) = halfScale p 1 :=
    (clamp_props (by norm_num) (by norm_num) _).1 hw
  have hr : |rawHeight (p 0) (halfScale p 1) (halfScale p 2)| ≤ 3 / 5 := by
    have e : rawHeight (p 0) (halfScale p 1) (halfScale p 2) =
        bend (26 / 5 - edgeU (p 0)) (halfScale p 1) * halfScale p 1 := by
      rw [rawHeight, hv, show halfScale p 2 = 2 * halfScale p 1 by rw [hW, hW2]; ring, gain, hl]
      ring
    rw [e]
    exact (abs_bend_mul_le hv).trans (by norm_num)
  rw [halfBack, halfSolve_halfStages k (by linarith) hw hr]
  ext i
  fin_cases i
  · simp [halfSettle, halfUnscale, halfScale, armRun_edgeU h]
  · simp [halfSettle, halfUnscale, show halfScale p 0 = p 0 by simp [halfScale], hW, hW2, hl]
    ring_nf
    exact hs0
  · simp [halfSettle, halfUnscale, show halfScale p 0 = p 0 by simp [halfScale], hW2, hc.ne',
      settle_squeeze hz]

/-- The planes of the hairpins go there and back along their axes. -/
theorem edgeBack_edgeStages (k₀ k₁ : Constituent) (tw : Bool) (β : Bool) {r : V}
    (h : -2 ≤ r 0) (h' : r 0 ≤ 61 / 10) (hy : |r 1| ≤ 8 / 5) (hz : r 2 = 0) :
    edgeBack k₀ k₁ tw (edgeStages tw (edgeTurn β r)) = edgeTurn β !₂[edgeRun (r 0), r 1, 0] := by
  have key : ∀ p : V, edgeBack k₀ k₁ tw (edgeStages tw p) = if p 0 ≤ 0 then
      halfBack k₀ (halfStages p) else boxFlip tw (halfBack k₁ (halfStages (boxFlip tw p))) := by
    intro p
    by_cases hp : p 0 ≤ 0
    · simp only [edgeStages, hp, if_true, edgeBack, halfStages_zero_iff.2 hp]
    · have h0 : boxFlip tw p 0 < 0 := by simp [boxFlip]; linarith
      have hlt : halfStages (boxFlip tw p) 0 < 13 / 5 :=
        lt_of_le_of_ne (halfStages_zero_iff.2 h0.le) fun e => by
          have e' : halfStages (boxFlip tw p) 0 = edgeU (boxFlip tw p 0) := by
            simp [halfStages, halfShear, halfScale]
          have := strictMono_edgeU h0
          rw [edgeU_eq_middle (x := (0 : ℝ)) (by norm_num)] at this
          linarith
      have hn : ¬ planeFlip tw (halfStages (boxFlip tw p)) 0 ≤ 13 / 5 := by
        simp [planeFlip]; linarith
      simp only [edgeStages, hp, if_false, edgeBack, hn, planeFlip_planeFlip]
  rw [key]
  cases β
  · by_cases hp : (edgeTurn false r) 0 ≤ 0
    · rw [if_pos hp, halfBack_halfStages_flat k₀ (by simp [edgeTurn]; linarith) hp
        (by simpa [edgeTurn] using hy) (by simp [edgeTurn, hz])]
      ext i; fin_cases i <;> simp [edgeTurn, edgeRun]
    · have h0 : r 0 < 0 := by simpa [edgeTurn] using hp
      rw [if_neg hp, halfBack_halfStages_upright k₁ (by simpa [boxFlip, edgeTurn] using h)
        (by simp [boxFlip, edgeTurn]; linarith) (by simp [boxFlip, edgeTurn, hz])
        (by cases tw <;> simpa [boxFlip, edgeTurn, twistSign] using hy)]
      ext i; fin_cases i <;> cases tw <;>
        simp [edgeTurn, boxFlip, twistSign, edgeRun_eq_self (by linarith : r 0 ≤ 2)]
  · by_cases hp : (edgeTurn true r) 0 ≤ 0
    · have h0 : r 0 ≤ 0 := by simpa [edgeTurn] using hp
      rw [if_pos hp, halfBack_halfStages_upright k₀ (by simpa [edgeTurn] using h) hp
        (by simp [edgeTurn, hz]) (by simpa [edgeTurn] using hy)]
      ext i; fin_cases i <;> simp [edgeTurn, edgeRun_eq_self (by linarith : r 0 ≤ 2)]
    · have h0 : 0 < r 0 := by simpa [edgeTurn] using hp
      rw [if_neg hp, halfBack_halfStages_flat k₁ (by simp [boxFlip, edgeTurn]; linarith)
        (by simp [boxFlip, edgeTurn]; linarith)
        (by cases tw <;> simpa [boxFlip, edgeTurn, twistSign] using hy)
        (by simp [boxFlip, edgeTurn, hz])]
      ext i; fin_cases i <;> cases tw <;> simp [edgeTurn, boxFlip, twistSign, edgeRun]

/-- **The planes of the hairpins are read back along their axes**, after the senses of the band. -/
theorem endRead_edgeMap (β : Bool) (k₀ k₁ : Constituent) (s₀ s₁ : Bool) {r : V}
    (h : -2 ≤ r 0) (h' : r 0 ≤ 61 / 10) (hy : |r 1| ≤ 8 / 5) (hz : r 2 = 0) :
    endRead β k₀ k₁ s₀ s₁ (endFlip β (s₀ == s₁) (edgeMap (s₀ == s₁) (edgeTurn β r))) =
      edgeTurn β !₂[edgeRun (r 0), twistSign s₀ * r 1, 0] := by
  have hf : (if β = true then stdFlip (s₀ == s₁) (endFlip β (s₀ == s₁) (edgeMap (s₀ == s₁)
      (edgeTurn β r))) else endFlip β (s₀ == s₁) (edgeMap (s₀ == s₁) (edgeTurn β r))) =
        edgeMap (s₀ == s₁) (edgeTurn β r) := by
    cases β <;> simp [endFlip, stdFlip_stdFlip]
  rw [endRead, hf, edgeMap, ContinuousLinearEquiv.symm_apply_apply,
    edgeBack_edgeStages k₀ k₁ _ β h h' hy hz]
  ext i
  fin_cases i <;> cases β <;> simp [sideTurn, edgeTurn]

end Clasper.ModelBridge
