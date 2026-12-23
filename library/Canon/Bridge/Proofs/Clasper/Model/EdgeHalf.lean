/-
The first half of the map of the box model of an edge into the star chart.
-/
import Canon.Bridge.Proofs.Clasper.Model.End

/-!
# The first half of the box model of an edge in the star chart

In the middle of an edge two hairpins clasp, one in the horizontal plane and one in the vertical
plane of the box.  The map `Clasper.ModelBridge.halfStages` puts both onto the two standard
curves of the clasp, each framed by the radii of its circle: the scales of the two coordinates
turn the profiles of the hairpins into circles, and the height is sheared by
`Clasper.ModelBridge.bend`, the height of the standard curve divided by the coordinate across
the band.  Towards the end of the edge the map becomes that of the arm of a constituent.

## Main results

* `Clasper.ModelBridge.injective_halfStages`, `posDerivAt_halfStages`
* `Clasper.ModelBridge.halfStages_arm`: near the end it is the map of an arm.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (profileQuot profileQuot_pos contDiff_profileQuot)
open Canon.ClaspModel (clamp clamp_props clamp_neg contDiff_clamp exists_hasDerivAt_clamp)

/-- The scale which turns the hairpin that opens towards negative `x` into the circle of radius
`2` about `1`, in the affine coordinate `u = 13 / 5 + 4 x / 15`. -/
def circScale (x : ℝ) : ℝ :=
  √(16 / 15 * (18 / 5 + 4 / 15 * clamp 7 8 x) / profileQuot (-x))

/-- The proportion in which the height of the vertical plane is mixed in. -/
def tilt (x : ℝ) : ℝ := step (-7 / 2) (-2) x

/-- The scale across the band for the hairpin of the first half. -/
def ownScale : ℝ → ℝ := mix (-13 / 100) (-1 / 8) (fun x => breadth * (1 + tilt x)) circScale

/-- The height of the standard curve over `1 + r e^{it}` is `-bend u v * v`. -/
def bend (u v : ℝ) : ℝ :=
  (3 * (8 / 5 + clamp (1 / 2) (53 / 100) (u - 13 / 5)) ^ 2 - clamp (17 / 10) (9 / 5) v ^ 2) /
    (4 * √((8 / 5 + clamp (1 / 2) (53 / 100) (u - 13 / 5)) ^ 2 +
      clamp (17 / 10) (9 / 5) v ^ 2) ^ 3)

/-- The factor of the second coordinate in the height. -/
def gain (x v : ℝ) : ℝ :=
  (1 - tilt x) * (3 / 100 / circScale (-x)) +
    tilt x / 2 * (bend (edgeU x) v + bend (26 / 5 - edgeU x) v)

/-- The scaling of the two coordinates across an edge. -/
def halfScale (p : V) : V :=
  !₂[p 0, (ownScale (p 0) * squeeze (p 1) + tilt (p 0) * circScale (-p 0) * squeeze (p 2)) /
    (1 + tilt (p 0)), circScale (-p 0) * squeeze (p 2)]

/-- The height, before it is squeezed. -/
def rawHeight (x w z : ℝ) : ℝ :=
  gain x (clamp (17 / 10) (9 / 5) w) * (z - tilt x * w) +
    (tilt x * (gain x (clamp (17 / 10) (9 / 5) w) -
      bend (edgeU x) (clamp (17 / 10) (9 / 5) w)) * clamp (17 / 10) (9 / 5) w +
    (1 - tilt x) * (24 + 2 * x + 3 / 2 * (clamp (17 / 10) (9 / 5) w / breadth)) / 100)

/-- The straightening of the height, with the position along and across the band. -/
def halfShear (q : V) : V :=
  !₂[edgeU (q 0), clamp (17 / 10) (9 / 5) (q 1), clamp (3 / 5) (9 / 10)
      (rawHeight (q 0) (q 1) (q 2))]

/-- The first half of the map of an edge, in the coordinates `(u, v, h)`. -/
def halfStages (p : V) : V := halfShear (halfScale p)

theorem circScale_pos (x : ℝ) : 0 < circScale x := by
  have h := abs_lt.1 ((clamp_props (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : (7 : ℝ) < 8) x).2)
  exact Real.sqrt_pos.2 (div_pos (by linarith) (profileQuot_pos _))

theorem contDiff_circScale : ContDiff ℝ ∞ circScale :=
  ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_clamp))).div
    (contDiff_profileQuot.comp contDiff_neg) fun x => (profileQuot_pos _).ne').sqrt fun x => by
      have h := abs_lt.1 ((clamp_props (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : (7 : ℝ) < 8) x).2)
      exact (div_pos (by linarith) (profileQuot_pos _)).ne'

theorem tilt_nonneg (x : ℝ) : 0 ≤ tilt x := step_nonneg

theorem tilt_le_one (x : ℝ) : tilt x ≤ 1 := step_le_one

theorem ownScale_pos (x : ℝ) : 0 < ownScale x := by
  have h1 : 0 < breadth * (1 + tilt x) :=
    mul_pos (by norm_num [breadth]) (by linarith [tilt_nonneg x])
  exact (lt_min h1 (circScale_pos x)).trans_le
    (le_mix (min_le_left _ _) (min_le_right _ _))

theorem bendDenominator_pos (u v : ℝ) :
    0 < (8 / 5 + clamp (1 / 2) (53 / 100) (u - 13 / 5)) ^ 2 + clamp (17 / 10) (9 / 5) v ^ 2 := by
  have h := abs_lt.1 ((clamp_props (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 53 / 100) (u - 13 / 5)).2)
  nlinarith

theorem bend_pos (u v : ℝ) : 0 < bend u v := by
  have h := abs_lt.1 ((clamp_props (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 53 / 100) (u - 13 / 5)).2)
  have h' := abs_lt.1 ((clamp_props (by norm_num : (0 : ℝ) ≤ 17 / 10)
    (by norm_num : (17 / 10 : ℝ) < 9 / 5) v).2)
  exact div_pos (by nlinarith) (by have := Real.sqrt_pos.2 (bendDenominator_pos u v); positivity)

theorem bend_neg (u v : ℝ) : bend u (-v) = bend u v := by simp [bend, clamp_neg]

theorem gain_pos (x v : ℝ) : 0 < gain x v := by
  have h0 := tilt_nonneg x
  have h1 := tilt_le_one x
  have h2 : 0 < 3 / 100 / circScale (-x) := div_pos (by norm_num) (circScale_pos _)
  have h3 : 0 < (bend (edgeU x) v + bend (26 / 5 - edgeU x) v) / 2 := by
    linarith [bend_pos (edgeU x) v, bend_pos (26 / 5 - edgeU x) v]
  rw [gain]
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left _ _ : min (3 / 100 / circScale (-x))
      ((bend (edgeU x) v + bend (26 / 5 - edgeU x) v) / 2) ≤ _) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left (min_le_right (3 / 100 / circScale (-x))
      ((bend (edgeU x) v + bend (26 / 5 - edgeU x) v) / 2)) h0, lt_min h2 h3]

/-- The height of the standard curve is at most `1 / 4`. -/
theorem abs_bend_mul_le {u v : ℝ} (hv : clamp (17 / 10) (9 / 5) v = v) :
    |bend u v * v| ≤ 1 / 4 := by
  have hpos := bendDenominator_pos u v
  rw [bend, hv]
  rw [hv] at hpos
  set X := 8 / 5 + clamp (1 / 2) (53 / 100) (u - 13 / 5)
  have hr := Real.sqrt_pos.2 hpos
  have hsq := Real.sq_sqrt hpos.le
  rw [div_mul_eq_mul_div, abs_div, abs_of_pos (a := 4 * √(X ^ 2 + v ^ 2) ^ 3) (by positivity),
    div_le_iff₀ (by positivity)]
  rw [show 1 / 4 * (4 * √(X ^ 2 + v ^ 2) ^ 3) = √(X ^ 2 + v ^ 2) ^ 3 by ring]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [← pow_mul, show √(X ^ 2 + v ^ 2) ^ (3 * 2) = (√(X ^ 2 + v ^ 2) ^ 2) ^ 3 by ring, hsq]
  linarith [mul_nonneg (sq_nonneg X) (sq_nonneg (X ^ 2 - 3 * v ^ 2)),
    show ((3 * X ^ 2 - v ^ 2) * v) ^ 2 + X ^ 2 * (X ^ 2 - 3 * v ^ 2) ^ 2 = (X ^ 2 + v ^ 2) ^
        3 by ring]

theorem contDiff_bend : ContDiff ℝ ∞ fun x : ℝ × ℝ => bend x.1 x.2 := by
  have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ => 8 / 5 + clamp (1 / 2) (53 / 100) (x.1 - 13 / 5) :=
    contDiff_const.add (contDiff_clamp.comp (contDiff_fst.sub contDiff_const))
  have hv : ContDiff ℝ ∞ fun x : ℝ × ℝ => clamp (17 / 10) (9 / 5) x.2 :=
    contDiff_clamp.comp contDiff_snd
  refine ((contDiff_const.mul (hu.pow 2)).sub (hv.pow 2)).div
    (contDiff_const.mul (((hu.pow 2).add (hv.pow 2)).sqrt
      (fun x => (bendDenominator_pos x.1 x.2).ne') |>.pow 3)) fun x => ?_
  have := Real.sqrt_pos.2 (bendDenominator_pos x.1 x.2)
  positivity

theorem contDiff_gain : ContDiff ℝ ∞ fun x : ℝ × ℝ => gain x.1 x.2 := by
  have hl : ContDiff ℝ ∞ fun x : ℝ × ℝ => tilt x.1 := contDiff_step.comp contDiff_fst
  have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ => edgeU x.1 := contDiff_edgeU.comp contDiff_fst
  have hu' : ContDiff ℝ ∞ fun x : ℝ × ℝ => 26 / 5 - edgeU x.1 := contDiff_const.sub hu
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => 3 / 100 / circScale (-x.1) :=
    contDiff_const.div (contDiff_circScale.comp (contDiff_fst.neg))
      fun x => (circScale_pos (-x.1)).ne'
  have hb : ContDiff ℝ ∞ fun x : ℝ × ℝ => bend (edgeU x.1) x.2 := by
    simpa [Function.comp_def] using contDiff_bend.comp (hu.prodMk contDiff_snd)
  have hb' : ContDiff ℝ ∞ fun x : ℝ × ℝ => bend (26 / 5 - edgeU x.1) x.2 := by
    simpa [Function.comp_def] using contDiff_bend.comp (hu'.prodMk contDiff_snd)
  simp only [gain]
  exact ((contDiff_const.sub hl).mul hc).add ((hl.div_const 2).mul (hb.add hb'))

theorem contDiff_halfScale : ContDiff ℝ ∞ halfScale := by
  have hl : ContDiff ℝ ∞ fun p : V => tilt (p 0) := contDiff_step.comp (contDiff_coord 0)
  have hc : ContDiff ℝ ∞ fun p : V => circScale (-p 0) :=
    contDiff_circScale.comp (contDiff_coord 0).neg
  have hz : ContDiff ℝ ∞ fun p : V => circScale (-p 0) * squeeze (p 2) :=
    hc.mul (contDiff_squeeze.comp (contDiff_coord 2))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [halfScale]
  · simpa using contDiff_coord 0
  · refine ContDiff.div ?_ (contDiff_const.add hl) fun p => ?_
    · have ho : ContDiff ℝ ∞ fun p : V => ownScale (p 0) := by
        simpa [ownScale, tilt, Function.comp_def] using (contDiff_mix
          (contDiff_const.mul (contDiff_const.add contDiff_step)) contDiff_circScale).comp
            (contDiff_coord 0)
      simpa [Function.comp_def] using (ho.mul (contDiff_squeeze.comp (contDiff_coord 1))).add
        ((hl.mul hc).mul (contDiff_squeeze.comp (contDiff_coord 2)))
    · linarith [tilt_nonneg (p 0)]
  · simpa using hz

theorem contDiff_halfShear : ContDiff ℝ ∞ halfShear := by
  have hw : ContDiff ℝ ∞ fun q : V => clamp (17 / 10) (9 / 5) (q 1) :=
    contDiff_clamp.comp (contDiff_coord 1)
  have hl : ContDiff ℝ ∞ fun q : V => tilt (q 0) := contDiff_step.comp (contDiff_coord 0)
  have hu : ContDiff ℝ ∞ fun q : V => edgeU (q 0) := contDiff_edgeU.comp (contDiff_coord 0)
  have hg : ContDiff ℝ ∞ fun q : V => gain (q 0) (clamp (17 / 10) (9 / 5) (q 1)) :=
    contDiff_gain.comp ((contDiff_coord 0).prodMk hw)
  have hr : ContDiff ℝ ∞ fun q : V => rawHeight (q 0) (q 1) (q 2) :=
    (hg.mul ((contDiff_coord 2).sub (hl.mul (contDiff_coord 1)))).add
      (((hl.mul (hg.sub (contDiff_bend.comp (hu.prodMk hw)))).mul hw).add
        (((contDiff_const.sub hl).mul ((contDiff_const.add
            (contDiff_const.mul (contDiff_coord 0))).add
          (contDiff_const.mul (hw.div_const _)))).div_const 100))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [halfShear]
  · simpa using hu
  · simpa using hw
  · simpa [Function.comp_def] using (contDiff_clamp (b := (3 : ℝ) / 5) (B := 9 / 10)).comp hr

theorem contDiff_halfStages : ContDiff ℝ ∞ halfStages :=
  contDiff_halfShear.comp contDiff_halfScale

theorem injective_halfStages : Injective halfStages := by
  have h1 : Injective halfShear := by
    intro p q h
    have h0 := congrArg (fun r : V => r 0) h
    have h1 := congrArg (fun r : V => r 1) h
    have h2 := congrArg (fun r : V => r 2) h
    simp [halfShear] at h0 h1 h2
    have e0 := strictMono_edgeU.injective h0
    have e1 := Canon.ClaspModel.injective_clamp (by norm_num) (by norm_num) h1
    have e2 := Canon.ClaspModel.injective_clamp (by norm_num) (by norm_num) h2
    rw [e0, e1, rawHeight, rawHeight, add_left_inj] at e2
    ext i
    fin_cases i
    · exact e0
    · exact e1
    · exact sub_left_inj.1 (mul_left_cancel₀ (gain_pos _ _).ne' e2)
  refine h1.comp fun p q h => ?_
  have h0 := congrArg (fun r : V => r 0) h
  have h1 := congrArg (fun r : V => r 1) h
  have h2 := congrArg (fun r : V => r 2) h
  simp [halfScale] at h0 h1 h2
  rw [h0] at h1 h2
  have e2 : squeeze (p 2) = squeeze (q 2) := mul_left_cancel₀ (circScale_pos _).ne' h2
  rw [e2, div_left_inj' (by linarith [tilt_nonneg (q 0)]), add_left_inj] at h1
  ext i
  fin_cases i
  · exact h0
  · exact strictMono_squeeze.injective (mul_left_cancel₀ (ownScale_pos _).ne' h1)
  · exact strictMono_squeeze.injective e2

theorem posDerivAt_halfStages (p : V) : PosDerivAt halfStages p := by
  refine PosDerivAt.comp ?_ ?_
  · generalize halfScale p = q
    refine .of_triangular (contDiff_halfShear.differentiable (by simp) q) (Equiv.refl _)
      (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j <;> simp [halfShear] at hij ⊢
    · fin_cases i
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_edgeU (q 0)
        exact ⟨d, hd, by
          simpa [halfShear] using HasDerivAt.comp_const_add (q 0) 0 (by simpa using h)⟩
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp (b := (17 : ℝ) / 10) (B := 9 / 5)
          (by norm_num) (by norm_num) (q 1)
        exact ⟨d, hd, by
          simpa [halfShear] using HasDerivAt.comp_const_add (q 1) 0 (by simpa using h)⟩
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp (b := (3 : ℝ) / 5) (B := 9 / 10)
          (by norm_num) (by norm_num) (rawHeight (q 0) (q 1) (q 2))
        refine ⟨d * gain (q 0) (clamp (17 / 10) (9 / 5) (q 1)), mul_pos hd (gain_pos _ _), ?_⟩
        have hl : HasDerivAt (fun t : ℝ => rawHeight (q 0) (q 1) (q 2 + t))
            (gain (q 0) (clamp (17 / 10) (9 / 5) (q 1))) 0 := by
          simpa [rawHeight] using ((((hasDerivAt_id (0 : ℝ)).const_add (q 2)).sub_const
            (tilt (q 0) * q 1)).const_mul (gain (q 0) (clamp (17 / 10) (9 / 5) (q 1)))).add_const
              (tilt (q 0) * (gain (q 0) (clamp (17 / 10) (9 / 5) (q 1)) -
                bend (edgeU (q 0)) (clamp (17 / 10) (9 / 5) (q 1))) *
                  clamp (17 / 10) (9 / 5) (q 1) + (1 - tilt (q 0)) *
                    (24 + 2 * q 0 + 3 / 2 * (clamp (17 / 10) (9 / 5) (q 1) / breadth)) / 100)
        simpa [halfShear, Function.comp_def] using
          HasDerivAt.comp 0 (by simpa using h) hl
  · refine .of_triangular (contDiff_halfScale.differentiable (by simp) p) (Equiv.swap 1 2)
      (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j <;> simp [halfScale, Equiv.swap_apply_def] at hij ⊢
    · fin_cases i
      · exact ⟨1, one_pos, by simpa [halfScale] using (hasDerivAt_id (0 : ℝ)).const_add (p 0)⟩
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_squeeze (p 1)
        refine ⟨ownScale (p 0) * d / (1 + tilt (p 0)),
          div_pos (mul_pos (ownScale_pos _) hd) (by linarith [tilt_nonneg (p 0)]), ?_⟩
        simpa [halfScale] using (((HasDerivAt.comp_const_add (p 1) 0 (by simpa using h)).const_mul
          (ownScale (p 0))).add_const
            (tilt (p 0) * circScale (-p 0) * squeeze (p 2))).div_const (1 + tilt (p 0))
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_squeeze (p 2)
        exact ⟨circScale (-p 0) * d, mul_pos (circScale_pos _) hd, by
          simpa [halfScale] using (HasDerivAt.comp_const_add (p 2) 0 (by simpa using h)).const_mul
            (circScale (-p 0))⟩

/-- Near the end of the edge the map is that of an arm, with the coordinate `10 + x` along it. -/
theorem halfStages_arm {p : V} (h : p 0 ≤ -7 / 2) (hl : -61 / 10 ≤ p 0) :
    halfStages p = !₂[429 / 200 + p 0 / 200, breadth * squeeze (p 1),
      (24 + 2 * p 0 + 3 / 2 * squeeze (p 1) + 3 * squeeze (p 2)) / 100] := by
  have hb := abs_lt.1 (abs_squeeze_lt (p 1))
  have hc := abs_lt.1 (abs_squeeze_lt (p 2))
  have l0 : tilt (p 0) = 0 := step_eq_zero (by norm_num) h
  have ho : ownScale (p 0) = breadth := by
    simp [ownScale, mix_eq_left (by norm_num : (-13 / 100 : ℝ) < -1 / 8)
        (by linarith : p 0 ≤ -13 / 100),
      l0]
  have hv : clamp (17 / 10) (9 / 5) (breadth * squeeze (p 1)) = breadth * squeeze (p 1) := by
    refine (clamp_props (by norm_num) (by norm_num) _).1 (abs_le.2 ?_)
    norm_num [breadth]
    constructor <;> linarith
  have hbr : breadth ≠ 0 := by norm_num [breadth]
  have hr : rawHeight (p 0) (breadth * squeeze (p 1)) (circScale (-p 0) * squeeze (p 2)) =
      (24 + 2 * p 0 + 3 / 2 * squeeze (p 1) + 3 * squeeze (p 2)) / 100 := by
    have := (circScale_pos (-p 0)).ne'
    simp only [rawHeight, gain, l0, hv]
    field_simp
    ring
  ext i
  fin_cases i <;>
    simp [halfStages, halfShear, halfScale, l0, ho, hv, hr, edgeU_eq_outer
        (by linarith : p 0 ≤ -17 / 10)]
  exact (clamp_props (by norm_num) (by norm_num) _).1 (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The values of the first half lie in the box around the band. -/
theorem halfStages_bounds {p : V} (h : -61 / 10 < p 0) (h' : p 0 < 1 / 10) :
    17 / 10 < halfStages p 0 ∧ halfStages p 0 < 27 / 10 ∧ |halfStages p 1| < 11 / 5 ∧
      |halfStages p 2| < 1 := by
  have h1 := strictMono_edgeU h
  have h2 := strictMono_edgeU h'
  rw [edgeU_eq_outer (x := -61 / 10) (by norm_num)] at h1
  rw [edgeU_eq_middle (x := 1 / 10) (by norm_num)] at h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [halfStages, halfShear, halfScale]
  · linarith
  · linarith
  · exact ((clamp_props (by norm_num) (by norm_num) _).2).trans (by norm_num)
  · exact ((clamp_props (by norm_num) (by norm_num) _).2).trans (by norm_num)

end Clasper.ModelBridge
