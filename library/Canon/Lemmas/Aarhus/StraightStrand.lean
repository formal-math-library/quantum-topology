/-
The straight strand is a Morse string link whose closure is the unknot.
-/
import Canon.Aarhus.Integral
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Tangle.Isotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The straight strand and its closure

The straight strand is continued to a planar curve that is star-shaped about `(-5, 0, 1 / 2)`:
the round circle of radius `5.5` there, flattened to the line `x = 1 / 2` next to the box. Such a
curve is isotopic to the round circle, hence to the hump.

## Main results

* `Aarhus.straightStrand_isMorse`: the straight strand is Morse.
* `Aarhus.straightStrand_closesTo`: it closes to the hump.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Aarhus

namespace StraightClosure

/-- A cutoff that is `1` for cosines at least `19 / 20` and `0` for those at most `4 / 5`. -/
def cutoff (c : ℝ) : ℝ := Real.smoothTransition ((c - 4 / 5) / (3 / 20))

/-- The distance from the centre: `5.5 / cos t` next to the box, `5.5` away from it. -/
def radius (t : ℝ) : ℝ := 11 / 2 / (1 + cutoff (Real.cos t) * (Real.cos t - 1))

/-- The distance from the centre in the family joining the unit circle to the closed curve. -/
def blendRadius (u t : ℝ) : ℝ := 1 + Real.smoothTransition u * (radius t - 1)

/-- The planar curves joining the unit circle to the closed curve. -/
def curve (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-5 * Real.smoothTransition u + blendRadius u t * Real.cos t, 0,
    Real.smoothTransition u / 2 - blendRadius u t * Real.sin t]

/-- The denominator of the radius is positive and at most one. -/
theorem denominator_mem_Ioc (c : ℝ) (hc : c ≤ 1) : 1 + cutoff c * (c - 1) ∈ Ioc (0 : ℝ) 1 := by
  have h0 : 0 ≤ cutoff c := Real.smoothTransition.nonneg _
  have h1 : cutoff c ≤ 1 := Real.smoothTransition.le_one _
  refine ⟨?_, by nlinarith⟩
  rcases le_or_gt c (4 / 5) with h | h
  · rw [cutoff, Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · nlinarith

/-- The radius is at least `5.5`. -/
theorem le_radius (t : ℝ) : 11 / 2 ≤ radius t := by
  obtain ⟨h, h'⟩ := denominator_mem_Ioc _ (Real.cos_le_one t)
  rw [radius, le_div_iff₀ h]
  linarith

/-- The radius of the family is at least one. -/
theorem one_le_blendRadius (u t : ℝ) : 1 ≤ blendRadius u t := by
  have h1 : 0 ≤ Real.smoothTransition u * (radius t - 1) :=
    mul_nonneg (Real.smoothTransition.nonneg u) (by linarith [le_radius t])
  rw [blendRadius]
  linarith

/-- Next to the box the radius times the cosine is `5.5`. -/
theorem radius_mul_cos {t : ℝ} (ht : 19 / 20 ≤ Real.cos t) : radius t * Real.cos t = 11 / 2 := by
  rw [radius, cutoff, Real.smoothTransition.one_of_one_le (by linarith)]
  field_simp
  ring_nf
  field_simp

/-- The radius is smooth. -/
theorem contDiff_radius : ContDiff ℝ ∞ radius := by
  unfold radius cutoff
  refine contDiff_const.div ?_ fun t => (denominator_mem_Ioc _ (Real.cos_le_one t)).1.ne'
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((Real.contDiff_cos.sub contDiff_const).div_const _)).mul
      (Real.contDiff_cos.sub contDiff_const))

/-- The family is smooth in both variables. -/
theorem contDiff_curve : ContDiff ℝ ∞ fun p : ℝ × ℝ => curve p.1 p.2 := by
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hR : ContDiff ℝ ∞ fun p : ℝ × ℝ => blendRadius p.1 p.2 :=
    contDiff_const.add (hw.mul ((contDiff_radius.comp contDiff_snd).sub contDiff_const))
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact (contDiff_const.mul hw).add (hR.mul (Real.contDiff_cos.comp contDiff_snd))
  · exact contDiff_const
  · exact (hw.div_const _).sub (hR.mul (Real.contDiff_sin.comp contDiff_snd))

/-- The radius of the family is smooth along a curve of the family. -/
theorem differentiable_blendRadius (u : ℝ) : Differentiable ℝ (blendRadius u) :=
  ((contDiff_radius.differentiable (by simp)).sub_const 1).const_mul _ |>.const_add 1

/-- Each curve of the family is smooth. -/
theorem contDiff_curve_right (u : ℝ) : ContDiff ℝ ∞ (curve u) :=
  contDiff_curve.comp (contDiff_const.prodMk contDiff_id)

/-- Each curve of the family has period `2π`. -/
theorem periodic_curve (u : ℝ) : Function.Periodic (curve u) (2 * Real.pi) := by
  intro t
  simp only [curve, blendRadius, radius, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of a curve of the family vanishes nowhere. -/
theorem deriv_curve_ne_zero (u t : ℝ) : deriv (curve u) t ≠ 0 := by
  have hR := (differentiable_blendRadius u t).hasDerivAt
  have h : HasDerivAt (curve u)
      (!₂[deriv (blendRadius u) t * Real.cos t + blendRadius u t * -Real.sin t, 0,
        -(deriv (blendRadius u) t * Real.sin t + blendRadius u t * Real.cos t)] :
        EuclideanSpace ℝ (Fin 3)) t := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact (hR.mul (Real.hasDerivAt_cos t)).const_add _
    · exact hasDerivAt_const _ _
    · exact (hR.mul (Real.hasDerivAt_sin t)).const_sub _
  rw [h.deriv]
  intro h0
  have e0 : deriv (blendRadius u) t * Real.cos t + blendRadius u t * -Real.sin t = 0 :=
    congrFun (congrArg WithLp.ofLp h0) 0
  have e2 : -(deriv (blendRadius u) t * Real.sin t + blendRadius u t * Real.cos t) = 0 :=
    congrFun (congrArg WithLp.ofLp h0) 2
  have : blendRadius u t * (Real.sin t ^ 2 + Real.cos t ^ 2) = 0 := by
    linear_combination -Real.sin t * e0 - Real.cos t * e2
  rw [Real.sin_sq_add_cos_sq, mul_one] at this
  linarith [one_le_blendRadius u t]

/-- The curves of the family have no double points. -/
theorem curve_injective {u s t : ℝ} (h : curve u s = curve u t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : -5 * Real.smoothTransition u + blendRadius u s * Real.cos s =
      -5 * Real.smoothTransition u + blendRadius u t * Real.cos t :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.smoothTransition u / 2 - blendRadius u s * Real.sin s =
      Real.smoothTransition u / 2 - blendRadius u t * Real.sin t :=
    congrFun (congrArg WithLp.ofLp h) 2
  have hc : blendRadius u s * Real.cos s = blendRadius u t * Real.cos t := by linarith
  have hs : blendRadius u s * Real.sin s = blendRadius u t * Real.sin t := by linarith
  have hR : blendRadius u s = blendRadius u t := by
    refine (pow_left_inj₀ (by linarith [one_le_blendRadius u s])
      (by linarith [one_le_blendRadius u t]) two_ne_zero).1 ?_
    linear_combination
      (blendRadius u s * Real.cos s + blendRadius u t * Real.cos t) * hc +
        (blendRadius u s * Real.sin s + blendRadius u t * Real.sin t) * hs -
        blendRadius u s ^ 2 * Real.sin_sq_add_cos_sq s +
        blendRadius u t ^ 2 * Real.sin_sq_add_cos_sq t
  have hne : blendRadius u t ≠ 0 := by linarith [one_le_blendRadius u t]
  rw [hR] at hc hs
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hne hc)
    (mul_left_cancel₀ hne hs)

/-- The knots of the family. -/
def knot (u : ℝ) : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => curve u) (fun _ => contDiff_curve_right u)
    (fun _ => periodic_curve u) (fun _ => deriv_curve_ne_zero u)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, curve_injective h⟩)

/-- The hump is isotopic to the closed curve. -/
theorem hump_isotopicB_knot : Kontsevich.hump.IsotopicB (knot 1) := by
  have hrot : Knot.unknot.mapEquiv (Knot.rotX (-(Real.pi / 2))) = knot 0 := by
    refine Knot.Link.ext fun i t => ?_
    change Knot.rotX (-(Real.pi / 2)) (Knot.unknotCurve t) = curve 0 t
    ext j
    fin_cases j <;> simp [Knot.unknotCurve, curve, blendRadius]
  have hfam : (knot 0).IsotopicB (knot 1) := by
    refine ⟨knot, fun i => ?_, rfl, rfl⟩
    have h := contDiff_curve.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  have h := Knot.unknot.isotopic_mapEquiv_rotX (-(Real.pi / 2))
  rw [hrot] at h
  exact Kontsevich.Invariance.unknot_isotopic_hump.symm.trans (h.trans hfam)

/-- At the end of the family the curve is the closed curve of the radius. -/
theorem curve_one (t : ℝ) :
    curve 1 t = !₂[-5 + radius t * Real.cos t, 0, 1 / 2 - radius t * Real.sin t] := by
  simp [curve, blendRadius, Real.smoothTransition.one_of_one_le le_rfl]

/-- Next to the box the closed curve is the line over `(1 / 2, 0)`. -/
theorem curve_one_arctan {v : ℝ} (hv : |v| ≤ 1 / 11) :
    curve 1 (Real.arctan v) = !₂[1 / 2, 0, 1 / 2 - 11 / 2 * v] := by
  have hv2 : v ^ 2 ≤ 1 / 121 := by nlinarith [sq_abs v, abs_nonneg v]
  have hcos : 19 / 20 ≤ Real.cos (Real.arctan v) := by
    rw [Real.cos_arctan, le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + v ^ 2 by positivity), Real.sqrt_nonneg (1 + v ^ 2)]
  have hr := radius_mul_cos hcos
  have hs : Real.sin (Real.arctan v) = v * Real.cos (Real.arctan v) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  rw [curve_one, hr, hs, ← mul_assoc, mul_comm (radius _) v, mul_assoc, hr]
  norm_num [mul_comm]

/-- Away from the strand the closed curve runs outside the box. -/
theorem not_mem_box {t : ℝ}
    (ht : t ∈ Ioo (Real.arctan (1 / 11)) (2 * Real.pi + Real.arctan (-(1 / 11)))) :
    ¬(curve 1 t 0 ∈ Icc (0 : ℝ) 1 ∧ curve 1 t 2 ∈ Icc (0 : ℝ) 1) := by
  rw [curve_one]
  rintro ⟨hx, hz⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val, mem_Icc] at hx hz
  have hr := le_radius t
  -- the cosine is positive, as the point lies to the right of the centre
  have hcos : 0 < Real.cos t := by nlinarith
  have hsin : Real.sin t ^ 2 ≤ 1 / 121 := by
    have h1 : radius t * |Real.sin t| ≤ 1 / 2 := by
      rw [← abs_of_pos (show 0 < radius t by linarith), ← abs_mul, abs_le]
      exact ⟨by linarith, by linarith⟩
    nlinarith [sq_abs (Real.sin t), abs_nonneg (Real.sin t)]
  have hc : 19 / 20 ≤ Real.cos t := by nlinarith [Real.sin_sq_add_cos_sq t]
  have hrc := radius_mul_cos hc
  have htan : radius t * Real.sin t = 11 / 2 * Real.tan t := by
    rw [← hrc, mul_assoc, mul_comm (Real.cos t), Real.tan_mul_cos hcos.ne']
  rw [htan] at hz
  obtain ⟨h1, h2⟩ := ht
  have ha : 0 < Real.arctan (1 / 11) := Real.arctan_pos.2 (by norm_num)
  rw [Real.arctan_neg] at h2
  rcases lt_or_ge t (Real.pi / 2) with h | h
  · have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
      (by linarith [Real.pi_pos]) h h1
    rw [Real.tan_arctan] at this
    linarith
  · rcases le_or_gt t (3 * Real.pi / 2) with h' | h'
    · have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
      linarith
    · have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (x := t - 2 * Real.pi)
        (y := Real.arctan (-(1 / 11))) (by linarith) (Real.arctan_lt_pi_div_two _)
        (by rw [Real.arctan_neg]; linarith)
      rw [Real.tan_arctan, show t - 2 * Real.pi = t - ((2 : ℤ) : ℝ) * Real.pi by norm_num,
        Real.tan_sub_int_mul_pi] at this
      linarith

end StraightClosure

open StraightClosure

/-- The straight strand descends over `(1 / 2, 0)` at unit speed. -/
theorem straightStrand_arc (i : Fin 1) (s : ℝ) :
    straightStrand.arc i s = (1 / 2, 0, 1 * (1 - s)) :=
  TangleB.verticalStrands_arc 1 1 one_pos one_pos _ _ _ i s

/-- The straight strand is Morse. -/
theorem straightStrand_isMorse : straightStrand.IsMorse := by
  refine ⟨fun i s _ h => ?_, fun j => j.elim0⟩
  have hz : straightStrand.arcHeight i = fun s => 1 * (1 - s) := by
    funext s
    rw [TangleB.arcHeight, straightStrand_arc]
  have hd : HasDerivAt (straightStrand.arcHeight i) (1 * -1) s := by
    rw [hz]
    exact ((hasDerivAt_id s).const_sub 1).const_mul 1
  rw [hd.deriv] at h
  norm_num at h

/-- The straight strand closes to the hump. -/
theorem straightStrand_closesTo : straightStrand.ClosesTo Kontsevich.hump := by
  refine ⟨⟨fun _ => 1 / 2, rfl, fun i => ?_⟩, straightStrand, knot 1,
    TangleB.FixedEndIsotopic.refl _, fun _ => rfl, hump_isotopicB_knot, fun i => ?_⟩
  · constructor <;> rw [straightStrand_arc] <;> simp [straightStrand]
  refine ⟨fun s => Real.arctan ((2 * s - 1) / 11), (Real.continuous_arctan.comp
    (by fun_prop)).continuousOn, ?_, ?_, fun s hs => ?_, fun t ht => ⟨?_, ?_⟩⟩
  · exact fun x _ y _ h => Real.arctan_strictMono (by linarith)
  · have := Real.arctan_lt_pi_div_two ((2 * 1 - 1) / 11)
    have := Real.neg_pi_div_two_lt_arctan ((2 * 0 - 1) / 11)
    linarith [Real.pi_pos]
  · change curve 1 _ = _
    rw [curve_one_arctan, straightStrand_arc]
    · simp only [TangleB.toSpace]
      congr 3
      ring_nf
    · rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
  · change curve 1 t 1 = 0
    simp [curve]
  · change ¬(curve 1 t 0 ∈ Icc (0 : ℝ) 1 ∧ curve 1 t 2 ∈ Icc (0 : ℝ) 1)
    refine not_mem_box ⟨?_, ?_⟩
    · convert ht.1 using 1
      norm_num
    · convert ht.2 using 1
      rw [add_comm]
      norm_num

end Aarhus

end
