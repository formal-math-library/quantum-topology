/-
The heights on the right edge of the strip as angles on the circle.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.CircleWinding
import Canon.Lemmas.BorderedFloer.Strips.East.Sheets
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# Heights and angles

The edge `re = 1` of the strip is the open right half circle of the disc, the angle increasing
with the height.  Near the angle of a height `t` the disc has the coordinate `ζ` of the strip at
`1 + i t`, real on the circle and of the sign of the difference of the angles there.

## Main definitions

* `BorderedFloer.Strips.Adjunction.edgeAngle`: the angle of a height.
* `BorderedFloer.Strips.Adjunction.levelCoord`: the coordinate at a height.
-/

open scoped Real
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The angle on the circle of the point at height `t` of the edge `re = 1`. -/
def edgeAngle (t : ℝ) : ℝ :=
  (stripMap (1 + t * Complex.I)).arg

/-- The angle is in the right half circle and gives back the point. -/
theorem edgeAngle_spec (t : ℝ) :
    edgeAngle t ∈ Ioo (-(π / 2)) (π / 2) ∧
      circlePoint (edgeAngle t) = stripMap (1 + t * Complex.I) := by
  have hre : (1 + t * Complex.I : ℂ).re = 1 := by simp
  refine ⟨abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
    (Or.inl (re_stripMap_pos_of_re_eq_one hre))), ?_⟩
  have := Complex.norm_mul_exp_arg_mul_I (stripMap (1 + t * Complex.I))
  rwa [norm_stripMap_of_re_eq_one hre, Complex.ofReal_one, one_mul] at this

/-- The angle increases with the height. -/
theorem edgeAngle_strictMono : StrictMono edgeAngle := by
  have hre : ∀ t : ℝ, (1 + t * Complex.I : ℂ).re = 1 := fun t => by simp
  have hmem : ∀ t : ℝ, (1 + t * Complex.I : ℂ).re ∈ Icc (0 : ℝ) 1 := fun t => by simp
  have hinj : Function.Injective edgeAngle := fun a b e => by
    have h := congrArg circlePoint e
    rw [(edgeAngle_spec a).2, (edgeAngle_spec b).2] at h
    have := congrArg stripInv h
    rw [stripInv_stripMap (hmem a), stripInv_stripMap (hmem b)] at this
    simpa using congrArg Complex.im this
  have hcont : Continuous edgeAngle := continuous_iff_continuousAt.2 fun t => by
    have hE := exp_pi_I_mul_add_I_ne_zero (w := (1 + t * Complex.I : ℂ)) (hmem t).1 (hmem t).2
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
      (Or.inl (re_stripMap_pos_of_re_eq_one (hre t))))).comp_of_eq
      ((hasDerivAt_stripMap hE).continuousAt.comp (f := fun s : ℝ => (1 + s * Complex.I : ℂ))
        (by fun_prop)) rfl
  refine (hcont.strictMono_of_inj hinj).resolve_right fun hanti => ?_
  have hs : ∀ t : ℝ, 0 < Real.sin (edgeAngle t) ↔ 0 < t := fun t => by
    have := im_stripMap_pos_iff (hmem t)
    rw [← (edgeAngle_spec t).2, circlePoint, Complex.exp_ofReal_mul_I_im] at this
    simpa using this
  have h1 : 0 < edgeAngle 1 := by
    by_contra hle
    exact ((hs 1).2 one_pos).not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hle)
      (by linarith [(edgeAngle_spec 1).1.1, Real.pi_pos]))
  have h2 := hanti (show (0 : ℝ) < 1 from one_pos)
  have h3 : ¬ 0 < Real.sin (edgeAngle 0) := by simp [hs]
  exact h3 (Real.sin_pos_of_pos_of_lt_pi (h1.trans h2)
    (by linarith [(edgeAngle_spec 0).1.2, Real.pi_pos]))

/-- Every angle of the open right half circle is that of a height. -/
theorem exists_edgeAngle_eq {θ : ℝ} (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    ∃ t, edgeAngle t = θ := by
  have hre : 0 < (circlePoint θ).re := by
    rw [re_circlePoint]
    exact Real.cos_pos_of_mem_Ioo hθ
  have h1 := re_stripInv_eq_one (norm_circlePoint θ) hre
  refine ⟨(stripInv (circlePoint θ)).im, ?_⟩
  rw [edgeAngle, show (1 + ((stripInv (circlePoint θ)).im : ℂ) * Complex.I) = stripInv
    (circlePoint θ)
      from Complex.ext (by simp [h1]) (by simp),
    stripMap_stripInv_of_ne (norm_circlePoint θ).le (fun e => by simp [e] at hre)
      (fun e => by simp [e] at hre), circlePoint, Complex.arg_exp_mul_I,
    (toIocMod_eq_self _).2 ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩]

/-- The coordinate of the strip at `1 + i t`, on the disc. -/
def levelCoord (t : ℝ) (z : ℂ) : ℂ :=
  -Complex.I * (stripInv z - 1 - t * Complex.I)

/-- The coordinate undoes the point of the strip. -/
theorem eastPoint_levelCoord (t : ℝ) (z : ℂ) :
    East.eastPoint t (levelCoord t z) = stripInv z := by
  rw [East.eastPoint, levelCoord]
  linear_combination -(stripInv z - 1 - t * Complex.I) * Complex.I_mul_I

/-- It is continuous on the closed disc without `±i`. -/
theorem continuousOn_levelCoord (t : ℝ) :
    ContinuousOn (levelCoord t) (closedBall 0 1 \ {-Complex.I, Complex.I}) :=
  continuousOn_const.mul ((continuousOn_stripInv.sub continuousOn_const).sub continuousOn_const)

/-- It lies in the closed upper half-plane. -/
theorem im_levelCoord_nonneg (t : ℝ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    0 ≤ (levelCoord t z).im := by
  have := (StripDisc.re_stripInv_mem hz).2
  simp only [levelCoord, Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
    Complex.neg_im, Complex.I_im, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  linarith

/-- At the angle of the height `t'` it is `t' - t`. -/
theorem levelCoord_circlePoint (t t' : ℝ) :
    levelCoord t (circlePoint (edgeAngle t')) = ((t' - t : ℝ) : ℂ) := by
  rw [(edgeAngle_spec t').2, levelCoord, stripInv_stripMap (by simp)]
  push_cast
  linear_combination ((t : ℂ) - t') * Complex.I_mul_I

/-- On the right half circle it is real, of the sign of the difference of the angles. -/
theorem exists_levelCoord_eq (t : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    ∃ r : ℝ, levelCoord t (circlePoint θ) = r ∧ (θ < edgeAngle t → r < 0) ∧
      (edgeAngle t < θ → 0 < r) ∧ (θ = edgeAngle t → r = 0) := by
  obtain ⟨t', rfl⟩ := exists_edgeAngle_eq hθ
  refine ⟨_, levelCoord_circlePoint t t', fun h => ?_, fun h => ?_, fun h => ?_⟩
  · linarith [edgeAngle_strictMono.lt_iff_lt.1 h]
  · linarith [edgeAngle_strictMono.lt_iff_lt.1 h]
  · rw [edgeAngle_strictMono.injective h, sub_self]

/-- It vanishes only at the point of the height. -/
theorem levelCoord_eq_zero {t : ℝ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I})
    (h : levelCoord t z = 0) : z = circlePoint (edgeAngle t) := by
  simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hz
  have e := eastPoint_levelCoord t z
  rw [h] at e
  rw [(edgeAngle_spec t).2, ← stripMap_stripInv_of_ne
    (mem_closedBall_zero_iff.1 hz.1) hz.2.1 hz.2.2,
    ← e]
  simp [East.eastPoint]

end BorderedFloer.Strips.Adjunction
