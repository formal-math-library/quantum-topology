/-
The effect of the twist of a handle in first homology.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.HandleTwist
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# The twist of a handle moves a class

The angle around the full core circle of a handle is a map from `F_g` to the circle.  It does not
wind along the parallel of the handle and winds once along the image of the parallel by the twist.

## Main results

* `FiniteTypeFoundations.HandleTwist.angleMap_moves`: a map to the circle which tells the two apart.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations.HandleTwist

variable {g : ℕ}

/-- The position relative to the core circle of handle `i`, as a complex number. -/
def position (i : Fin g) (q : Space) : ℂ :=
  ⟨radius i q - 1 / 4, q 1⟩

theorem position_ne_zero (i : Fin g) (x : standardSurface g) : position i x ≠ 0 := by
  intro h
  have h1 : radius i (x : Space) - 1 / 4 = 0 := congrArg Complex.re h
  have h2 : (x : Space) 1 = 0 := congrArg Complex.im h
  have hd : coreDistSq g i (x : Space) = 0 := by rw [coreDistSq_eq, h1, h2]; ring
  rcases x.2.2.2.2 with ⟨-, hall⟩ | ⟨j, hj⟩
  · have := hall i; rw [hd] at this; norm_num at this
  · by_cases hji : j = i
    · subst hji; rw [hd] at hj; norm_num at hj
    · have hX := abs_handleCoord_le_of_coreDistSq_le (i := i) (q := (x : Space))
        (by rw [hd]; norm_num)
      exact (lt_coreDistSq_of_ne hji (by linarith : |handleCoord g i x| < 1 / 2)).ne hj.symm

/-- The angle around the core circle of handle `i`. -/
def angleMap (i : Fin g) : C(standardSurface g, Circle) :=
  ⟨fun x => ⟨position i x / ‖position i x‖, by
      simp [Submonoid.unitSphere, position_ne_zero i x]⟩, by
    have hX : Continuous fun x : standardSurface g => position i x := by
      have h0 := (continuous_handleCoord i).comp (continuous_subtype_val (p := (· ∈ standardSurface g)))
      have hp := fun k => (EuclideanSpace.proj (k : Fin 3)).continuous.comp
        (continuous_subtype_val (p := (· ∈ standardSurface g)))
      exact Complex.equivRealProdCLM.symm.continuous.comp
        ((((h0.pow 2).add ((hp 2).pow 2)).sqrt.sub continuous_const).prodMk (hp 1))
    exact (hX.div (Complex.continuous_ofReal.comp hX.norm)
      fun x => by simp [position_ne_zero i x]).subtype_mk _⟩

/-- The parallel of handle `i` as a path in `F_g`. -/
def parallelPath (i : Fin g) :
    Path (⟨parallelPoint i 0, parallelPoint_mem i 0⟩ : standardSurface g)
      ⟨parallelPoint i 0, parallelPoint_mem i 0⟩ where
  toFun t := ⟨parallelPoint i (2 * Real.pi * (t : ℝ)), parallelPoint_mem i _⟩
  continuous_toFun := ((continuous_parallelPoint i).comp (by fun_prop)).subtype_mk _
  source' := by simp
  target' := by simp [parallelPoint]

theorem parallelClass_eq (i : Fin g) :
    parallelClass i = Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ))
      (⟨parallelPoint i 0, parallelPoint_mem i 0⟩ : standardSurface g)
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (parallelPath i)))) :=
  rfl

/-- The lift to the line of the angle along the parallel, by `φ`. -/
def parallelAngle (i : Fin g) (φ : ℝ) : ℝ :=
  -Real.arccos ((position i (parallelPoint i φ)).re / ‖position i (parallelPoint i φ)‖)

theorem radius_parallelPoint (i : Fin g) (φ : ℝ) :
    radius i (parallelPoint i φ) =
      √((Real.cos φ / 3) ^ 2 + max 0 (Real.sin φ / 3) ^ 2) := by
  rw [radius, parallelPoint, handleCoord_handlePoint, sub_self, add_zero]
  rfl

theorem exp_parallelAngle (i : Fin g) (φ : ℝ) :
    Circle.exp (parallelAngle i φ) = angleMap i ⟨parallelPoint i φ, parallelPoint_mem i φ⟩ := by
  set p := position i (parallelPoint i φ) with hp
  have hne : p ≠ 0 := position_ne_zero i ⟨_, parallelPoint_mem i φ⟩
  have him : p.im ≤ 0 := min_le_left _ _
  have hn : 0 < ‖p‖ := norm_pos_iff.2 hne
  have hle := abs_le.1 (Complex.abs_re_le_norm p)
  apply Subtype.ext
  show Complex.exp _ = p / ‖p‖
  rw [Complex.exp_mul_I, parallelAngle, ← hp]
  apply Complex.ext
  · rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
      Complex.ofReal_neg, Complex.cos_neg, ← Complex.ofReal_cos, Complex.ofReal_re,
      Complex.ofReal_im, ← Complex.ofReal_sin, Complex.sin_neg, Complex.neg_im, mul_one,
      neg_zero, sub_zero, add_zero]
    exact Real.cos_arccos (by rw [le_div_iff₀ hn]; linarith [hle.1])
      (by rw [div_le_one hn]; exact hle.2)
  · rw [Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
      Complex.ofReal_neg, Complex.cos_neg, ← Complex.ofReal_cos, Complex.ofReal_re,
      Complex.ofReal_im, ← Complex.ofReal_sin, Complex.sin_neg, Complex.neg_re, mul_one,
      zero_add, add_zero]
    rw [Real.sin_arccos]
    have e : 1 - (p.re / ‖p‖) ^ 2 = (p.im / ‖p‖) ^ 2 := by
      have : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      field_simp
      linarith
    rw [e, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hn, abs_of_nonpos him]
    ring

theorem continuous_parallelAngle (i : Fin g) : Continuous (parallelAngle i) := by
  have hpos : Continuous fun φ => position i (parallelPoint i φ) := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · simp only [radius_parallelPoint]; fun_prop
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp (continuous_parallelPoint i)
  exact (Real.continuous_arccos.comp ((Complex.continuous_re.comp hpos).div hpos.norm
    fun φ => norm_ne_zero_iff.2 (position_ne_zero i ⟨_, parallelPoint_mem i φ⟩))).neg

theorem parallelAngle_upper (i : Fin g) {φ : ℝ} (h : 0 ≤ Real.sin φ) :
    parallelAngle i φ = 0 ∧ radius i (parallelPoint i φ) = 1 / 3 ∧
      (parallelPoint i φ) 1 = 0 := by
  have h' : 0 ≤ Real.sin φ / 3 := by linarith
  have hy : (parallelPoint i φ) 1 = 0 := min_eq_left h'
  have hr : radius i (parallelPoint i φ) = 1 / 3 := by
    rw [radius_parallelPoint, max_eq_right h',
      show (Real.cos φ / 3) ^ 2 + (Real.sin φ / 3) ^ 2 = (1 / 3) ^ 2 by
        linear_combination (1 / 9 : ℝ) * Real.sin_sq_add_cos_sq φ,
      Real.sqrt_sq (by norm_num)]
  have hp : position i (parallelPoint i φ) = ((1 / 12 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [position, hr]; norm_num
    · simp [position, hy]
  refine ⟨?_, hr, hy⟩
  rw [parallelAngle, hp, Complex.ofReal_re, Complex.norm_real]
  norm_num

/-- The extra angle given by the twist along the parallel, by the parameter `t`. -/
def extraAngle (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then Real.pi * (1 + Real.cos (2 * Real.pi * t)) else 0

theorem continuous_extraAngle : Continuous extraAngle := by
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
    fun t ht => ?_
  rw [ht, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  ring

theorem angleMap_handleTwist (i : Fin g) (t : I) :
    angleMap i (handleTwist i (parallelPath i t)) =
      Circle.exp (parallelAngle i (2 * Real.pi * (t : ℝ)) + extraAngle t) := by
  set φ := 2 * Real.pi * (t : ℝ) with hφ
  have hx : (parallelPath i t : Space) = parallelPoint i φ := rfl
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi
      (by have := t.2.1; positivity) (by nlinarith [Real.pi_pos])
    obtain ⟨h0, hr, hy⟩ := parallelAngle_upper i hs
    have hd : coreDistSq g i (parallelPoint i φ) = (1 / 12) ^ 2 := by
      rw [coreDistSq_eq, hr, hy]; norm_num
    have ha : angle i (parallelPoint i φ) = Real.pi * (1 + Real.cos φ) := by
      rw [angle, hr, parallelPoint, handleCoord_handlePoint, sub_self, add_zero]; ring
    have hval : (handleTwist i (parallelPath i t) : Space) = turn i ((1 : ℤ) : ℝ)
        (parallelPoint i φ) := by
      show ((map i 1 (parallelPath i t) : standardSurface g) : Space) = _
      rw [map, dif_pos (show coreDistSq g i (parallelPath i t : Space) = _ by rw [hx]; exact hd)]
      rfl
    rw [h0, zero_add, extraAngle, if_pos ht, ← hφ, ← ha]
    apply Subtype.ext
    have hp : position i (handleTwist i (parallelPath i t) : Space) =
        ((1 / 12 : ℝ) : ℂ) * Complex.exp ((angle i (parallelPoint i φ) : ℝ) * Complex.I) := by
      rw [hval, position, radius_turn hd]
      apply Complex.ext
      · show turnedRadius i _ _ - 1 / 4 = _
        rw [turnedRadius, hr, hy, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        push_cast
        norm_num
      · show turnedDepth i _ _ = _
        rw [turnedDepth, hr, hy, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        push_cast
        norm_num
    show position i _ / (‖position i _‖ : ℂ) = Complex.exp _
    rw [hp, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one]
    norm_num
  · have hz : (parallelPath i t : Space) 2 = 0 := by
      show max 0 (Real.sin φ / 3) = 0
      refine max_eq_left (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
      have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := φ - Real.pi)
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, t.2.2])
      rw [Real.sin_sub_pi] at h
      linarith
    rw [handleTwist_of_eq_zero i hz, extraAngle, if_neg ht, add_zero, hφ]
    exact (exp_parallelAngle i _).symm

/-- **The twist moves the class of the parallel**: their images under the angle map differ. -/
theorem angleMap_moves (i : Fin g) :
    firstHomologyMap (angleMap i) (firstHomologyMap (handleTwist i) (parallelClass i)) ≠
      firstHomologyMap (angleMap i) (parallelClass i) := by
  rw [parallelClass_eq, firstHomologyMap, firstHomologyMap]
  erw [Hurewicz.loopClass_map, Hurewicz.loopClass_map, Hurewicz.loopClass_map]
  intro h
  have h' := congrArg (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))) h
  erw [Hurewicz.circleHomologyOneEquiv_loopClass, Hurewicz.circleHomologyOneEquiv_loopClass] at h'
  let Γ₀ : C(I, ℝ) := ⟨fun t => parallelAngle i (2 * Real.pi * (t : ℝ)),
    (continuous_parallelAngle i).comp (by fun_prop)⟩
  let Γ₁ : C(I, ℝ) := ⟨fun t => parallelAngle i (2 * Real.pi * (t : ℝ)) + extraAngle t,
    Γ₀.continuous.add (continuous_extraAngle.comp continuous_subtype_val)⟩
  have e : parallelAngle i (2 * Real.pi) = parallelAngle i 0 := by
    simp [parallelAngle, parallelPoint]
  have k₀ := (Circle.fundamentalGroupEquiv_apply_eq_iff ((parallelPath i).map
    (angleMap i).continuous) Γ₀ (fun t => exp_parallelAngle i _) 0).2 (by simp [Γ₀, e])
  have k₁ := (Circle.fundamentalGroupEquiv_apply_eq_iff
    (((parallelPath i).map (handleTwist i).continuous).map (angleMap i).continuous) Γ₁
    (fun t => (angleMap_handleTwist i t).symm) (-1)).2 (by
      simp [Γ₁, e, extraAngle]; norm_num; ring)
  erw [k₀, k₁] at h'
  exact absurd h' (by decide)

end FiniteTypeFoundations.HandleTwist
