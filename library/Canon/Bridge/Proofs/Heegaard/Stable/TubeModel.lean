/-
The model of a birth is isotopic to the stabilisation model.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Ramp
import Canon.Manifold3.Stabilisation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthFlatCoord

/-!
# The model of a birth and the stabilisation model

In the coordinates `(x, y, z) = (γ w, v, γ flat)`, `γ = √3 / 2`, the side without a birth is the
lower half-space and the tube of `BendModel` is `Q₀ (γ z + x ^ 2, y) ≤ 0`. The round tube of the
stabilisation model is `Q₁ (z ^ 2 + x ^ 2, y) ≤ 0`. Both functions increase in `|y|` and have on
`y = 0` their only critical point at the centre `1` with a negative value, and both arguments
increase with `z ≥ 0`; so in the linear interpolation of the two tubes and of the two roundings
zero stays a regular value of the rounded union, and the levels are isotopic.

## Main definitions

* `Bridge.HeegaardStable.modelCoord`: the coordinates.
* `Bridge.HeegaardStable.standardProfile`: an admissible profile of the rounding.

## Main results

* `Bridge.HeegaardStable.exists_isotopy_height_stabilisationModel`: the isotopy.
-/

open Set Function Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Bridge.HeegaardStable

open Canon.BirthModel

/-- The scale of the coordinates. -/
def scale : ℝ := √3 / 2

/-- The scale lies between `4 / 5` and `1`, and its square is `3 / 4`. -/
theorem scale_bounds : 4 / 5 ≤ scale ∧ scale ≤ 1 ∧ scale ^ 2 = 3 / 4 := by
  obtain ⟨h, h'⟩ := sqrt_three_bounds
  refine ⟨by unfold scale; linarith, by unfold scale; linarith, ?_⟩
  rw [scale, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The scale is positive. -/
theorem scale_pos : 0 < scale := by linarith [scale_bounds.1]

/-- The coordinates `(γ w, v, γ flat)`. -/
def modelCoord : Space ≃ₜ Space where
  toFun p := !₂[scale * p 2, p 1, scale * flat 1 (-1) p]
  invFun y := !₂[cubicRoot (y 2 / scale - y 1 ^ 2 + (y 0 / scale) ^ 2), y 1, y 0 / scale]
  left_inv p := by
    have hs := scale_pos.ne'
    ext i
    fin_cases i
    · simp [mul_div_cancel_left₀ _ hs]
      rw [show flat 1 (-1) p - p 1 ^ 2 + p 2 ^ 2 = p 0 ^ 3 / 3 + p 0 by simp [flat]; ring,
        cubicRoot_eq]
    · simp
    · simp [mul_div_cancel_left₀ _ hs]
  right_inv y := by
    have hs := scale_pos.ne'
    ext i
    fin_cases i
    · simp [mul_div_cancel₀ _ hs]
    · simp
    · simp [flat, cubicRoot_spec]
      field_simp
      ring
  continuous_toFun := by
    have := (contDiff_flat 1 (-1)).continuous
    fun_prop
  continuous_invFun := by
    have := contDiff_cubicRoot.continuous
    fun_prop

/-- The components of the coordinates. -/
theorem modelCoord_apply (p : Space) :
    modelCoord p 0 = scale * p 2 ∧ modelCoord p 1 = p 1 ∧
      modelCoord p 2 = scale * flat 1 (-1) p :=
  ⟨rfl, rfl, rfl⟩

/-- The coordinates are smooth. -/
theorem contDiff_modelCoord : ContDiff ℝ ∞ modelCoord := by
  refine contDiff_piLp' 2 fun i => ?_
  have := contDiff_flat 1 (-1)
  fin_cases i <;> simp [modelCoord] <;> fun_prop

/-- The inverse coordinates are smooth. -/
theorem contDiff_modelCoord_symm : ContDiff ℝ ∞ modelCoord.symm := by
  refine contDiff_piLp' 2 fun i => ?_
  have := contDiff_cubicRoot
  fin_cases i <;> simp [modelCoord] <;> fun_prop

/-! ### The two tubes -/

/-- The tube of the bend, in the planar argument `ϖ` and in `v`. -/
def bendOval (ϖ v : ℝ) : ℝ := scale * (tubeProfile (cubicRoot (4 / 3 * ϖ - v ^ 2)) + v ^ 2)

/-- The round tube. -/
def roundOval (ϖ v : ℝ) : ℝ := (ϖ - 1) ^ 2 + v ^ 2 - 1 / 16

/-- The slope of the inverse of the cubic. -/
theorem hasDerivAt_cubicRoot (x : ℝ) :
    HasDerivAt cubicRoot (1 / (cubicRoot x ^ 2 + 1)) x := by
  have h := (contDiff_cubicRoot.differentiable (by simp) x).hasDerivAt
  have h1 : (cubicRoot x ^ 2 + 1) * deriv cubicRoot x = 1 := by
    have hc : HasDerivAt (fun u : ℝ => u ^ 3 / 3 + u) (cubicRoot x ^ 2 + 1) (cubicRoot x) := by
      refine (((hasDerivAt_pow 3 (cubicRoot x)).div_const 3).add (hasDerivAt_id _)).congr_deriv ?_
      norm_num
    refine (hc.comp x h).unique ?_
    exact (hasDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall cubicRoot_spec)
  refine h.congr_deriv ?_
  rw [eq_div_iff (by positivity)]
  linarith

/-- The inverse of the cubic is increasing. -/
theorem strictMono_cubicRoot : StrictMono cubicRoot :=
  strictMono_of_hasDerivAt_pos hasDerivAt_cubicRoot fun _ => by positivity

/-- The bend's tube is small where the inverse cubic lies between its two radii. -/
theorem cubicRoot_four_thirds : cubicRoot (4 / 3) = 1 := by
  have := cubicRoot_eq 1
  norm_num at this ⊢
  exact this

/-- The partial slope of the bend's tube along `v` is positive times `v`. -/
theorem bendOval_slope_pos (r : ℝ) : 0 < 1 - 2 * (r - 1) / (r ^ 2 + 1) := by
  rw [sub_pos, div_lt_one (by positivity)]
  nlinarith [sq_nonneg (r - 1)]

/-! ### The family -/

/-- The planar argument at the time `s`. -/
def argument (s : ℝ) (y : Space) : ℝ := (1 - s) * (scale * y 2) + s * y 2 ^ 2 + y 0 ^ 2

/-- The tube at the time `s`. -/
def oval (s ϖ v : ℝ) : ℝ := (1 - s) * bendOval ϖ v + s * roundOval ϖ v

/-- The half-space and the tube at the time `s`, rounded by `h`. -/
def rounded (h : ℝ → ℝ) (s : ℝ) (y : Space) : ℝ :=
  y 2 - h (y 2 - oval s (argument s y) (y 1))

/-- The derivative of the family, in coordinates. -/
theorem hasFDerivAt_rounded {h : ℝ → ℝ} (hh : IsRamp h) (s : ℝ) (y : Space) :
    ∃ A B : ℝ,
      (∀ v : ℝ, y 1 = v → v = 0 → A = (1 - s) *
        (scale * (2 * (cubicRoot (4 / 3 * argument s y) - 1)) /
          (cubicRoot (4 / 3 * argument s y) ^ 2 + 1) * (4 / 3)) +
        s * (2 * (argument s y - 1))) ∧
      (y 1 ≠ 0 → s ∈ Icc (0 : ℝ) 1 → B ≠ 0) ∧
      fderiv ℝ (rounded h s) y (unitVec 0) =
        deriv h (y 2 - oval s (argument s y) (y 1)) * (A * (2 * y 0)) ∧
      fderiv ℝ (rounded h s) y (unitVec 1) =
        deriv h (y 2 - oval s (argument s y) (y 1)) * B ∧
      fderiv ℝ (rounded h s) y (unitVec 2) =
        1 - deriv h (y 2 - oval s (argument s y) (y 1)) +
          deriv h (y 2 - oval s (argument s y) (y 1)) *
            (A * ((1 - s) * scale + s * (2 * y 2))) := by
  have hp : ∀ i, HasFDerivAt (fun q : Space => q i) (EuclideanSpace.proj i : Space →L[ℝ] ℝ) y :=
    fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  set ϖ := argument s y with hϖ
  set v := y 1 with hv
  set r := cubicRoot (4 / 3 * ϖ - v ^ 2) with hr
  set a := scale * (2 * (r - 1)) / (r ^ 2 + 1) with ha
  refine ⟨(1 - s) * (a * (4 / 3)) + s * (2 * (ϖ - 1)),
    (1 - s) * (scale * (2 * v) - a * (2 * v)) + s * (2 * v), fun w hw hw0 => ?_,
    fun hne hs => ?_, ?_⟩
  · rw [ha, hr, hw, hw0]
    simp
  · have hk : (1 - s) * (scale * (2 * v) - a * (2 * v)) + s * (2 * v) =
        2 * v * ((1 - s) * (scale * (1 - 2 * (r - 1) / (r ^ 2 + 1))) + s) := by
      rw [ha]; ring
    rw [hk]
    refine mul_ne_zero (mul_ne_zero two_ne_zero hne) (ne_of_gt ?_)
    have := convex_Ioi (0 : ℝ) (mul_pos scale_pos (bendOval_slope_pos r)) (zero_lt_one' ℝ)
      (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
    simpa using this
  · have hϖd : HasFDerivAt (argument s) _ y :=
      ((((hp 2).const_mul scale).const_mul (1 - s)).add (((hp 2).pow 2).const_mul s)).add
        ((hp 0).pow 2)
    have hin : HasFDerivAt (fun q : Space => 4 / 3 * argument s q - q 1 ^ 2) _ y :=
      (hϖd.const_mul (4 / 3)).sub ((hp 1).pow 2)
    have hr' : HasFDerivAt (fun q : Space => cubicRoot (4 / 3 * argument s q - q 1 ^ 2)) _ y :=
      (hasDerivAt_cubicRoot (4 / 3 * ϖ - v ^ 2)).comp_hasFDerivAt_of_eq y hin rfl
    have hB : HasFDerivAt (fun q : Space => bendOval (argument s q) (q 1)) _ y :=
      ((((hr'.sub_const 1).pow 2).sub_const (1 / 4)).add ((hp 1).pow 2)).const_mul scale
    have hR : HasFDerivAt (fun q : Space => roundOval (argument s q) (q 1)) _ y :=
      (((hϖd.sub_const 1).pow 2).add ((hp 1).pow 2)).sub_const (1 / 16)
    have hO : HasFDerivAt (fun q : Space => oval s (argument s q) (q 1)) _ y :=
      (hB.const_mul (1 - s)).add (hR.const_mul s)
    have hx : HasFDerivAt (fun q : Space => q 2 - oval s (argument s q) (q 1)) _ y := (hp 2).sub hO
    have hΦ : HasFDerivAt (fun q : Space => h (q 2 - oval s (argument s q) (q 1))) _ y :=
      (hh.hasDerivAt (y 2 - oval s ϖ v)).comp_hasFDerivAt_of_eq y hx rfl
    have hd : HasFDerivAt (rounded h s) _ y := (hp 2).sub hΦ
    rw [hd.fderiv]
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp [ha, ← hr, ← hv, ← hϖ]
      ring

/-- A point of the rounded union where the rounding is felt has a small tube function. -/
theorem oval_le_of_nonpos {h : ℝ → ℝ} (hh : IsRamp h) {s : ℝ} {y : Space}
    (h0 : rounded h s y ≤ 0)
    (hpos : 0 < h (y 2 - oval s (argument s y) (y 1))) :
    oval s (argument s y) (y 1) ≤ 1 / 8 := by
  set x := y 2 - oval s (argument s y) (y 1) with hx
  have hf : y 2 ≤ h x := by
    simp only [rounded] at h0
    linarith
  have hxlo : -(1 / 16) < x := by
    by_contra! hle
    rw [hh.eq_zero x hle] at hpos
    exact lt_irrefl _ hpos
  rcases le_or_gt x (1 / 16) with h1 | h1
  · linarith [hh.le_of_le h1]
  · have := hh.eq_self x h1.le
    linarith

/-- A point of the rounded union above the plane, where the rounding is felt, lies in the ball
of radius `12`. -/
theorem norm_lt_of_nonpos {h : ℝ → ℝ} (hh : IsRamp h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : Space} (h0 : rounded h s y ≤ 0) (hf0 : 0 ≤ y 2)
    (hpos : 0 < h (y 2 - oval s (argument s y) (y 1))) : ‖y‖ < 12 := by
  have hQ := oval_le_of_nonpos hh h0 hpos
  set ϖ := argument s y with hϖ
  obtain ⟨hγ1, hγ2, -⟩ := scale_bounds
  -- one of the tubes is small, so `ϖ` and `v` are bounded
  have hϖnn : 0 ≤ ϖ := by
    simp only [hϖ, argument]
    have := scale_pos
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg this.le hf0), sq_nonneg (y 2),
      mul_nonneg hs.1 (sq_nonneg (y 2)), sq_nonneg (y 0)]
  have hsmall : bendOval ϖ (y 1) ≤ 1 / 8 ∨ roundOval ϖ (y 1) ≤ 1 / 8 := by
    by_contra! hno
    have := convex_Ioi (1 / 8 : ℝ) hno.1 hno.2 (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
    simp only [mem_Ioi, smul_eq_mul] at this
    exact hQ.not_gt this
  obtain ⟨hv, hϖ3⟩ : y 1 ^ 2 ≤ 1 ∧ ϖ ≤ 3 := by
    rcases hsmall with hb | hr
    · rw [bendOval, tubeProfile] at hb
      set r := cubicRoot (4 / 3 * ϖ - y 1 ^ 2) with hr
      have hsq : (r - 1) ^ 2 + y 1 ^ 2 ≤ 1 / 2 := by nlinarith
      have hv : y 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (r - 1)]
      refine ⟨hv, ?_⟩
      have hr2 : r ≤ 7 / 4 := by nlinarith [sq_nonneg (y 1)]
      have hmono : r ^ 3 / 3 + r ≤ (7 / 4 : ℝ) ^ 3 / 3 + 7 / 4 := strictMono_cubic.monotone hr2
      have e : r ^ 3 / 3 + r = 4 / 3 * ϖ - y 1 ^ 2 := cubicRoot_spec _
      rw [e] at hmono
      nlinarith [sq_nonneg (y 1), sq_nonneg (r - 1)]
    · rw [roundOval] at hr
      exact ⟨by nlinarith [sq_nonneg (ϖ - 1)], by nlinarith [sq_nonneg (y 1)]⟩
  have hw : y 0 ^ 2 ≤ 3 := by
    have : 0 ≤ (1 - s) * (scale * y 2) + s * y 2 ^ 2 :=
      add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg scale_pos.le hf0))
        (mul_nonneg hs.1 (sq_nonneg _))
    simp only [hϖ, argument] at hϖ3
    linarith
  have hz : y 2 ≤ 4 := by
    by_contra! hlt
    have h1 : 16 / 5 ≤ scale * y 2 := by nlinarith
    have h2 : 16 ≤ y 2 ^ 2 := by nlinarith
    have := convex_Ici (16 / 5 : ℝ) h1 (show 16 / 5 ≤ y 2 ^ 2 by linarith) (sub_nonneg.2 hs.2) hs.1
      (sub_add_cancel _ _)
    simp only [mem_Ici, smul_eq_mul] at this
    simp only [hϖ, argument] at hϖ3
    nlinarith [sq_nonneg (y 0)]
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  nlinarith [norm_nonneg y]

/-- A zero of the family at which the rounding is felt lies in the ball of radius `12`. -/
theorem norm_lt_of_eq_zero {h : ℝ → ℝ} (hh : IsRamp h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : Space} (h0 : rounded h s y = 0)
    (hpos : 0 < h (y 2 - oval s (argument s y) (y 1))) :
    ‖y‖ < 12 ∧ oval s (argument s y) (y 1) ≤ 1 / 8 ∧ 0 ≤ y 2 := by
  have hy : 0 ≤ y 2 := by
    simp only [rounded] at h0
    linarith
  refine ⟨norm_lt_of_nonpos hh hs h0.le hy hpos, ?_, hy⟩
  exact oval_le_of_nonpos hh h0.le hpos

/-- On the plane `v = 0` the tube function is large near the origin. -/
theorem oval_gt_of_small {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {ϖ : ℝ} (h : ϖ ≤ 1 / 8) :
    1 / 8 < oval s ϖ 0 := by
  obtain ⟨hγ1, -, -⟩ := scale_bounds
  have hr : cubicRoot (4 / 3 * ϖ) ≤ 1 / 6 := by
    refine (strictMono_cubicRoot.monotone
      (show 4 / 3 * ϖ ≤ (1 / 6 : ℝ) ^ 3 / 3 + 1 / 6 by linarith)).trans ?_
    rw [cubicRoot_eq]
  have h49 : 4 / 9 ≤ (cubicRoot (4 / 3 * ϖ) - 1) ^ 2 - 1 / 4 := by
    nlinarith [mul_le_mul (show (5 / 6 : ℝ) ≤ 1 - cubicRoot (4 / 3 * ϖ) by linarith)
      (show (5 / 6 : ℝ) ≤ 1 - cubicRoot (4 / 3 * ϖ) by linarith) (by norm_num) (by linarith)]
  have h1 : 1 / 8 < bendOval ϖ 0 := by
    have := mul_le_mul hγ1 h49 (by norm_num) scale_pos.le
    simp only [bendOval, tubeProfile, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, add_zero]
    linarith
  have h2 : 1 / 8 < roundOval ϖ 0 := by
    simp only [roundOval]
    nlinarith [mul_le_mul (show (7 / 8 : ℝ) ≤ 1 - ϖ by linarith)
      (show (7 / 8 : ℝ) ≤ 1 - ϖ by linarith) (by norm_num) (by linarith)]
  have := convex_Ioi (1 / 8 : ℝ) h1 h2 (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
  simpa [oval] using this

/-- The slope of the tube along the plane `v = 0` has the sign of `ϖ - 1`. -/
theorem slope_sign {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ϖ : ℝ) :
    let A := (1 - s) * (scale * (2 * (cubicRoot (4 / 3 * ϖ) - 1)) /
      (cubicRoot (4 / 3 * ϖ) ^ 2 + 1) * (4 / 3)) + s * (2 * (ϖ - 1))
    (ϖ < 1 → A < 0) ∧ (1 < ϖ → 0 < A) := by
  intro A
  set r := cubicRoot (4 / 3 * ϖ) with hr
  have h43 := cubicRoot_four_thirds
  constructor <;> intro hlt
  · have hr1 : r < 1 := h43 ▸ strictMono_cubicRoot (by linarith)
    have := convex_Iio (0 : ℝ)
      (show scale * (2 * (r - 1)) / (r ^ 2 + 1) * (4 / 3) < 0 from mul_neg_of_neg_of_pos
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg scale_pos (by linarith)) (by positivity))
        (by norm_num))
      (show 2 * (ϖ - 1) < 0 by linarith) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
    simpa [A] using this
  · have hr1 : 1 < r := h43 ▸ strictMono_cubicRoot (by linarith)
    have := convex_Ioi (0 : ℝ)
      (show 0 < scale * (2 * (r - 1)) / (r ^ 2 + 1) * (4 / 3) from mul_pos
        (div_pos (mul_pos scale_pos (by linarith)) (by positivity)) (by norm_num))
      (show 0 < 2 * (ϖ - 1) by linarith) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
    simpa [A] using this

/-- Zero is a regular value of the family where the rounding is felt. -/
theorem rounded_regular {h : ℝ → ℝ} (hh : IsRamp h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : Space} (h0 : rounded h s y = 0) : fderiv ℝ (rounded h s) y ≠ 0 := by
  intro hd
  obtain ⟨A, B, hA, hB, e0, e1, e2⟩ := hasFDerivAt_rounded hh s y
  simp only [hd, zero_apply] at e0 e1 e2
  set x := y 2 - oval s (argument s y) (y 1) with hx
  set d := deriv h x with hdx
  obtain ⟨hd0, hd1⟩ := hh.deriv_mem x
  have hdne : d ≠ 0 := fun hz => by
    rw [hz] at e2
    simp at e2
  have hhx : 0 < h x := lt_of_le_of_ne (hh.nonneg x) fun hz =>
    hdne (hh.deriv_eq_zero_of_eq_zero hz.symm)
  obtain ⟨-, hQ, hf0⟩ := norm_lt_of_eq_zero hh hs h0 hhx
  have hv : y 1 = 0 := by
    by_contra hne
    exact mul_ne_zero hdne (hB hne hs) e1.symm
  have hA' := hA 0 hv rfl
  set ϖ := argument s y with hϖ
  set r := cubicRoot (4 / 3 * ϖ) with hr
  obtain ⟨hγ1, hγ2, -⟩ := scale_bounds
  have hγ := scale_pos
  -- the slope of the tube in `ϖ` has the sign of `ϖ - 1`
  have hsign : (ϖ < 1 → A < 0) ∧ (1 < ϖ → 0 < A) := by
    rw [hA']
    exact slope_sign hs ϖ
  have hval : rounded h s y = oval s ϖ (y 1) + (x - h x) := by
    simp only [rounded, hx, hϖ]; ring
  by_cases hA0 : A = 0
  · -- the centre of the tube is below zero
    have hϖ1 : ϖ = 1 := by
      rcases lt_trichotomy ϖ 1 with hlt | heq | hgt
      · exact absurd hA0 (hsign.1 hlt).ne
      · exact heq
      · exact absurd hA0 (hsign.2 hgt).ne'
    have hneg : oval s ϖ (y 1) < 0 := by
      rw [oval, hv, hϖ1, bendOval, roundOval, tubeProfile]
      norm_num [cubicRoot_four_thirds]
      nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hγ1), hs.1, hs.2]
    linarith [hh.self_le x]
  have hw : y 0 = 0 := by
    simpa [hdne, hA0] using e0.symm
  set ϖ' := (1 - s) * scale + s * (2 * y 2) with hϖ'
  have hϖ'0 : 0 ≤ ϖ' := add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hγ.le)
    (mul_nonneg hs.1 (by linarith))
  have hϖf : ϖ = (1 - s) * (scale * y 2) + s * y 2 ^ 2 := by
    simp [hϖ, argument, hw]
  rcases lt_trichotomy ϖ 1 with hlt | heq | hgt
  · -- the near side: the rounding band lies off the axis
    have hAneg := hsign.1 hlt
    rcases le_or_gt (1 / 16) x with hhi | hlo
    · have hd' : d = 1 := hh.deriv_eq_one_of_eq_self (hh.eq_self x hhi)
      rw [hd'] at e2
      have : ϖ' = 0 := by
        have : A * ϖ' = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hA0
      have hQ0 : oval s ϖ (y 1) = 0 := by
        rw [hh.eq_self x hhi] at hval
        linarith
      have h2 : y 2 = x := by rw [hx, hQ0]; ring
      have hs1 : s = 1 := by
        by_contra hne
        have := mul_pos (sub_pos.2 (lt_of_le_of_ne hs.2 hne)) hγ
        nlinarith [mul_nonneg hs.1 hf0]
      subst hs1
      simp only [hϖ'] at this
      linarith
    · have hle := hh.le_of_le hlo.le
      have hy2 : y 2 ≤ 1 / 16 := by
        simp only [rounded] at h0
        linarith
      have hϖsmall : ϖ ≤ 1 / 8 := by
        rw [hϖf]
        have h1 : scale * y 2 ≤ 1 / 8 := by nlinarith
        have h2 : y 2 ^ 2 ≤ 1 / 8 := by nlinarith
        exact convex_Iic (1 / 8 : ℝ) h1 h2 (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
      have := oval_gt_of_small hs hϖsmall
      rw [hv] at hQ
      exact hQ.not_gt this
  · exact hA0 (by rw [hA', hr, heq]; norm_num [cubicRoot_four_thirds])
  · -- the far side: all terms have one sign
    have hApos := hsign.2 hgt
    have h1 : 0 ≤ d * (A * ϖ') := mul_nonneg hd0 (mul_nonneg hApos.le hϖ'0)
    have h2 : d * (A * ϖ') = 0 := by nlinarith
    have h3 : ϖ' = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hdne)).resolve_left hA0
    obtain ⟨h4, h5⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hγ.le)
      (mul_nonneg hs.1 (by linarith : (0 : ℝ) ≤ 2 * y 2))).1 h3
    have hs1 : s = 1 := by linarith [(mul_eq_zero.1 h4).resolve_right hγ.ne']
    subst hs1
    rw [hϖf] at hgt
    nlinarith

/-! ### Cutting off -/

/-- The bump that cuts the rounding off. -/
def roundingCut : ContDiffBump (0 : Space) := ⟨12, 14, by norm_num, by norm_num⟩

/-- The rounded union, cut off. -/
def cutRounded (h : ℝ → ℝ) (s : ℝ) (y : Space) : ℝ :=
  y 2 - roundingCut y * h (y 2 - oval s (argument s y) (y 1))

/-- The cut-off changes neither sign. -/
theorem cutRounded_sign {h : ℝ → ℝ} (hh : IsRamp h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : Space) :
    (cutRounded h s y < 0 ↔ rounded h s y < 0) ∧ (cutRounded h s y = 0 ↔ rounded h s y = 0) := by
  set x := y 2 - oval s (argument s y) (y 1) with hx
  have e : rounded h s y = y 2 - h x := rfl
  have e' : cutRounded h s y = y 2 - roundingCut y * h x := rfl
  rcases (hh.nonneg x).eq_or_lt with hz | hpos
  · rw [e, e', ← hz, mul_zero]; exact ⟨Iff.rfl, Iff.rfl⟩
  by_cases hb : roundingCut y = 1
  · rw [e, e', hb, one_mul]; exact ⟨Iff.rfl, Iff.rfl⟩
  have hfar : 12 ≤ ‖y‖ := by
    by_contra! hlt
    exact hb (roundingCut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hlt.le))
  have hle : y 2 - h x ≤ y 2 - roundingCut y * h x := by
    have := mul_le_of_le_one_left hpos.le (roundingCut.le_one (x := y))
    linarith
  have hge : y 2 - roundingCut y * h x ≤ y 2 := by
    linarith [mul_nonneg (roundingCut.nonneg (x := y)) hpos.le]
  -- outside the ball the rounded function is not zero, and of the sign of the cut one
  have hxlo : -(1 / 16) < x := by
    by_contra! h1
    rw [hh.eq_zero x h1] at hpos
    exact lt_irrefl _ hpos
  rw [e, e']
  rcases lt_trichotomy (y 2 - h x) 0 with hneg | hzero | hp
  · have hy : y 2 < 0 := by
      by_contra! hy
      -- a point above the plane, inside the union, is near the origin
      refine hfar.not_gt (norm_lt_of_nonpos hh hs ?_ hy hpos)
      rw [e]; exact hneg.le
    refine ⟨iff_of_true (by linarith) hneg, iff_of_false ?_ hneg.ne⟩
    exact (by linarith : y 2 - roundingCut y * h x < 0).ne
  · exact absurd (norm_lt_of_eq_zero hh hs (e.trans hzero) hpos).1 hfar.not_gt
  · refine ⟨iff_of_false (by linarith) hp.not_gt, iff_of_false ?_ hp.ne'⟩
    exact (by linarith : 0 < y 2 - roundingCut y * h x).ne'

/-- Zero is a regular value of the cut family. -/
theorem cutRounded_regular {h : ℝ → ℝ} (hh : IsRamp h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : Space} (h0 : cutRounded h s y = 0) : fderiv ℝ (cutRounded h s) y ≠ 0 := by
  have hr0 := (cutRounded_sign hh hs y).2.1 h0
  set x := y 2 - oval s (argument s y) (y 1) with hx
  have hcx : ContDiff ℝ ∞ fun q : Space => q 2 - oval s (argument s q) (q 1) := by
    have := contDiff_cubicRoot
    unfold oval bendOval roundOval tubeProfile argument
    fun_prop
  rcases (hh.nonneg x).eq_or_lt with hz | hpos
  · have hx' := (hcx.differentiable (by simp) y).hasFDerivAt
    have hΦ : HasFDerivAt (fun q : Space => h (q 2 - oval s (argument s q) (q 1))) _ y :=
      (hh.hasDerivAt x).comp_hasFDerivAt_of_eq y hx' rfl
    have hβ := ((roundingCut.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) y).hasFDerivAt
    have hd : HasFDerivAt (cutRounded h s) _ y :=
      ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt).sub (hβ.mul hΦ)
    rw [hd.fderiv]
    intro e
    have := DFunLike.congr_fun e (unitVec 2)
    simp [hh.deriv_eq_zero_of_eq_zero hz.symm, ← hx, ← hz] at this
  · have hball := (norm_lt_of_eq_zero hh hs hr0 hpos).1
    have hev : cutRounded h s =ᶠ[𝓝 y] rounded h s := by
      filter_upwards [(continuous_norm.tendsto y).eventually (eventually_lt_nhds hball)] with q hq
      rw [cutRounded, rounded, roundingCut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hq.le),
        one_mul]
    rw [hev.fderiv_eq]
    exact rounded_regular hh hs hr0

/-! ### The isotopy -/

/-- An admissible profile of the rounding. -/
def standardProfile (s : ℝ) : ℝ := 1 / 4096 * (1 - smoothTransition (16 * s))

/-- The standard profile is admissible. -/
theorem standardProfile_spec : ContDiff ℝ ∞ standardProfile ∧ Antitone standardProfile ∧
    0 < standardProfile 0 ∧ ∀ s, 1 / 16 ≤ s → standardProfile s = 0 :=
  ⟨contDiff_const.mul (contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))),
    fun a b h => by
      simp only [standardProfile]
      linarith [smoothTransition.monotone (show 16 * a ≤ 16 * b by linarith)],
    by simp [standardProfile],
    fun s hs => by
      simp [standardProfile, smoothTransition.one_of_one_le (show 1 ≤ 16 * s by linarith)]⟩

/-- At the time `0` the family is the tube of the bend. -/
theorem rounded_zero (p : Space) :
    rounded (fun x => scale * ramp (x / scale)) 0 (modelCoord p) =
      scale * (flat 1 (-1) p - ramp (tubeGap (p 0) (p 2))) := by
  obtain ⟨e0, e1, e2⟩ := modelCoord_apply p
  have hr : cubicRoot (4 / 3 * argument 0 (modelCoord p) - modelCoord p 1 ^ 2) = p 0 := by
    rw [← cubicRoot_eq (p 0)]
    congr 1
    simp only [argument, e0, e1, e2, flat]
    have := scale_bounds.2.2
    linear_combination (4 / 3 * (p 0 ^ 3 / 3 + p 0 + (p 1 ^ 2 - p 2 ^ 2)) + 4 / 3 * p 2 ^ 2) * this
  have ho : oval 0 (argument 0 (modelCoord p)) (modelCoord p 1) = scale * tubeQ p := by
    rw [oval, bendOval, hr, e1, tubeQ]; ring
  rw [rounded, ho, e2]
  have : (scale * flat 1 (-1) p - scale * tubeQ p) / scale = tubeGap (p 0) (p 2) := by
    field_simp [scale_pos.ne']
    simp only [flat_eq, tubeQ, tubeGap]; ring
  simp only [this]
  ring

/-- At the time `1` the family is the stabilisation model. -/
theorem rounded_one_nonpos_iff {h χ : ℝ → ℝ}
    (hmodel : ∀ u v : ℝ, (u ≤ 0 ∨ v ≤ 0 ∨ u * v ≤ χ (u + v)) ↔ u - h (u - v) ≤ 0)
    (y : Space) :
    rounded h 1 y ≤ 0 ↔ y ∈ Manifold3.stabilisationModel χ := by
  have e : oval 1 (argument 1 y) (y 1) = Manifold3.stabilisationTube y := by
    simp only [oval, roundOval, argument, Manifold3.stabilisationTube]; ring
  rw [rounded, e]
  exact (hmodel _ _).symm

/-- **The model of a birth is isotopic to the stabilisation model.** For an admissible profile
`μ`, a smooth isotopy of space, the identity outside the ball of radius `60`, carries the negative
and zero sets of the level with a birth onto those of a function whose sublevel in the coordinates
is the stabilisation model of `μ`. -/
theorem exists_isotopy_height_stabilisationModel {μ : ℝ → ℝ}
    (hμ : ContDiff ℝ ∞ μ ∧ Antitone μ ∧ 0 < μ 0 ∧ ∀ s, 1 / 16 ≤ s → μ s = 0) :
    ∃ (F : Space → ℝ) (ψ χ : ℝ → Space → Space), Continuous F ∧
      (∀ y, F y ≤ 0 ↔ y ∈ Manifold3.stabilisationModel μ) ∧
      ContDiff ℝ ∞ (uncurry ψ) ∧ ContDiff ℝ ∞ (uncurry χ) ∧
      (∀ p, ψ 0 p = p) ∧ (∀ t p, χ t (ψ t p) = p) ∧ (∀ t p, ψ t (χ t p) = p) ∧
      (∀ t p, 60 ≤ ‖p‖ → ψ t p = p) ∧
      ∀ p, (F (modelCoord (ψ 1 p)) < 0 ↔ height 1 (-1) 0 p < 0) ∧
        (F (modelCoord (ψ 1 p)) = 0 ↔ height 1 (-1) 0 p = 0) := by
  obtain ⟨hχ, hanti, h0, hz⟩ := hμ
  obtain ⟨h₁, hh₁, hmodel⟩ := exists_isRamp_of_profile hχ hanti h0 hz
  set h₀ : ℝ → ℝ := fun x => scale * ramp (x / scale)
  have hh₀ : IsRamp h₀ := isRamp_ramp.rescale scale_pos scale_bounds.2.1
  set H : ℝ → ℝ → ℝ := fun s x => (1 - s) * h₀ x + s * h₁ x
  have hH : ∀ s ∈ Icc (0 : ℝ) 1, IsRamp (H s) := fun s hs => hh₀.convex hh₁ hs
  set F : ℝ × Space → ℝ := fun z => cutRounded (H z.1) z.1 z.2
  have hF : ContDiff ℝ ∞ F := by
    have := contDiff_cubicRoot
    have := hh₀.contDiff
    have := hh₁.contDiff
    have : ContDiff ℝ ∞ (roundingCut : Space → ℝ) := roundingCut.contDiff
    simp only [F, cutRounded, H, oval, bendOval, roundOval, tubeProfile, argument]
    fun_prop
  obtain ⟨φ, φ', hφ, hφ', hφ0, hφl, hφr, hφf, hφs⟩ := exists_isotopy_of_regular_family hF
    (R := 14) (by norm_num) (fun s y hy => by
      simp [F, cutRounded, roundingCut.zero_of_le_dist
        (x := y) (by simpa [dist_eq_norm, roundingCut] using hy.le)])
    fun s hs y hy => cutRounded_regular (hH s hs) hs hy
  obtain ⟨ψ, χ, hψ, hχ', hψ0, hψl, hψr, hψf, hψs⟩ := exists_isotopy_height_tubeFun
  have hc := contDiff_modelCoord
  have hc' := contDiff_modelCoord_symm
  refine ⟨fun y => rounded h₁ 1 y, fun t p => modelCoord.symm (φ t (modelCoord (ψ t p))),
    fun t p => χ t (modelCoord.symm (φ' t (modelCoord p))), ?_, rounded_one_nonpos_iff hmodel,
    ?_, ?_, fun p => ?_, fun t p => ?_, fun t p => ?_, fun t p hp => ?_, fun p => ?_⟩
  · have := contDiff_cubicRoot
    have := hh₁.contDiff.continuous
    unfold rounded oval bendOval roundOval tubeProfile argument
    fun_prop
  · exact hc'.comp (hφ.comp (contDiff_fst.prodMk (hc.comp hψ)))
  · exact hχ'.comp (contDiff_fst.prodMk (hc'.comp (hφ'.comp (contDiff_fst.prodMk
      (hc.comp contDiff_snd)))))
  · simp [hψ0, hφ0]
  · simp [hφl, hψl]
  · simp [hψr, hφr]
  · show modelCoord.symm (φ t (modelCoord (ψ t p))) = p
    rw [hψf t p (by linarith), hφf t _ ?_, Homeomorph.symm_apply_apply]
    obtain ⟨e0, e1, e2⟩ := modelCoord_apply p
    by_contra! hlt
    have hn : ∀ q : Space, ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := fun q => by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h15 : ‖modelCoord p‖ ^ 2 < 225 := by nlinarith [norm_nonneg (modelCoord p)]
    rw [hn, e0, e1, e2, mul_pow, mul_pow, scale_bounds.2.2] at h15
    have hp1 : p 1 ^ 2 < 225 := by nlinarith [sq_nonneg (p 2), sq_nonneg (flat 1 (-1) p)]
    have hp2 : p 2 ^ 2 < 300 := by nlinarith [sq_nonneg (p 1), sq_nonneg (flat 1 (-1) p)]
    have hfl : |flat 1 (-1) p| < 18 := by
      refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    rw [flat_eq, abs_lt] at hfl
    have hp0 : |p 0| < 12 := by
      rw [abs_lt]
      constructor <;> by_contra! hge
      · have := strictMono_cubic.monotone hge
        simp only [cubic] at hfl
        norm_num at this
        nlinarith [sq_nonneg (p 2)]
      · have := strictMono_cubic.monotone hge
        simp only [cubic] at hfl
        norm_num at this
        nlinarith [sq_nonneg (p 1)]
    have : p 0 ^ 2 < 144 := by nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
    nlinarith [hn p]
  · have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have eH0 : H 0 = h₀ := funext fun x => by simp [H]
    have eH1 : H 1 = h₁ := funext fun x => by simp [H]
    obtain ⟨a1, a2⟩ := hψs p
    obtain ⟨b1, b2⟩ := tubeFun_sign (ψ 1 p)
    obtain ⟨c1, c2⟩ := hφs (modelCoord (ψ 1 p))
    obtain ⟨d1, d2⟩ := cutRounded_sign hh₀ hI0 (modelCoord (ψ 1 p))
    obtain ⟨k1, k2⟩ := cutRounded_sign hh₁ hI1 (φ 1 (modelCoord (ψ 1 p)))
    simp only [F, eH0, eH1] at c1 c2
    rw [rounded_zero] at d1 d2
    have hmul : ∀ r : ℝ, scale * r < 0 ↔ r < 0 := fun r =>
      ⟨fun h => by by_contra! h'; linarith [mul_nonneg scale_pos.le h'],
        mul_neg_of_pos_of_neg scale_pos⟩
    have hmul0 : ∀ r : ℝ, scale * r = 0 ↔ r = 0 := fun r => by simp [scale_pos.ne']
    simp only [Homeomorph.apply_symm_apply]
    exact ⟨(k1.symm.trans c1).trans (((d1.trans (hmul _)).trans b1.symm).trans a1),
      (k2.symm.trans c2).trans (((d2.trans (hmul0 _)).trans b2.symm).trans a2)⟩

end Bridge.HeegaardStable

end
