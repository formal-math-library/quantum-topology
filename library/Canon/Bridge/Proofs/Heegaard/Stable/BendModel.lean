/-
The model of a birth is isotopic to a half-space with a tube along an unknotted arc.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Sweep
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthModel
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# A birth of different signs is a tube along an unknotted arc

In the coordinates `(u, v, w)` the side below a level with a birth of the signs `1`, `-1` is
`u ^ 3 / 3 + c u + v ^ 2 - w ^ 2 < 0`, the side below the level without a birth is the same with
`c = 1`. The second side with the solid tube `(u - 1) ^ 2 + v ^ 2 ≤ 1 / 4` added, and the two
corners rounded, is the sublevel of one function; the first side is carried onto it by an isotopy
with compact support. The isotopy is swept out by three families of functions: the cut-off is
made product-like, the roots on the axis are moved, and the two functions are interpolated.

## Main definitions

* `Bridge.HeegaardStable.ramp`: the rounded positive part.
* `Bridge.HeegaardStable.tubeQ`, `tubeFun`: the equation of the tube, and of the rounded union.

## Main results

* `Bridge.HeegaardStable.tubeFun_sign`: its function has the signs of the rounded union.
* `Bridge.HeegaardStable.exists_isotopy_height_tubeFun`: the isotopy.
-/

open Set Function Real Filter
open scoped ContDiff Topology

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace Bridge.HeegaardStable

open Canon.BirthModel

/-! ### The rounded positive part -/

/-- A smooth monotone rounding of `max 0 x`, equal to it for `|x| ≥ 1 / 16`. -/
def ramp (x : ℝ) : ℝ := ∫ t in (-(1 / 16) : ℝ)..x, smoothTransition (8 * t + 1 / 2)

/-- The derivative of the rounded positive part. -/
theorem hasDerivAt_ramp (x : ℝ) : HasDerivAt ramp (smoothTransition (8 * x + 1 / 2)) x :=
  (Continuous.integral_hasStrictDerivAt (f := fun t => smoothTransition (8 * t + 1 / 2))
    (smoothTransition.continuous.comp (by fun_prop)) _ x).hasDerivAt

/-- The rounded positive part is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_ramp x).differentiableAt, ?_⟩
  rw [show deriv ramp = fun x => smoothTransition (8 * x + 1 / 2) from
    funext fun x => (hasDerivAt_ramp x).deriv]
  exact smoothTransition.contDiff.comp (by fun_prop)

/-- The rounded positive part is monotone. -/
theorem monotone_ramp : Monotone ramp :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_ramp fun _ => smoothTransition.nonneg _

/-- The rounded positive part vanishes far below zero. -/
theorem ramp_eq_zero {x : ℝ} (hx : x ≤ -(1 / 16)) : ramp x = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans (by simp)
  rw [uIcc_of_ge hx] at ht
  exact smoothTransition.zero_of_nonpos (by linarith [ht.2])

/-- The rounded positive part is not negative. -/
theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := by
  rcases le_total x (-(1 / 16)) with h | h
  · rw [ramp_eq_zero h]
  · calc (0 : ℝ) = ramp (-(1 / 16)) := (ramp_eq_zero le_rfl).symm
      _ ≤ ramp x := monotone_ramp h

/-- The rounded positive part is the identity far above zero. -/
theorem ramp_eq_self {x : ℝ} (hx : 1 / 16 ≤ x) : ramp x = x := by
  set f : ℝ → ℝ := fun t => smoothTransition (8 * t + 1 / 2)
  have hf : Continuous f := smoothTransition.continuous.comp (by fun_prop)
  have hi : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b := fun a b =>
    hf.intervalIntegrable a b
  have hsplit : ramp x = (∫ t in (-(1 / 16) : ℝ)..0, f t) + ((∫ t in (0 : ℝ)..(1 / 16), f t) +
      ∫ t in (1 / 16 : ℝ)..x, f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
    rfl
  have h1 : ∫ t in (-(1 / 16) : ℝ)..0, f t = ∫ t in (0 : ℝ)..(1 / 16), (1 - f t) := by
    have hm := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := 1 / 16)
    rw [neg_zero] at hm
    rw [← hm]
    refine intervalIntegral.integral_congr fun t _ => ?_
    show smoothTransition (8 * -t + 1 / 2) = 1 - smoothTransition (8 * t + 1 / 2)
    rw [show 8 * -t + 1 / 2 = 1 - (8 * t + 1 / 2) by ring, Canon.smoothTransition_one_sub]
  have h2 : ∫ t in (1 / 16 : ℝ)..x, f t = x - 1 / 16 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_).trans (by simp)
    rw [uIcc_of_le hx] at ht
    exact smoothTransition.one_of_one_le (by linarith [ht.1])
  rw [hsplit, h1, h2, intervalIntegral.integral_sub intervalIntegrable_const (hi _ _)]
  simp
  ring

/-- The rounded positive part exceeds the positive part by at most `1 / 16`. -/
theorem ramp_le (x : ℝ) : ramp x ≤ max 0 x + 1 / 16 := by
  rcases le_total x (1 / 16) with h | h
  · have := monotone_ramp h
    rw [ramp_eq_self le_rfl] at this
    linarith [le_max_left (0 : ℝ) x]
  · rw [ramp_eq_self h]
    linarith [le_max_right (0 : ℝ) x]

/-! ### Cut-offs -/

/-- The cut-off along the axis: `1` on `[-6, 6]`, `0` for `72 ≤ u ^ 2`. -/
def axisCut (u : ℝ) : ℝ := smoothTransition (2 - u ^ 2 / 36)

/-- The cut-off across the axis: `1` on `[-20, 20]`, `0` for `800 ≤ v ^ 2`. -/
def sideCut (v : ℝ) : ℝ := smoothTransition (2 - v ^ 2 / 400)

/-- The cut-off along the axis is smooth. -/
theorem contDiff_axisCut : ContDiff ℝ ∞ axisCut := smoothTransition.contDiff.comp (by fun_prop)

/-- The cut-off across the axis is smooth. -/
theorem contDiff_sideCut : ContDiff ℝ ∞ sideCut := smoothTransition.contDiff.comp (by fun_prop)

/-- The cut-off along the axis is `1` near zero. -/
theorem axisCut_eq_one {u : ℝ} (h : u ^ 2 ≤ 36) : axisCut u = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The cut-off across the axis is `1` near zero. -/
theorem sideCut_eq_one {v : ℝ} (h : v ^ 2 ≤ 400) : sideCut v = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The cut-off along the axis vanishes far out. -/
theorem axisCut_eq_zero {u : ℝ} (h : 72 ≤ u ^ 2) : axisCut u = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off across the axis vanishes far out. -/
theorem sideCut_eq_zero {v : ℝ} (h : 800 ≤ v ^ 2) : sideCut v = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The derivative of the cut-off across the axis is a bounded multiple of `-v`. -/
theorem deriv_sideCut (v : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ D ≤ 2 ∧ deriv sideCut v = -(D * v / 200) := by
  refine ⟨deriv smoothTransition (2 - v ^ 2 / 400), smoothTransition.monotone.deriv_nonneg,
    Canon.deriv_smoothTransition_le_two _, ?_⟩
  have h1 : HasDerivAt (fun v : ℝ => 2 - v ^ 2 / 400) (-(v / 200)) v := by
    refine (((hasDerivAt_id v).pow 2).div_const 400 |>.const_sub 2).congr_deriv ?_
    simp
    ring
  have h2 := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (2 - v ^ 2 / 400)).hasDerivAt.comp v h1
  rw [show deriv sideCut v = _ from h2.deriv]
  ring

/-! ### The functions -/

/-- The cubic of the level without a birth. -/
def cubic (u : ℝ) : ℝ := u ^ 3 / 3 + u

/-- The profile of the tube along the axis. -/
def tubeProfile (u : ℝ) : ℝ := (u - 1) ^ 2 - 1 / 4

/-- The equation of the tube. -/
def tubeQ (p : Space) : ℝ := tubeProfile (p 0) + p 1 ^ 2

/-- The difference of the level and the tube; it does not involve `v`. -/
def tubeGap (u w : ℝ) : ℝ := cubic u - tubeProfile u - w ^ 2

/-- The level without a birth, joined with the tube and rounded, then cut off. -/
def tubeFun (p : Space) : ℝ :=
  flat 1 (-1) p - axisCut (p 0) * ramp (tubeGap (p 0) (p 2)) * sideCut (p 1)

/-- The cubic with three roots, moving from `-√3, 0, √3` to `0, 1/2, 3/2`. -/
def rootCubic (s u : ℝ) : ℝ :=
  (u - -√3 * (1 - s)) * (u - s / 2) * (u - (√3 * (1 - s) + 3 * s / 2)) / 3

/-- The level without a birth with the cubic changed near the origin. -/
def cubicFun (s : ℝ) (p : Space) : ℝ :=
  flat 1 (-1) p + axisCut (p 0) * (rootCubic s (p 0) - cubic (p 0)) * sideCut (p 1) * sideCut (p 2)

/-- The level in the coordinates. -/
theorem flat_eq (p : Space) : flat 1 (-1) p = cubic (p 0) + (p 1 ^ 2 - p 2 ^ 2) := by
  simp only [flat, cubic]; ring

/-- The tube's function is smooth. -/
theorem contDiff_tubeFun : ContDiff ℝ ∞ tubeFun := by
  have := contDiff_flat 1 (-1)
  have := contDiff_axisCut
  have := contDiff_sideCut
  have := contDiff_ramp
  unfold tubeFun tubeGap cubic tubeProfile
  fun_prop

/-- The cubic family is smooth. -/
theorem contDiff_cubicFun : ContDiff ℝ ∞ fun z : ℝ × Space => cubicFun z.1 z.2 := by
  have := contDiff_flat 1 (-1)
  have := contDiff_axisCut
  have := contDiff_sideCut
  unfold cubicFun rootCubic cubic
  fun_prop

/-- A member of the cubic family is differentiable. -/
theorem differentiable_cubicFun (s : ℝ) : Differentiable ℝ (cubicFun s) :=
  (show ContDiff ℝ ∞ (cubicFun s) from
    contDiff_cubicFun.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

/-- The moving roots stay in `[-2, 2]`. -/
theorem sqrt_three_bounds : (17 / 10 : ℝ) ≤ √3 ∧ √3 ≤ 9 / 5 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

/-- The change of the cubic is bounded where the cut-off lives. -/
theorem abs_axisCut_mul_change_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    |axisCut u * (rootCubic s u - cubic u)| ≤ 99 := by
  rcases le_or_gt 72 (u ^ 2) with h | h
  · rw [axisCut_eq_zero h]; norm_num
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
  · rw [axisCut, abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  obtain ⟨h3, h3'⟩ := sqrt_three_bounds
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hu0, hu1⟩ := abs_le.1 (abs_le_of_sq_le_sq (show u ^ 2 ≤ (17 / 2 : ℝ) ^ 2 by linarith)
    (by norm_num))
  set a := -√3 * (1 - s) with ha
  set b := s / 2 with hb
  set d := √3 * (1 - s) + 3 * s / 2 with hd
  have ha0 : -2 ≤ a ∧ a ≤ 0 := ⟨by nlinarith, by nlinarith⟩
  have hb0 : 0 ≤ b ∧ b ≤ 1 := ⟨by linarith, by linarith⟩
  have hd0 : 0 ≤ d ∧ d ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have hsum : a + b + d = 2 * s := by rw [ha, hb, hd]; ring
  have hab : |a * b + a * d + b * d| ≤ 8 := by
    rw [abs_le]; constructor <;> nlinarith
  have habd : |a * b * d| ≤ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonpos ha0.2, abs_of_nonneg hb0.1, abs_of_nonneg hd0.1]
    calc -a * b * d ≤ 2 * 1 * 2 := by gcongr <;> linarith
      _ = 4 := by norm_num
  have e : rootCubic s u - cubic u =
      -(2 * s) * u ^ 2 / 3 + ((a * b + a * d + b * d) / 3 - 1) * u - a * b * d / 3 := by
    rw [← hsum, ha, hb, hd, rootCubic, cubic]; ring
  rw [e, abs_le]
  have hab' := abs_le.1 hab
  have habd' := abs_le.1 habd
  have hlin : |((a * b + a * d + b * d) / 3 - 1) * u| ≤ 11 / 3 * (17 / 2) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (by norm_num)
  have hlin' := abs_le.1 hlin
  constructor <;> nlinarith [sq_nonneg u, mul_le_mul hs1 h.le (sq_nonneg u) zero_le_one]

/-! ### Partial derivatives -/

/-- The `i`th unit vector. -/
abbrev unitVec (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- The partial derivatives of the level. -/
theorem fderiv_flat_unitVec (p : Space) :
    fderiv ℝ (flat 1 (-1)) p (unitVec 1) = 2 * p 1 ∧
      fderiv ℝ (flat 1 (-1)) p (unitVec 2) = -(2 * p 2) := by
  have h : ∀ i, HasFDerivAt (fun q : Space => q i) (EuclideanSpace.proj i : Space →L[ℝ] ℝ) p :=
    fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt (flat 1 (-1)) _ p :=
    ((((h 0).pow 3).mul_const (3 : ℝ)⁻¹).add (h 0)).add
      ((((h 1).pow 2).const_mul (1 : ℝ)).add (((h 2).pow 2).const_mul (-1 : ℝ)))
        |>.congr_of_eventuallyEq
        (Eventually.of_forall fun q => by simp [flat, div_eq_mul_inv])
  rw [hd.fderiv]
  simp

/-- The partial derivatives across the axis of a member of the cubic family. -/
theorem fderiv_cubicFun_sign {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : Space) :
    (p 1 ≠ 0 → 0 < p 1 * fderiv ℝ (cubicFun s) p (unitVec 1)) ∧
      (p 2 ≠ 0 → p 2 * fderiv ℝ (cubicFun s) p (unitVec 2) < 0) := by
  have h : ∀ i, HasFDerivAt (fun q : Space => q i) (EuclideanSpace.proj i : Space →L[ℝ] ℝ) p :=
    fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  set k : ℝ → ℝ := fun u => axisCut u * (rootCubic s u - cubic u)
  have hk : DifferentiableAt ℝ k (p 0) := by
    have := contDiff_axisCut.differentiable (by simp) (p 0)
    have h2 : Differentiable ℝ fun u => rootCubic s u - cubic u := by
      unfold rootCubic cubic; fun_prop
    exact this.mul (h2 _)
  have hc := fun x => (contDiff_sideCut.differentiable (by simp) x).hasDerivAt
  have hkd : HasDerivAt k (deriv k (p 0)) (p 0) := hk.hasDerivAt
  have hk0 : HasFDerivAt (fun q : Space => k (q 0)) _ p :=
    hkd.comp_hasFDerivAt_of_eq p (h 0) rfl
  have hc1' : HasFDerivAt (fun q : Space => sideCut (q 1)) _ p :=
    (hc (p 1)).comp_hasFDerivAt_of_eq p (h 1) rfl
  have hc2' : HasFDerivAt (fun q : Space => sideCut (q 2)) _ p :=
    (hc (p 2)).comp_hasFDerivAt_of_eq p (h 2) rfl
  have hd : HasFDerivAt (cubicFun s) _ p :=
    (((contDiff_flat 1 (-1)).differentiable (by simp) p).hasFDerivAt).add
      ((hk0.mul hc1').mul hc2')
  rw [hd.fderiv]
  obtain ⟨hf1, hf2⟩ := fderiv_flat_unitVec p
  obtain ⟨D, hD0, hD2, hD⟩ := deriv_sideCut (p 1)
  obtain ⟨D', hD0', hD2', hD'⟩ := deriv_sideCut (p 2)
  have hb := abs_axisCut_mul_change_le hs (p 0)
  have hc1 : 0 ≤ sideCut (p 1) ∧ sideCut (p 1) ≤ 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hc2 : 0 ≤ sideCut (p 2) ∧ sideCut (p 2) ≤ 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have key : ∀ c D : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ D → D ≤ 2 →
      |k (p 0) * c * D / 200| ≤ 99 / 100 := fun c D hc0 hc1 hD0 hD2 => by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hD0,
      abs_of_pos (by norm_num : (0 : ℝ) < 200), div_le_iff₀ (by norm_num : (0 : ℝ) < 200)]
    calc |k (p 0)| * c * D ≤ 99 * 1 * 2 := by gcongr
      _ = 99 / 100 * 200 := by norm_num
  constructor <;> intro hne
  · simp [hf1, hD]
    have := abs_le.1 (key _ D hc2.1 hc2.2 hD0 hD2)
    nlinarith [mul_self_pos.2 hne]
  · simp [hf2, hD']
    have := abs_le.1 (key _ D' hc1.1 hc1.2 hD0' hD2')
    nlinarith [mul_self_pos.2 hne]

/-- The partial derivatives across the axis of the level with a birth. -/
theorem fderiv_height_sign (p : Space) :
    (p 1 ≠ 0 → 0 < p 1 * fderiv ℝ (height 1 (-1) 0) p (unitVec 1)) ∧
      (p 2 ≠ 0 → p 2 * fderiv ℝ (height 1 (-1) 0) p (unitVec 2) < 0) := by
  obtain ⟨D, hD0, hD2, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ D ≤ 2 ∧
      ∀ i, fderiv ℝ cutoff p (unitVec i) = -(D * p i / 512) := by
    refine ⟨deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024), smoothTransition.monotone.deriv_nonneg,
      Canon.deriv_smoothTransition_le_two _, fun i => ?_⟩
    have hN := (((hasStrictFDerivAt_norm_sq p).hasFDerivAt).mul_const (1024 : ℝ)⁻¹).const_sub 2
    have hd : HasFDerivAt cutoff _ p :=
      ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        (2 - ‖p‖ ^ 2 * (1024 : ℝ)⁻¹)).hasDerivAt.comp_hasFDerivAt p hN
    rw [hd.fderiv]
    simp [EuclideanSpace.inner_single_right, div_eq_mul_inv]
    ring
  have hz : ∀ i : Fin 3,
      |p 0 * D / 256| * (p i * p i) ≤ 1 * (p i * p i) ∨ fderiv ℝ cutoff p = 0 := by
    intro i
    rcases le_or_gt (‖p‖ ^ 2) 2048 with hp | hp
    · left
      refine mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)
      have h0 : |p 0| ≤ 46 := by
        refine abs_le_of_sq_le_sq ?_ (by norm_num)
        have := PiLp.norm_apply_le p 0
        rw [Real.norm_eq_abs] at this
        nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
      rw [abs_div, abs_mul, abs_of_nonneg hD0, abs_of_pos (by norm_num : (0 : ℝ) < 256),
        div_le_iff₀ (by norm_num : (0 : ℝ) < 256)]
      calc |p 0| * D ≤ 46 * 2 := by gcongr
        _ ≤ 1 * 256 := by norm_num
    · exact .inr (fderiv_cutoff_eq_zero (.inr hp))
  rw [(hasFDerivAt_height 1 (-1) 0 p).fderiv]
  constructor <;> intro hne
  · rcases hz 1 with h | h
    · simp [hD]
      nlinarith [mul_self_pos.2 hne, neg_abs_le (p 0 * D / 256)]
    · simp [h]
      nlinarith [mul_self_pos.2 hne]
  · rcases hz 2 with h | h
    · simp [hD]
      nlinarith [mul_self_pos.2 hne, le_abs_self (p 0 * D / 256)]
    · simp [h]
      nlinarith [mul_self_pos.2 hne]

/-- The partial derivatives across the axis of the tube's function. -/
theorem fderiv_tubeFun_sign (p : Space) :
    (p 1 ≠ 0 → 0 < p 1 * fderiv ℝ tubeFun p (unitVec 1)) ∧
      fderiv ℝ tubeFun p (unitVec 2) = -(2 * p 2) *
        (1 - axisCut (p 0) * sideCut (p 1) *
          smoothTransition (8 * tubeGap (p 0) (p 2) + 1 / 2)) := by
  have h : ∀ i, HasFDerivAt (fun q : Space => q i) (EuclideanSpace.proj i : Space →L[ℝ] ℝ) p :=
    fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  set c : ℝ → ℝ := fun u => cubic u - tubeProfile u
  have hc : DifferentiableAt ℝ c (p 0) := by
    have : Differentiable ℝ c := by unfold c cubic tubeProfile; fun_prop
    exact this _
  have hcd : HasDerivAt c (deriv c (p 0)) (p 0) := hc.hasDerivAt
  have hc0 : HasFDerivAt (fun q : Space => c (q 0)) _ p :=
    hcd.comp_hasFDerivAt_of_eq p (h 0) rfl
  have hgap : HasFDerivAt (fun q : Space => tubeGap (q 0) (q 2)) _ p := hc0.sub ((h 2).pow 2)
  have hη : HasFDerivAt (fun q : Space => axisCut (q 0)) _ p :=
    (contDiff_axisCut.differentiable (by simp) (p 0)).hasDerivAt.comp_hasFDerivAt_of_eq p (h 0) rfl
  have hξ : HasFDerivAt (fun q : Space => sideCut (q 1)) _ p :=
    (contDiff_sideCut.differentiable (by simp) (p 1)).hasDerivAt.comp_hasFDerivAt_of_eq p (h 1) rfl
  have hρ : HasFDerivAt (fun q : Space => ramp (tubeGap (q 0) (q 2))) _ p :=
    (hasDerivAt_ramp _).comp_hasFDerivAt p hgap
  have hd : HasFDerivAt tubeFun _ p :=
    (((contDiff_flat 1 (-1)).differentiable (by simp) p).hasFDerivAt).sub ((hη.mul hρ).mul hξ)
  rw [hd.fderiv]
  obtain ⟨hf1, hf2⟩ := fderiv_flat_unitVec p
  obtain ⟨D, hD0, hD2, hD⟩ := deriv_sideCut (p 1)
  refine ⟨fun hne => ?_, ?_⟩
  · simp [hf1, hD]
    have h1 : 0 ≤ axisCut (p 0) * ramp (tubeGap (p 0) (p 2)) * D :=
      mul_nonneg (mul_nonneg (smoothTransition.nonneg _) (ramp_nonneg _)) hD0
    nlinarith [mul_self_pos.2 hne, mul_nonneg h1 (mul_self_nonneg (p 1))]
  · simp [hf2, c]
    ring

/-! ### The axis -/

/-- The tube is small compared with the level at the bend. -/
theorem tubeGap_zero_bounds (u : ℝ) :
    (u ≤ 1 / 16 → tubeGap u 0 < -(1 / 16)) ∧ (1 / 2 ≤ u → 1 / 16 < tubeGap u 0) := by
  simp only [tubeGap, cubic, tubeProfile]
  constructor <;> intro h
  · rcases le_total u 0 with h0 | h0
    · nlinarith [sq_nonneg u, mul_nonpos_of_nonpos_of_nonneg h0 (add_nonneg (sq_nonneg (u - 1))
        zero_le_two)]
    · nlinarith [sq_nonneg u]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (u - 1)), sq_nonneg (u - 1)]

/-- Where both cut-offs are not both one and the rounding is felt, the rounded union is
positive. -/
theorem rounded_pos (p : Space) (hcut : axisCut (p 0) * sideCut (p 1) < 1)
    (hr : 0 < ramp (tubeGap (p 0) (p 2))) :
    0 < flat 1 (-1) p - ramp (tubeGap (p 0) (p 2)) := by
  have hgap : -(1 / 16) < tubeGap (p 0) (p 2) := by
    by_contra! h
    rw [ramp_eq_zero h] at hr
    exact lt_irrefl _ hr
  have hle := ramp_le (tubeGap (p 0) (p 2))
  have hq : 2 ≤ tubeQ p := by
    by_contra! hq
    simp only [tubeQ, tubeProfile] at hq
    have h0 : p 0 ^ 2 ≤ 36 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 0 - 1)]
    have h1 : p 1 ^ 2 ≤ 400 := by nlinarith [sq_nonneg (p 0 - 1)]
    rw [axisCut_eq_one h0, sideCut_eq_one h1] at hcut
    norm_num at hcut
  have hflat : flat 1 (-1) p = tubeQ p + tubeGap (p 0) (p 2) := by
    simp only [flat_eq, tubeQ, tubeGap]; ring
  rcases le_total 0 (tubeGap (p 0) (p 2)) with h | h
  · rw [max_eq_right h] at hle; linarith
  · rw [max_eq_left h] at hle; linarith

/-- The cut-off does not change the sign of the rounded union. -/
theorem tubeFun_sign (p : Space) :
    (tubeFun p < 0 ↔ flat 1 (-1) p - ramp (tubeGap (p 0) (p 2)) < 0) ∧
      (tubeFun p = 0 ↔ flat 1 (-1) p - ramp (tubeGap (p 0) (p 2)) = 0) := by
  have h1 : 0 ≤ axisCut (p 0) * sideCut (p 1) ∧ axisCut (p 0) * sideCut (p 1) ≤ 1 :=
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  have e : tubeFun p = flat 1 (-1) p -
      axisCut (p 0) * sideCut (p 1) * ramp (tubeGap (p 0) (p 2)) := by
    unfold tubeFun; ring
  rcases h1.2.eq_or_lt with h | h
  · rw [e, h, one_mul]; exact ⟨Iff.rfl, Iff.rfl⟩
  rcases (ramp_nonneg (tubeGap (p 0) (p 2))).eq_or_lt with hr | hr
  · rw [e, ← hr, mul_zero]; exact ⟨Iff.rfl, Iff.rfl⟩
  have hpos := rounded_pos p h hr
  have : 0 < tubeFun p := by
    rw [e]
    nlinarith [mul_le_of_le_one_left (ramp_nonneg (tubeGap (p 0) (p 2))) h1.2]
  exact ⟨iff_of_false this.not_gt hpos.not_gt, iff_of_false this.ne' hpos.ne'⟩

/-- The partial derivative along the axis, read off the restriction to the axis. -/
theorem fderiv_unitVec_zero_eq {F : Space → ℝ} {u d : ℝ} (hF : DifferentiableAt ℝ F (axisPoint u))
    {f : ℝ → ℝ} (hf : HasDerivAt f d u) (he : ∀ᶠ x in 𝓝 u, F (axisPoint x) = f x) :
    fderiv ℝ F (axisPoint u) (unitVec 0) = d := by
  have hline : HasDerivAt axisPoint (unitVec 0) u := by
    have := (hasDerivAt_id u).smul_const (unitVec 0)
    simp only [one_smul] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    ext i; fin_cases i <;> simp [axisPoint]
  exact (hF.hasFDerivAt.comp_hasDerivAt u hline).unique (hf.congr_of_eventuallyEq he)

/-- A function with signed partial derivatives across the axis and simple zeros on it has zero as
a regular value. -/
theorem fderiv_ne_zero_of_axis {F : Space → ℝ} {p : Space} (h0 : F p = 0)
    (h1 : p 1 ≠ 0 → fderiv ℝ F p (unitVec 1) ≠ 0) (h2 : p 2 ≠ 0 → fderiv ℝ F p (unitVec 2) ≠ 0)
    (haxis : ∀ u, F (axisPoint u) = 0 → fderiv ℝ F (axisPoint u) (unitVec 0) ≠ 0) :
    fderiv ℝ F p ≠ 0 := by
  intro h
  have e1 : p 1 = 0 := by by_contra hne; exact h1 hne (by simp [h])
  have e2 : p 2 = 0 := by by_contra hne; exact h2 hne (by simp [h])
  have e : p = axisPoint (p 0) := by ext i; fin_cases i <;> simp [axisPoint, e1, e2]
  exact haxis (p 0) (e ▸ h0) (by rw [← e]; simp [h])

/-- The derivative of a cubic with a root at `u`. -/
theorem hasDerivAt_linear_mul (r : ℝ) {B : ℝ → ℝ} {u : ℝ} (hu : u = r)
    (hB : DifferentiableAt ℝ B u) : HasDerivAt (fun x => (x - r) * B x) (B u) u := by
  refine (((hasDerivAt_id u).sub_const r).mul hB.hasDerivAt).congr_deriv ?_
  simp [hu]

/-- The convex combination of two functions. -/
def interp (F₀ F₁ : Space → ℝ) (z : ℝ × Space) : ℝ := (1 - z.1) * F₀ z.2 + z.1 * F₁ z.2

/-- The convex combination is smooth. -/
theorem contDiff_interp {F₀ F₁ : Space → ℝ} (h₀ : ContDiff ℝ ∞ F₀) (h₁ : ContDiff ℝ ∞ F₁) :
    ContDiff ℝ ∞ (interp F₀ F₁) := by
  unfold interp; fun_prop

/-- The derivative of the convex combination. -/
theorem fderiv_interp {F₀ F₁ : Space → ℝ} {p : Space} (h₀ : DifferentiableAt ℝ F₀ p)
    (h₁ : DifferentiableAt ℝ F₁ p) (s : ℝ) (x : Space) :
    fderiv ℝ (fun q => interp F₀ F₁ (s, q)) p x =
      (1 - s) * fderiv ℝ F₀ p x + s * fderiv ℝ F₁ p x := by
  have hd : HasFDerivAt (fun q => interp F₀ F₁ (s, q)) _ p :=
    ((h₀.hasFDerivAt.const_mul (1 - s)).add (h₁.hasFDerivAt.const_mul s))
  rw [hd.fderiv]
  simp

/-- Outside a central interval the cubics and the cubic of the level have the sign of `u`. -/
theorem cubic_signs {u : ℝ} (hu : 5 ≤ |u|) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < u * cubic u ∧ 0 < u * rootCubic s u := by
  obtain ⟨h3, h3'⟩ := sqrt_three_bounds
  obtain ⟨hs0, hs1⟩ := hs
  have hne : u ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
  refine ⟨?_, ?_⟩
  · rw [cubic]; nlinarith [mul_self_pos.2 hne, sq_nonneg (u ^ 2)]
  · rw [rootCubic]
    rcases le_or_gt 0 u with hp | hn
    · rw [abs_of_nonneg hp] at hu
      refine mul_pos (by linarith) (div_pos (mul_pos (mul_pos ?_ ?_) ?_) three_pos) <;> nlinarith
    · rw [abs_of_neg hn] at hu
      refine mul_pos_of_neg_of_neg hn (div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ?_ ?_) ?_) three_pos) <;> nlinarith

/-- A cubic of the family restricted to the axis. -/
theorem cubicFun_axisPoint (s u : ℝ) : cubicFun s (axisPoint u) =
    (1 - axisCut u) * cubic u + axisCut u * rootCubic s u := by
  simp [cubicFun, flat_eq, axisPoint, sideCut_eq_one]
  ring

/-- Near a small `u` a cubic of the family is the moving cubic on the axis. -/
theorem eventually_cubicFun_axisPoint (s : ℝ) {u : ℝ} (hu : |u| < 5) :
    ∀ᶠ x in 𝓝 u, cubicFun s (axisPoint x) = rootCubic s x := by
  filter_upwards [(continuous_abs.tendsto u).eventually (eventually_lt_nhds hu)] with x hx
  rw [cubicFun_axisPoint, axisCut_eq_one (by nlinarith [sq_abs x, abs_nonneg x])]
  ring

/-- Zero is a regular value along the cubic family. -/
theorem cubicFun_regular {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : Space} (h0 : cubicFun s p = 0) :
    fderiv ℝ (cubicFun s) p ≠ 0 := by
  obtain ⟨h1, h2⟩ := fderiv_cubicFun_sign hs p
  refine fderiv_ne_zero_of_axis h0 (fun h e => by simpa [e] using h1 h)
    (fun h e => by simpa [e] using h2 h) fun u hu => ?_
  have hd : DifferentiableAt ℝ (cubicFun s) (axisPoint u) := differentiable_cubicFun s _
  by_cases hbig : 5 ≤ |u|
  · exfalso
    obtain ⟨hc, hr⟩ := cubic_signs hbig hs
    rw [cubicFun_axisPoint] at hu
    have hη : axisCut u ∈ Icc (0 : ℝ) 1 :=
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have := convex_Ioi (0 : ℝ) hc hr (sub_nonneg.2 hη.2) hη.1 (sub_add_cancel _ _)
    simp only [mem_Ioi, smul_eq_mul] at this
    nlinarith [congrArg (u * ·) hu]
  push Not at hbig
  rw [(eventually_cubicFun_axisPoint s hbig).self_of_nhds] at hu
  obtain ⟨h3, h3'⟩ := sqrt_three_bounds
  obtain ⟨hs0, hs1⟩ := hs
  set a := -√3 * (1 - s) with ha
  set b := s / 2 with hb
  set d := √3 * (1 - s) + 3 * s / 2 with hd'
  have hab : a < b := by nlinarith
  have hbd : b < d := by nlinarith
  have hkey : ∀ r r₁ r₂ : ℝ, (∀ x, rootCubic s x = (x - r) * ((x - r₁) * (x - r₂) / 3)) →
      u = r → u ≠ r₁ → u ≠ r₂ → fderiv ℝ (cubicFun s) (axisPoint u) (unitVec 0) ≠ 0 := by
    intro r r₁ r₂ hf hur h1 h2
    rw [fderiv_unitVec_zero_eq hd (hasDerivAt_linear_mul r hur
      (B := fun x => (x - r₁) * (x - r₂) / 3) (by fun_prop))
      ((eventually_cubicFun_axisPoint s hbig).mono fun x hx => hx.trans (hf x))]
    simp [sub_ne_zero, h1, h2]
  rcases mul_eq_zero.1 ((div_eq_zero_iff.1 hu).resolve_right three_ne_zero) with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact hkey a b d (fun x => by rw [rootCubic, ha, hb, hd']; ring) (sub_eq_zero.1 h)
        (by linarith [sub_eq_zero.1 h]) (by linarith [sub_eq_zero.1 h])
    · exact hkey b a d (fun x => by rw [rootCubic, ha, hb, hd']; ring) (sub_eq_zero.1 h)
        (by linarith [sub_eq_zero.1 h]) (by linarith [sub_eq_zero.1 h])
  · exact hkey d a b (fun x => by rw [rootCubic, ha, hb, hd']; ring) (sub_eq_zero.1 h)
      (by linarith [sub_eq_zero.1 h]) (by linarith [sub_eq_zero.1 h])

/-- Zero is a regular value between the level with a birth and the first cubic. -/
theorem interp_height_regular {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : Space}
    (h0 : interp (height 1 (-1) 0) (cubicFun 0) (s, p) = 0) :
    fderiv ℝ (fun q => interp (height 1 (-1) 0) (cubicFun 0) (s, q)) p ≠ 0 := by
  have hs0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdh := (contDiff_height 1 (-1) 0).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hdc := differentiable_cubicFun 0
  obtain ⟨a1, a2⟩ := fderiv_height_sign p
  obtain ⟨b1, b2⟩ := fderiv_cubicFun_sign hs0 p
  refine fderiv_ne_zero_of_axis (F := fun q => interp _ _ (s, q)) h0 (fun h e => ?_)
    (fun h e => ?_) fun u hu => ?_
  · rw [fderiv_interp (hdh p) (hdc p)] at e
    have := convex_Ioi (0 : ℝ) (a1 h) (b1 h) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
    simp only [mem_Ioi, smul_eq_mul] at this
    nlinarith [congrArg (p 1 * ·) e]
  · rw [fderiv_interp (hdh p) (hdc p)] at e
    have := convex_Iio (0 : ℝ) (a2 h) (b2 h) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
    simp only [mem_Iio, smul_eq_mul] at this
    nlinarith [congrArg (p 2 * ·) e]
  · have hval : ∀ x : ℝ, interp (height 1 (-1) 0) (cubicFun 0) (s, axisPoint x) =
        cubic x - 2 * x * ((1 - s) * cutoff (axisPoint x) + s * axisCut x) := fun x => by
      rw [interp, cubicFun_axisPoint]
      simp only [height, coeff, cubic, rootCubic, axisPoint]
      simp
      linear_combination (s * axisCut x * x / 3) * -(Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num))
    have hm : ∀ x : ℝ, (1 - s) * cutoff (axisPoint x) + s * axisCut x ∈ Icc (0 : ℝ) 1 := fun x =>
      convex_Icc 0 1 (cutoff_mem_Icc _) ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
        (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
    by_cases hbig : 5 ≤ |u|
    · exfalso
      rw [hval] at hu
      obtain ⟨hm0, hm1⟩ := hm u
      have hu2 : 25 ≤ u ^ 2 := by nlinarith [sq_abs u]
      have : u ^ 2 * (u ^ 2 / 3 + 1 -
          2 * ((1 - s) * cutoff (axisPoint u) + s * axisCut u)) = 0 := by
        simp only [cubic] at hu
        linear_combination u * hu
      rcases mul_eq_zero.1 this with h | h <;> linarith
    push Not at hbig
    have hev : ∀ᶠ x in 𝓝 u, interp (height 1 (-1) 0) (cubicFun 0) (s, axisPoint x) =
        x ^ 3 / 3 - x := by
      filter_upwards [(continuous_abs.tendsto u).eventually (eventually_lt_nhds hbig)] with x hx
      have hx2 : x ^ 2 ≤ 25 := by nlinarith [sq_abs x, abs_nonneg x]
      rw [hval, axisCut_eq_one (by linarith), cutoff_eq_one (by
        simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; linarith), cubic]
      ring
    rw [fderiv_unitVec_zero_eq (F := fun q => interp (height 1 (-1) 0) (cubicFun 0) (s, q))
      (((hdh _).const_mul (1 - s)).add ((hdc _).const_mul s))
      (((hasDerivAt_pow 3 u).div_const 3).sub (hasDerivAt_id u)) hev]
    intro e
    have h0' := hev.self_of_nhds
    rw [hu] at h0'
    have h1 : u * (u ^ 2 / 3 - 1) = 0 := by linear_combination -h0'
    norm_num at e
    rcases mul_eq_zero.1 h1 with h | h
    · rw [h] at e; norm_num at e
    · linarith

/-- The tube's function on the axis, away from a central interval, has the sign of `u`. -/
theorem tubeFun_axis_sign {u : ℝ} (hu : 5 ≤ |u|) : 0 < u * tubeFun (axisPoint u) := by
  have hη : 0 ≤ axisCut u ∧ axisCut u ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hne : u ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
  have e : tubeFun (axisPoint u) = cubic u - axisCut u * ramp (tubeGap u 0) := by
    simp [tubeFun, flat_eq, axisPoint, sideCut_eq_one]
  rw [e]
  rcases le_or_gt 0 u with hp | hn
  · rw [abs_of_nonneg hp] at hu
    have hg := (tubeGap_zero_bounds u).2 (by linarith)
    rw [ramp_eq_self hg.le]
    refine mul_pos (by linarith) ?_
    have h1 : axisCut u * tubeGap u 0 ≤ tubeGap u 0 :=
      mul_le_of_le_one_left (by linarith) hη.2
    simp only [tubeGap, tubeProfile] at h1 ⊢
    nlinarith [sq_nonneg (u - 5)]
  · rw [ramp_eq_zero ((tubeGap_zero_bounds u).1 (by linarith)).le, mul_zero, sub_zero]
    exact (cubic_signs hu ⟨zero_le_one, le_rfl⟩).1

/-- Zero is a regular value between the last cubic and the tube's function. -/
theorem interp_tubeFun_regular {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : Space}
    (h0 : interp (cubicFun 1) tubeFun (s, p) = 0) :
    fderiv ℝ (fun q => interp (cubicFun 1) tubeFun (s, q)) p ≠ 0 := by
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hdc := differentiable_cubicFun 1
  have hdt := contDiff_tubeFun.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  obtain ⟨a1, a2⟩ := fderiv_cubicFun_sign h1I p
  obtain ⟨b1, b2⟩ := fderiv_tubeFun_sign p
  intro e
  have e' : ∀ x, (1 - s) * fderiv ℝ (cubicFun 1) p x + s * fderiv ℝ tubeFun p x = 0 := fun x => by
    rw [← fderiv_interp (hdc p) (hdt p), e]; rfl
  have hv : p 1 = 0 := by
    by_contra h
    have := convex_Ioi (0 : ℝ) (a1 h) (b1 h) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
    simp only [mem_Ioi, smul_eq_mul] at this
    nlinarith [congrArg (p 1 * ·) (e' (unitVec 1))]
  by_cases hw : p 2 = 0
  · -- on the axis
    have ep : p = axisPoint (p 0) := by ext i; fin_cases i <;> simp [axisPoint, hv, hw]
    generalize hu : p 0 = u at ep
    subst ep
    clear hu a1 a2 b1 b2 e' hv hw
    have hval : ∀ x : ℝ, interp (cubicFun 1) tubeFun (s, axisPoint x) =
        (1 - s) * cubicFun 1 (axisPoint x) + s * tubeFun (axisPoint x) := fun _ => rfl
    by_cases hbig : 5 ≤ |u|
    · obtain ⟨hc, hr⟩ := cubic_signs hbig h1I
      have hη : axisCut u ∈ Icc (0 : ℝ) 1 :=
        ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
      have hcub : 0 < u * cubicFun 1 (axisPoint u) := by
        rw [cubicFun_axisPoint]
        have := convex_Ioi (0 : ℝ) hc hr (sub_nonneg.2 hη.2) hη.1 (sub_add_cancel _ _)
        simp only [mem_Ioi, smul_eq_mul] at this
        linarith
      have := convex_Ioi (0 : ℝ) hcub (tubeFun_axis_sign hbig) (sub_nonneg.2 hs.2) hs.1
        (sub_add_cancel _ _)
      simp only [mem_Ioi, smul_eq_mul] at this
      nlinarith [congrArg (u * ·) ((hval u).symm.trans h0)]
    push Not at hbig
    have hd : DifferentiableAt ℝ (fun q => interp (cubicFun 1) tubeFun (s, q)) (axisPoint u) :=
      ((hdc _).const_mul (1 - s)).add ((hdt _).const_mul s)
    have hsmall : ∀ x : ℝ, |x| < 5 → axisCut x = 1 := fun x hx =>
      axisCut_eq_one (by nlinarith [sq_abs x, abs_nonneg x])
    have hr : ∀ x : ℝ, rootCubic 1 x = x * (x - 1 / 2) * (x - 3 / 2) / 3 := fun x => by
      simp [rootCubic]
    have htube : ∀ x : ℝ, |x| < 5 → tubeFun (axisPoint x) = cubic x - ramp (tubeGap x 0) :=
      fun x hx => by simp [tubeFun, flat_eq, axisPoint, sideCut_eq_one, hsmall x hx]
    have hnear : ∀ᶠ x in 𝓝 u, |x| < 5 :=
      (continuous_abs.tendsto u).eventually (eventually_lt_nhds hbig)
    have hgc : Continuous fun x => tubeGap x 0 := by unfold tubeGap cubic tubeProfile; fun_prop
    rcases lt_or_ge (tubeGap u 0) (-(1 / 16)) with hlow | hlow
    · have hev : ∀ᶠ x in 𝓝 u, interp (cubicFun 1) tubeFun (s, axisPoint x) = (x - 0) *
          ((1 - s) * ((x - 1 / 2) * (x - 3 / 2) / 3) + s * (x ^ 2 / 3 + 1)) := by
        filter_upwards [hnear, (hgc.tendsto u).eventually (eventually_lt_nhds hlow)] with x hx hg
        rw [hval, (eventually_cubicFun_axisPoint 1 hx).self_of_nhds, htube x hx, hr,
          ramp_eq_zero hg.le, cubic]
        ring
      have hu2 : u < 1 / 2 := by
        by_contra! h
        linarith [(tubeGap_zero_bounds u).2 h]
      have hB : 0 < (1 - s) * ((u - 1 / 2) * (u - 3 / 2) / 3) + s * (u ^ 2 / 3 + 1) := by
        have := convex_Ioi (0 : ℝ) (show 0 < (u - 1 / 2) * (u - 3 / 2) / 3 by nlinarith)
          (show 0 < u ^ 2 / 3 + 1 by positivity) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
        simpa using this
      have hu0 : u = 0 := by
        have := hev.self_of_nhds.symm.trans h0
        simpa using (mul_eq_zero.1 this).resolve_right hB.ne'
      have := fderiv_unitVec_zero_eq hd (hasDerivAt_linear_mul 0 hu0
        (B := fun x => (1 - s) * ((x - 1 / 2) * (x - 3 / 2) / 3) + s * (x ^ 2 / 3 + 1))
        (by fun_prop)) hev
      rw [e] at this
      exact hB.ne this
    rcases lt_or_ge (1 / 16) (tubeGap u 0) with hhigh | hhigh
    · have hu16 : 1 / 16 < u := by
        by_contra! h
        linarith [(tubeGap_zero_bounds u).1 h]
      set C : ℝ → ℝ := fun x => (1 - s) * (x / 3) + s
      have hev : ∀ᶠ x in 𝓝 u, interp (cubicFun 1) tubeFun (s, axisPoint x) =
          (x - 1 / 2) * ((x - 3 / 2) * C x) := by
        filter_upwards [hnear, (hgc.tendsto u).eventually (eventually_gt_nhds hhigh)] with x hx hg
        rw [hval, (eventually_cubicFun_axisPoint 1 hx).self_of_nhds, htube x hx, hr,
          ramp_eq_self hg.le]
        simp only [C, tubeGap, tubeProfile]
        ring
      have hC : 0 < C u := by
        have := convex_Ioi (0 : ℝ) (show 0 < u / 3 by linarith) (zero_lt_one' ℝ)
          (sub_nonneg.2 hs.2) hs.1
          (sub_add_cancel _ _)
        simpa [C] using this
      rcases mul_eq_zero.1 (hev.self_of_nhds.symm.trans h0) with h | h
      · have hu' := sub_eq_zero.1 h
        have := fderiv_unitVec_zero_eq hd (hasDerivAt_linear_mul (1 / 2) hu'
          (B := fun x => (x - 3 / 2) * C x) (by fun_prop)) hev
        rw [e] at this
        have hlt : (u - 3 / 2) * C u < 0 := mul_neg_of_neg_of_pos (by linarith) hC
        exact hlt.ne this.symm
      · have hu' := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hC.ne')
        have := fderiv_unitVec_zero_eq hd (hasDerivAt_linear_mul (3 / 2) hu'
          (B := fun x => (x - 1 / 2) * C x) (by fun_prop))
          (hev.mono fun x hx => hx.trans (by ring))
        rw [e] at this
        have hlt : 0 < (u - 1 / 2) * C u := mul_pos (by linarith) hC
        exact hlt.ne this
    · -- the rounded corner lies off the axis
      have hu16 : 1 / 16 < u := by
        by_contra! h
        linarith [(tubeGap_zero_bounds u).1 h]
      have hu2 : u < 1 / 2 := by
        by_contra! h
        linarith [(tubeGap_zero_bounds u).2 h]
      have h1 : 0 < cubicFun 1 (axisPoint u) := by
        rw [(eventually_cubicFun_axisPoint 1 hbig).self_of_nhds, hr]
        nlinarith [mul_pos (show (0 : ℝ) < u by linarith)
          (mul_pos (show (0 : ℝ) < 1 / 2 - u by linarith) (show (0 : ℝ) < 3 / 2 - u by linarith))]
      have h2 : 0 < tubeFun (axisPoint u) := by
        rw [htube u hbig]
        have := monotone_ramp hhigh
        rw [ramp_eq_self le_rfl] at this
        have : u ≤ cubic u := by unfold cubic; nlinarith [pow_pos (show (0 : ℝ) < u by linarith) 3]
        linarith
      have := convex_Ioi (0 : ℝ) h1 h2 (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
      simp only [mem_Ioi, smul_eq_mul] at this
      exact this.ne' ((hval u).symm.trans h0)
  · -- off the axis the derivative along `w` can vanish at `s = 1` only
    have hfac : 0 ≤ 1 - axisCut (p 0) * sideCut (p 1) *
        smoothTransition (8 * tubeGap (p 0) (p 2) + 1 / 2) :=
      sub_nonneg.2 (mul_le_one₀ (mul_le_one₀ (smoothTransition.le_one _)
        (smoothTransition.nonneg _) (smoothTransition.le_one _)) (smoothTransition.nonneg _)
        (smoothTransition.le_one _))
    have he2 := congrArg (p 2 * ·) (e' (unitVec 2))
    simp only [b2, mul_zero] at he2
    set K := 1 - axisCut (p 0) * sideCut (p 1) *
      smoothTransition (8 * tubeGap (p 0) (p 2) + 1 / 2) with hK
    have hs1 : s = 1 := by
      by_contra h
      have : s < 1 := lt_of_le_of_ne hs.2 h
      nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 this) (a2 hw),
        mul_nonneg (mul_nonneg hs.1 (mul_self_nonneg (p 2))) hfac]
    subst hs1
    have hK0 : K = 0 := by
      have h2 : p 2 * p 2 * K = 0 := by linear_combination -he2 / 2
      exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hw hw)
    have h0' : tubeFun p = 0 := by simpa [interp] using h0
    have hcut : axisCut (p 0) * sideCut (p 1) = 1 ∧
        smoothTransition (8 * tubeGap (p 0) (p 2) + 1 / 2) = 1 := by
      have hc1 : axisCut (p 0) * sideCut (p 1) ≤ 1 :=
        mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
          (smoothTransition.le_one _)
      have hc2 := smoothTransition.le_one (8 * tubeGap (p 0) (p 2) + 1 / 2)
      have hc0 : 0 ≤ axisCut (p 0) * sideCut (p 1) :=
        mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
      constructor <;>
        nlinarith [smoothTransition.nonneg (8 * tubeGap (p 0) (p 2) + 1 / 2)]
    have hgap : 1 / 16 ≤ tubeGap (p 0) (p 2) := by
      linarith [smoothTransition.eq_one_iff_one_le.1 hcut.2]
    have hη : axisCut (p 0) = 1 := by
      have hs1 : sideCut (p 1) = 1 := sideCut_eq_one (by rw [hv]; norm_num)
      simpa [hs1] using hcut.1
    have hval : tubeFun p = tubeProfile (p 0) := by
      rw [tubeFun, hη, sideCut_eq_one (show p 1 ^ 2 ≤ 400 by rw [hv]; norm_num),
        ramp_eq_self hgap, flat_eq, hv, tubeGap]
      ring
    have hd0 : fderiv ℝ tubeFun p (unitVec 0) = 2 * (p 0 - 1) := by
      have hpu : p 0 ^ 2 < 36 := by
        have := hval.symm.trans h0'
        simp only [tubeProfile] at this
        nlinarith [sq_nonneg (p 0 - 2)]
      have hev : ∀ᶠ q in 𝓝 p, tubeFun q = flat 1 (-1) q - ramp (tubeGap (q 0) (q 2)) := by
        filter_upwards
          [(((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.pow 2).tendsto
            p).eventually
            (eventually_lt_nhds hpu),
          (((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous.pow 2).tendsto
            p).eventually
            (eventually_lt_nhds (show p 1 ^ 2 < 400 by rw [hv]; norm_num))] with q hq0 hq1
        rw [tubeFun, axisCut_eq_one (show q 0 ^ 2 ≤ 36 from hq0.le),
          sideCut_eq_one (show q 1 ^ 2 ≤ 400 from hq1.le)]
        ring
      rw [Filter.EventuallyEq.fderiv_eq hev]
      have h : ∀ i, HasFDerivAt (fun q : Space => q i) (EuclideanSpace.proj i : Space →L[ℝ] ℝ) p :=
    fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
      have hcu := ((h 0).pow 3).mul_const (3 : ℝ)⁻¹ |>.add (h 0)
      have hgapd : HasFDerivAt (fun q : Space => tubeGap (q 0) (q 2)) _ p :=
        (hcu.sub ((((h 0).sub_const 1).pow 2).sub_const (1 / 4))).sub ((h 2).pow 2)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun q => by
            simp [tubeGap, cubic, tubeProfile, div_eq_mul_inv])
      have hfl : HasFDerivAt (flat 1 (-1)) _ p :=
        (hcu.add (((h 1).pow 2).sub ((h 2).pow 2))).congr_of_eventuallyEq
          (Eventually.of_forall fun q => by simp [flat_eq, cubic, div_eq_mul_inv])
      have hd : HasFDerivAt (fun q : Space => flat 1 (-1) q - ramp (tubeGap (q 0) (q 2))) _ p :=
        hfl.sub ((hasDerivAt_ramp _).comp_hasFDerivAt p hgapd)
      rw [hd.fderiv]
      simp [hv]
      rw [show (8 * tubeGap (p 0) (p 2) + 2⁻¹).smoothTransition = 1 by simpa using hcut.2]
      ring
    have := e' (unitVec 0)
    rw [hd0] at this
    have hp0 : p 0 = 1 := by linarith
    rw [hval, hp0, tubeProfile] at h0'
    norm_num at h0'

/-- Outside the ball of radius `46` the functions are the level without a birth. -/
theorem eq_flat_of_lt_norm {p : Space} (hp : 46 < ‖p‖) :
    height 1 (-1) 0 p = flat 1 (-1) p ∧ (∀ s, cubicFun s p = flat 1 (-1) p) ∧
      tubeFun p = flat 1 (-1) p := by
  have hn : 2116 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    have : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith
  refine ⟨height_zero_eq_flat _ _ (by nlinarith), fun s => ?_, ?_⟩
  · by_cases h0 : 72 ≤ p 0 ^ 2
    · simp [cubicFun, axisCut_eq_zero h0]
    by_cases h1 : 800 ≤ p 1 ^ 2
    · simp [cubicFun, sideCut_eq_zero h1]
    simp [cubicFun, sideCut_eq_zero (show 800 ≤ p 2 ^ 2 by linarith [not_le.1 h0, not_le.1 h1])]
  · by_cases h0 : 72 ≤ p 0 ^ 2
    · simp [tubeFun, axisCut_eq_zero h0]
    by_cases h1 : 800 ≤ p 1 ^ 2
    · simp [tubeFun, sideCut_eq_zero h1]
    have : tubeGap (p 0) (p 2) ≤ -(1 / 16) := by
      simp only [tubeGap, cubic, tubeProfile]
      obtain ⟨hl, hr⟩ := abs_le.1 (abs_le_of_sq_le_sq
        (show p 0 ^ 2 ≤ (17 / 2 : ℝ) ^ 2 by linarith [not_le.1 h0]) (by norm_num))
      nlinarith [not_le.1 h0, not_le.1 h1, sq_nonneg (p 0 - 1)]
    simp [tubeFun, ramp_eq_zero this]

/-- **A birth of different signs is a tube along an unknotted arc.** A smooth isotopy of space,
the identity outside the ball of radius `47`, carries the negative and zero sets of the level
with a birth onto those of the level joined with the tube. -/
theorem exists_isotopy_height_tubeFun :
    ∃ ψ χ : ℝ → Space → Space, ContDiff ℝ ∞ (uncurry ψ) ∧ ContDiff ℝ ∞ (uncurry χ) ∧
      (∀ p, ψ 0 p = p) ∧ (∀ t p, χ t (ψ t p) = p) ∧ (∀ t p, ψ t (χ t p) = p) ∧
      (∀ t p, 47 ≤ ‖p‖ → ψ t p = p) ∧
      ∀ p, (tubeFun (ψ 1 p) < 0 ↔ height 1 (-1) 0 p < 0) ∧
        (tubeFun (ψ 1 p) = 0 ↔ height 1 (-1) 0 p = 0) := by
  have hc : ∀ s : ℝ, ContDiff ℝ ∞ (cubicFun s) := fun s =>
    contDiff_cubicFun.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨ψA, χA, hA1, hA2, hA0, hAl, hAr, hAf, hAs⟩ := exists_isotopy_of_regular_family
    (contDiff_interp (contDiff_height 1 (-1) 0) (hc 0)) (R := 46) (by norm_num)
    (fun s p hp => by
      obtain ⟨a, b, -⟩ := eq_flat_of_lt_norm hp
      simp [interp, a, b]; ring) fun s hs p h => interp_height_regular hs h
  obtain ⟨ψB, χB, hB1, hB2, hB0, hBl, hBr, hBf, hBs⟩ := exists_isotopy_of_regular_family
    contDiff_cubicFun (R := 46) (by norm_num)
    (fun s p hp => by simp [(eq_flat_of_lt_norm hp).2.1]) fun s hs p h => cubicFun_regular hs h
  obtain ⟨ψC, χC, hC1, hC2, hC0, hCl, hCr, hCf, hCs⟩ := exists_isotopy_of_regular_family
    (contDiff_interp (hc 1) contDiff_tubeFun) (R := 46) (by norm_num)
    (fun s p hp => by
      obtain ⟨-, b, c⟩ := eq_flat_of_lt_norm hp
      simp [interp, c, b]; ring) fun s hs p h => interp_tubeFun_regular hs h
  refine ⟨fun t p => ψC t (ψB t (ψA t p)), fun t p => χA t (χB t (χC t p)), ?_, ?_, fun p => ?_,
    fun t p => ?_, fun t p => ?_, fun t p hp => ?_, fun p => ?_⟩
  · exact hC1.comp (contDiff_fst.prodMk (hB1.comp (contDiff_fst.prodMk hA1)))
  · exact hA2.comp (contDiff_fst.prodMk (hB2.comp (contDiff_fst.prodMk hC2)))
  · simp [hA0, hB0, hC0]
  · simp [hCl, hBl, hAl]
  · simp [hAr, hBr, hCr]
  · have h47 : (46 : ℝ) + 1 ≤ ‖p‖ := by linarith
    simp [hAf t p h47, hBf t p h47, hCf t p h47]
  · obtain ⟨a1, a2⟩ := hAs p
    obtain ⟨b1, b2⟩ := hBs (ψA 1 p)
    obtain ⟨c1, c2⟩ := hCs (ψB 1 (ψA 1 p))
    simp only [interp, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add] at a1 a2 c1 c2
    exact ⟨(c1.trans b1).trans a1, (c2.trans b2).trans a2⟩

end Bridge.HeegaardStable

end
