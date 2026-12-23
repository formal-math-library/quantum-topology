/-
The height and its field on the model of a solid torus in space.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The model height of a solid torus

On space, with period `2π` in the first coordinate, the height `(2 - cos y₀ + y₁² + y₂²) / 8` has
a minimum at the origin and a saddle of index one half a period away. A periodic field increases it
elsewhere, points away from the axis, and is linear in two explicit normal forms of the height.

## Main definitions and results

* `Bridge.modelHeight`, `Bridge.modelField`: the height and the field;
* `Bridge.modelField_pos`: the field increases the height;
* `Bridge.modelHeight_eq_sum`, `Bridge.fderiv_axisChart_modelField`: the normal forms.
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Bridge

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth function of the cosine which is its absolute value from `1 / 2` on. -/
def cosWeight (c : ℝ) : ℝ := c * (2 * smoothTransition (c + 1 / 2) - 1)

/-- One more than the weight is at least one half. -/
theorem half_le_one_add_cosWeight (c : ℝ) : 1 / 2 ≤ 1 + cosWeight c := by
  have h₀ := smoothTransition.nonneg (c + 1 / 2)
  have h₁ := smoothTransition.le_one (c + 1 / 2)
  unfold cosWeight
  rcases le_or_gt c (-(1 / 2)) with hc | hc
  · rw [smoothTransition.zero_of_nonpos (by linarith)]
    linarith
  rcases le_or_gt (1 / 2) c with hc' | hc'
  · rw [smoothTransition.one_of_one_le (by linarith)]
    linarith
  nlinarith

/-- From `1 / 2` on the weight is the absolute value. -/
theorem cosWeight_eq_abs {c : ℝ} (hc : 1 / 2 ≤ |c|) : cosWeight c = |c| := by
  unfold cosWeight
  rcases le_abs.1 hc with h | h
  · rw [smoothTransition.one_of_one_le (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [smoothTransition.zero_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

/-- The height of the model. -/
def modelHeight (y : E3) : ℝ := (2 - cos (y 0) + radialSq y) / 8

/-- The speed along the axis. -/
def axisSpeed (s : ℝ) : ℝ := 2 * sin s / (1 + cosWeight (cos s))

/-- The field of the model. -/
def modelField (y : E3) : E3 :=
  y + (axisSpeed (y 0) - y 0) • EuclideanSpace.single 0 1

/-- The field in coordinates. -/
theorem modelField_apply (y : E3) :
    modelField y 0 = axisSpeed (y 0) ∧ modelField y 1 = y 1 ∧ modelField y 2 = y 2 := by
  simp [modelField]

/-- The height is smooth. -/
theorem contDiff_modelHeight : ContDiff ℝ ∞ modelHeight :=
  (((contDiff_const).sub (contDiff_cos.comp (by fun_prop))).add
    (show ContDiff ℝ ∞ radialSq by unfold radialSq; fun_prop)).div_const 8

/-- The field is smooth. -/
theorem contDiff_modelField : ContDiff ℝ ∞ modelField := by
  have hy : ContDiff ℝ ∞ fun y : E3 => y 0 := by fun_prop
  have hw : ContDiff ℝ ∞ fun y : E3 => cosWeight (cos (y 0)) :=
    (contDiff_cos.comp hy).mul ((contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_cos.comp hy).add contDiff_const))).sub contDiff_const)
  exact contDiff_id.add (((((contDiff_const.mul (contDiff_sin.comp hy))).div
    (contDiff_const.add hw) fun y => by linarith [half_le_one_add_cosWeight (cos (y 0))]).sub
      hy).smul contDiff_const)

/-- The height has the period of the tube. -/
theorem modelHeight_periodShift (k : ℤ) (y : E3) :
    modelHeight (periodShift k y) = modelHeight y := by
  simp [modelHeight, periodShift_apply, cos_add_int_mul_two_pi]

/-- The field has the period of the tube. -/
theorem modelField_periodShift (k : ℤ) (y : E3) :
    modelField (periodShift k y) = modelField y := by
  ext l
  fin_cases l <;>
    simp [modelField_apply, periodShift_apply, axisSpeed, sin_add_int_mul_two_pi,
      cos_add_int_mul_two_pi]

/-- The rate of the height along the field. -/
theorem fderiv_modelHeight_modelField (y : E3) :
    fderiv ℝ modelHeight y (modelField y) =
      (sin (y 0) * axisSpeed (y 0) + 2 * radialSq y) / 8 := by
  have hp : ∀ l : Fin 3, HasFDerivAt (fun y : E3 => y l)
      (EuclideanSpace.proj l : E3 →L[ℝ] ℝ) y := fun l =>
    (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt
  have hc : HasFDerivAt (fun y : E3 => cos (y 0))
      (-sin (y 0) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)) y :=
    (hp 0).cos
  have h' : HasFDerivAt modelHeight _ y :=
    ((hc.const_sub 2).add (((hp 1).pow 2).add ((hp 2).pow 2))).mul_const (8⁻¹ : ℝ)
  rw [h'.fderiv]
  simp [modelField_apply, radialSq]
  ring

/-- The field increases the height off the two zeros. -/
theorem modelField_pos {y : E3} (h : sin (y 0) ≠ 0 ∨ radialSq y ≠ 0) :
    0 < fderiv ℝ modelHeight y (modelField y) := by
  rw [fderiv_modelHeight_modelField]
  have hr : 0 ≤ radialSq y := by unfold radialSq; positivity
  have hd : 0 < 1 + cosWeight (cos (y 0)) := by linarith [half_le_one_add_cosWeight (cos (y 0))]
  have hs : 0 ≤ sin (y 0) * axisSpeed (y 0) := by
    rw [axisSpeed, ← mul_div_assoc]
    exact div_nonneg (by nlinarith [sq_nonneg (sin (y 0))]) hd.le
  rcases h with h | h
  · have : 0 < sin (y 0) * axisSpeed (y 0) := by
      rw [axisSpeed, ← mul_div_assoc]
      exact div_pos (by nlinarith [pow_two_pos_of_ne_zero h]) hd
    linarith
  · have := lt_of_le_of_ne hr (Ne.symm h)
    linarith

/-- The point of the axis with first coordinate `a`. -/
def axisPoint (a : ℝ) : E3 := a • EuclideanSpace.single 0 1

/-- The point of the axis in coordinates. -/
theorem axisPoint_apply (a : ℝ) :
    axisPoint a 0 = a ∧ axisPoint a 1 = 0 ∧ axisPoint a 2 = 0 := by
  simp [axisPoint]

/-- A zero of the model differs by periods from the origin or from the saddle. -/
theorem exists_periodShift_axisPoint {y : E3} (hs : sin (y 0) = 0) (hr : radialSq y = 0) :
    ∃ (i : ℕ) (k : ℤ), i ≤ 1 ∧ periodShift k (axisPoint (i * π)) = y := by
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hr
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
  refine ⟨(n % 2).toNat, n / 2, by omega, ?_⟩
  have e : ((n % 2).toNat : ℝ) = ((n % 2 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg n two_ne_zero)
  ext l
  fin_cases l
  · simp only [Fin.zero_eta, (periodShift_apply _ _).1, (axisPoint_apply _).1, e, ← hn]
    have := congrArg (fun z : ℤ => (z : ℝ)) (Int.emod_add_mul_ediv n 2)
    push_cast at this
    linear_combination π * this
  · simpa [periodShift_apply, axisPoint_apply] using (pow_eq_zero_iff two_ne_zero).1 h1 |>.symm
  · simpa [periodShift_apply, axisPoint_apply] using (pow_eq_zero_iff two_ne_zero).1 h2 |>.symm

/-- The coordinates near the point `a` of the axis in which the height has its normal form. -/
def axisChart (a : ℝ) (y : E3) : E3 :=
  (sin ((y 0 - a) / 2) / 2) • EuclideanSpace.single 0 1 +
    (√8)⁻¹ • (y - y 0 • EuclideanSpace.single 0 1)

/-- The coordinates in coordinates. -/
theorem axisChart_apply (a : ℝ) (y : E3) : axisChart a y 0 = sin ((y 0 - a) / 2) / 2 ∧
    axisChart a y 1 = (√8)⁻¹ * y 1 ∧ axisChart a y 2 = (√8)⁻¹ * y 2 := by
  simp [axisChart]

/-- The coordinates are smooth. -/
theorem contDiff_axisChart (a : ℝ) : ContDiff ℝ ∞ (axisChart a) := by
  unfold axisChart
  fun_prop

/-- The derivative of the coordinates. -/
theorem fderiv_axisChart_apply (a : ℝ) (y v : E3) :
    fderiv ℝ (axisChart a) y v = (cos ((y 0 - a) / 2) / 4 * v 0) • EuclideanSpace.single 0 1 +
      (√8)⁻¹ • (v - v 0 • EuclideanSpace.single 0 1) := by
  have hp : HasFDerivAt (fun y : E3 => y 0) (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt
  have hu : HasFDerivAt (fun y : E3 => (y 0 - a) / 2)
      ((2⁻¹ : ℝ) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)) y :=
    (hp.sub_const a).mul_const (2⁻¹ : ℝ)
  have hs : HasFDerivAt (fun y : E3 => sin ((y 0 - a) / 2) / 2)
      ((2⁻¹ : ℝ) • cos ((y 0 - a) / 2) • (2⁻¹ : ℝ) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)) y :=
    hu.sin.mul_const (2⁻¹ : ℝ)
  have h' : HasFDerivAt (axisChart a) _ y :=
    (hs.smul_const (EuclideanSpace.single 0 (1 : ℝ) : E3)).add
      (((hasFDerivAt_id (𝕜 := ℝ) y).sub
        (hp.smul_const (EuclideanSpace.single 0 (1 : ℝ) : E3))).const_smul ((√8)⁻¹))
  rw [h'.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    PiLp.proj_apply, smul_eq_mul]
  congr 2
  ring

/-- The open set about the point `a` of the axis on which the coordinates are used. -/
def axisBox (a : ℝ) : Set E3 := {y | |y 0 - a| < π / 3 ∧ radialSq y < 25 / 16}

/-- The set is open. -/
theorem isOpen_axisBox (a : ℝ) : IsOpen (axisBox a) :=
  (isOpen_lt (f := fun y : E3 => |y 0 - a|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun y : E3 => radialSq y) (by unfold radialSq; fun_prop) continuous_const)

/-- The point is in the set. -/
theorem axisPoint_mem_axisBox (a : ℝ) : axisPoint a ∈ axisBox a :=
  ⟨by simp [axisPoint_apply, pi_pos], by simp [radialSq, axisPoint_apply]⟩

/-- The coordinates are injective on the set. -/
theorem injOn_axisChart (a : ℝ) : InjOn (axisChart a) (axisBox a) := by
  intro y hy y' hy' h
  have hc : (√8)⁻¹ ≠ 0 := by positivity
  have h0 := congrArg (fun z : E3 => z 0) h
  have h1 := congrArg (fun z : E3 => z 1) h
  have h2 := congrArg (fun z : E3 => z 2) h
  simp only [axisChart_apply] at h0 h1 h2
  have key : ∀ z ∈ axisBox a, (z 0 - a) / 2 ∈ Icc (-(π / 2)) (π / 2) := fun z hz => by
    have := abs_lt.1 hz.1
    constructor <;> linarith [pi_pos]
  have e0 := injOn_sin (key y hy) (key y' hy') (by linarith)
  ext l
  fin_cases l
  · simp only [Fin.zero_eta]
    linarith
  · exact mul_left_cancel₀ hc h1
  · exact mul_left_cancel₀ hc h2

/-- The derivative of the coordinates is bijective on the set. -/
theorem bijective_fderiv_axisChart {a : ℝ} {y : E3} (hy : y ∈ axisBox a) :
    Bijective (fderiv ℝ (axisChart a) y) := by
  have hcos : 0 < cos ((y 0 - a) / 2) := by
    have := abs_lt.1 hy.1
    exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hinj : Injective (fderiv ℝ (axisChart a) y) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [fderiv_axisChart_apply] at hv
    ext l
    have hl := congrArg (fun z : E3 => z l) hv
    fin_cases l <;> simp [hcos.ne'] at hl ⊢ <;> exact hl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
    (f := (fderiv ℝ (axisChart a) y).toLinearMap)).1 hinj⟩

/-- The cosine at the origin and at the saddle. -/
private theorem cos_nat_mul_pi {i : ℕ} (hi : i ≤ 1) :
    cos (i * π) = morseSign i (0 : Fin 3) := by
  interval_cases i <;> simp [morseSign]

/-- The height in the coordinates at the origin and at the saddle. -/
theorem modelHeight_eq_sum {i : ℕ} (hi : i ≤ 1) (y : E3) :
    modelHeight y = modelHeight (axisPoint (i * π)) +
      ∑ l, morseSign i l * axisChart (i * π) y l ^ 2 := by
  have e : cos (y 0) = cos (i * π) * (1 - 2 * sin ((y 0 - i * π) / 2) ^ 2) := by
    rw [show y 0 = i * π + 2 * ((y 0 - i * π) / 2) by ring, cos_add, cos_two_mul', sin_nat_mul_pi,
      cos_sq']
    ring_nf
  have hc : ((√8)⁻¹ : ℝ) ^ 2 = 1 / 8 := by rw [inv_pow, sq_sqrt (by norm_num)]; norm_num
  rw [modelHeight, e, cos_nat_mul_pi hi, modelHeight, (axisPoint_apply _).1, cos_nat_mul_pi hi,
    Fin.sum_univ_three, (axisChart_apply _ _).1, (axisChart_apply _ _).2.1,
    (axisChart_apply _ _).2.2, mul_pow, mul_pow, hc]
  simp only [radialSq, axisPoint_apply]
  interval_cases i <;> simp [morseSign] <;> ring

/-- The field is linear in the coordinates at the origin and at the saddle. -/
theorem fderiv_axisChart_modelField {i : ℕ} (hi : i ≤ 1) {y : E3} (hy : y ∈ axisBox (i * π))
    (l : Fin 3) :
    fderiv ℝ (axisChart (i * π)) y (modelField y) l = morseSign i l * axisChart (i * π) y l := by
  have key : cos ((y 0 - i * π) / 2) / 4 * axisSpeed (y 0) =
      morseSign i (0 : Fin 3) * (sin ((y 0 - i * π) / 2) / 2) := by
    set u := (y 0 - i * π) / 2 with hu
    have hy' := abs_lt.1 hy.1
    have hu' : u ∈ Ioo (-(π / 6)) (π / 6) := ⟨by rw [hu]; linarith, by rw [hu]; linarith⟩
    have hc : 1 / 2 ≤ cos (2 * u) := by
      rw [← cos_pi_div_three, ← cos_abs (2 * u)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
        (abs_le.2 ⟨by linarith [hu'.1], by linarith [hu'.2]⟩)
    have e : y 0 = i * π + 2 * u := by rw [hu]; ring
    have hcp : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [hu'.1, pi_pos],
      by linarith [hu'.2, pi_pos]⟩
    rw [axisSpeed, e, cos_add, sin_add, sin_nat_mul_pi, cos_nat_mul_pi hi]
    simp only [zero_mul, sub_zero, zero_add]
    have ha : |morseSign i (0 : Fin 3) * cos (2 * u)| = cos (2 * u) := by
      interval_cases i <;> simp [morseSign, abs_of_nonneg (show (0 : ℝ) ≤ cos (2 * u) by linarith)]
    rw [cosWeight_eq_abs (by rw [ha]; exact hc), ha, sin_two_mul, cos_two_mul]
    field_simp
    ring
  have hs : ∀ l : Fin 3, l ≠ 0 → morseSign i l = 1 := fun l hl => by
    have : (0 : ℕ) < l := Nat.pos_of_ne_zero fun h => hl (Fin.ext h)
    simp [morseSign, show ¬(l : ℕ) < i by omega]
  rw [fderiv_axisChart_apply]
  fin_cases l
  · simpa [modelField_apply, axisChart_apply] using key
  · simp [modelField_apply, axisChart_apply, hs 1 (by decide)]
  · simp [modelField_apply, axisChart_apply, hs 2 (by decide)]

end Bridge

end
