import Canon.Analysis.Calculus.PlaneCurveCurvature
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

noncomputable section

open scoped RealInnerProductSpace

open Module ParametrizedCurve ParametrizedSurface

attribute [local instance] Complex.finrank_real_complex_fact

namespace PlaneCurveCurvatureSanity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hasDerivAt_circle (ω : ℝ) (A B : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s) • A + Real.sin (ω * s) • B)
      ((Real.sin (ω * t) * (-ω)) • A + (Real.cos (ω * t) * ω) • B) t := by
  have h : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id' (x := t)).const_mul ω
  convert (h.cos.smul_const A).fun_add (h.sin.smul_const B) using 1
  module

theorem hasDerivAt_circle' (ω : ℝ) (A B : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.sin (ω * s) * (-ω)) • A + (Real.cos (ω * s) * ω) • B)
      ((Real.cos (ω * t) * (-(ω * ω))) • A + (Real.sin (ω * t) * (-(ω * ω))) • B) t := by
  have h : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id' (x := t)).const_mul ω
  convert ((h.sin.mul_const (-ω)).smul_const A).fun_add ((h.cos.mul_const ω).smul_const B)
    using 1
  module

theorem deriv_circle_zero (ω : ℝ) (A B : E) :
    deriv (fun s : ℝ ↦ Real.cos (ω * s) • A + Real.sin (ω * s) • B) 0 = ω • B := by
  rw [(hasDerivAt_circle ω A B 0).deriv]
  simp only [mul_zero, Real.sin_zero, mul_neg, zero_mul, neg_zero, zero_smul, Real.cos_zero,
      one_mul, zero_add]

theorem deriv_deriv_circle_zero (ω : ℝ) (A B : E) :
    deriv (deriv fun s : ℝ ↦ Real.cos (ω * s) • A + Real.sin (ω * s) • B) 0 =
      (-(ω * ω)) • A := by
  rw [show (deriv fun s : ℝ ↦ Real.cos (ω * s) • A + Real.sin (ω * s) • B) =
      fun t ↦ (Real.sin (ω * t) * (-ω)) • A + (Real.cos (ω * t) * ω) • B from
    funext fun t ↦ (hasDerivAt_circle ω A B t).deriv, (hasDerivAt_circle' ω A B 0).deriv]
  simp only [mul_zero, Real.cos_zero, mul_neg, one_mul, neg_smul, Real.sin_zero, zero_mul, neg_zero,
      zero_smul, add_zero]

theorem hasDerivAt_quad (P Q : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s • P + s ^ 2 • Q) (P + (2 * t) • Q) t := by
  convert ((hasDerivAt_id' (x := t)).smul_const P).fun_add ((hasDerivAt_pow 2 t).smul_const Q)
    using 1
  simp only [one_smul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]

theorem hasDerivAt_quad' (P Q : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ P + (2 * s) • Q) ((2 : ℝ) • Q) t := by
  convert (((hasDerivAt_id' (x := t)).const_mul 2).smul_const Q).const_add P using 1
  simp only [mul_one]

theorem deriv_quad_zero (P Q : E) : deriv (fun s : ℝ ↦ s • P + s ^ 2 • Q) 0 = P := by
  rw [(hasDerivAt_quad P Q 0).deriv]
  simp only [mul_zero, zero_smul, add_zero]

theorem deriv_deriv_quad_zero (P Q : E) :
    deriv (deriv fun s : ℝ ↦ s • P + s ^ 2 • Q) 0 = (2 : ℝ) • Q := by
  rw [show (deriv fun s : ℝ ↦ s • P + s ^ 2 • Q) = fun t ↦ P + (2 * t) • Q from
    funext fun t ↦ (hasDerivAt_quad P Q t).deriv, (hasDerivAt_quad' P Q 0).deriv]

/-- A circle of radius `r`, traversed at any nonzero angular speed `ω` (in either sense), has
curvature `1/r`: the osculating circle of a circle is itself. -/
theorem curvature_circle (e₁ e₂ : E) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0)
    {r ω : ℝ} (hr : 0 < r) (hω : ω ≠ 0) :
    curvature (fun s : ℝ ↦ Real.cos (ω * s) • (r • e₁) + Real.sin (ω * s) • (r • e₂)) 0 =
      1 / r := by
  unfold curvature
  rw [deriv_circle_zero, deriv_deriv_circle_zero]
  have h₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h₁₂
  have n₁ : ‖ω • r • e₂‖ = |ω| * r := by
    rw [norm_smul, norm_smul, h₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have n₂ : ‖(-(ω * ω)) • r • e₁‖ = |ω| ^ 2 * r := by
    rw [norm_smul, norm_smul, h₁, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, abs_neg,
      abs_mul, mul_one]
    ring
  have i : ⟪ω • r • e₂, (-(ω * ω)) • r • e₁⟫ = 0 := by
    simp only [real_inner_smul_left, real_inner_smul_right, h₂₁, mul_zero]
  have ha : 0 < |ω| := abs_pos.mpr hω
  rw [n₁, n₂, i, show (|ω| * r) ^ 2 * (|ω| ^ 2 * r) ^ 2 - 0 ^ 2 = (|ω| * r * (|ω| ^ 2 * r)) ^ 2
    by ring, Real.sqrt_sq (by positivity)]
  field_simp

/-- A straight line traversed at non-constant speed, `s ↦ (s + s²) • a`, has curvature `0`: the
acceleration is tangential, so only the component of `γ''` normal to `γ'` may count. -/
theorem curvature_line_nonuniform (a : E) : curvature (fun s : ℝ ↦ (s + s ^ 2) • a) 0 = 0 := by
  have hγ : (fun s : ℝ ↦ (s + s ^ 2) • a) = fun s : ℝ ↦ s • a + s ^ 2 • a := by
    funext s; rw [add_smul]
  unfold curvature
  rw [hγ, deriv_quad_zero, deriv_deriv_quad_zero, norm_smul, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  norm_num
  ring_nf
  simp only [Real.sqrt_zero, true_or]

/-- In an oriented Euclidean plane the curvature is the absolute value of the signed curvature,
whatever the orientation. -/
theorem curvature_eq_abs_signedCurvature [Fact (finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2))
    (γ : ℝ → E) (t : ℝ) : curvature γ t = |signedCurvature o γ t| := by
  unfold curvature signedCurvature
  rw [← o.inner_sq_add_areaForm_sq, add_sub_cancel_left, Real.sqrt_sq_eq_abs, abs_div,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖deriv γ t‖ ^ 3)]

/-- In `ℂ` with its standard orientation, the circle of radius `r` traversed counterclockwise at
any angular speed `ω > 0` has signed curvature `+1/r`. -/
theorem signedCurvature_circle_ccw {r ω : ℝ} (hr : 0 < r) (hω : 0 < ω) :
    signedCurvature Complex.orientation
      (fun s : ℝ ↦ Real.cos (ω * s) • (r : ℂ) + Real.sin (ω * s) • ((r : ℂ) * Complex.I)) 0 =
      1 / r := by
  unfold signedCurvature
  rw [deriv_circle_zero, deriv_deriv_circle_zero, Complex.areaForm]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_smul,
      Complex.ofReal_mul, neg_mul, neg_neg, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      zero_mul, sub_zero, zero_add, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hω, abs_of_pos hr, Complex.norm_I, one_div]
  field_simp

/-- In `ℂ` with its standard orientation, the circle of radius `r` traversed clockwise
(`ω < 0`) has signed curvature `-1/r`. -/
theorem signedCurvature_circle_cw {r ω : ℝ} (hr : 0 < r) (hω : ω < 0) :
    signedCurvature Complex.orientation
      (fun s : ℝ ↦ Real.cos (ω * s) • (r : ℂ) + Real.sin (ω * s) • ((r : ℂ) * Complex.I)) 0 =
      -(1 / r) := by
  unfold signedCurvature
  rw [deriv_circle_zero, deriv_deriv_circle_zero, Complex.areaForm]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_smul,
      Complex.ofReal_mul, neg_mul, neg_neg, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      zero_mul, sub_zero, zero_add, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg hω, abs_of_pos hr, Complex.norm_I, one_div]
  field_simp
  ring_nf
  simp only [ne_eq, hω.ne, not_false_eq_true, mul_inv_cancel₀]

/-- The sign rule: relative to the normal `n = J γ'(t) / ‖γ'(t)‖` (`J = o.rightAngleRotation`), the
signed curvature is `⟪γ''(t), n⟫ / ‖γ'(t)‖²`, so its sign tells whether the curve bends towards
`n` or away from it. It holds at every parameter: at `γ'(t) = 0` both sides are `0`. -/
theorem signedCurvature_eq_inner_normal [Fact (finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2))
    (γ : ℝ → E) (t : ℝ) :
    signedCurvature o γ t =
      ⟪deriv (deriv γ) t, ‖deriv γ t‖⁻¹ • o.rightAngleRotation (deriv γ t)⟫ /
        ‖deriv γ t‖ ^ 2 := by
  unfold signedCurvature
  rw [real_inner_smul_right, real_inner_comm, o.inner_rightAngleRotation_left]
  rcases eq_or_ne ‖deriv γ t‖ 0 with h | h
  · rw [h, inv_zero, zero_mul, zero_div, zero_pow three_ne_zero, div_zero]
  · field_simp

/-- In `ℂ` with its standard orientation, the parabola `s ↦ s + s² i` bends at `0` towards its
normal `J γ'(0) = i` (`⟪γ''(0), J γ'(0)⟫ = 2 > 0`), and its signed curvature there is positive,
`2`. -/
theorem signedCurvature_parabola_bends_towards_normal :
    0 < ⟪deriv (deriv fun s : ℝ ↦ s • (1 : ℂ) + s ^ 2 • Complex.I) 0,
        Complex.orientation.rightAngleRotation
          (deriv (fun s : ℝ ↦ s • (1 : ℂ) + s ^ 2 • Complex.I) 0)⟫ ∧
      signedCurvature Complex.orientation (fun s : ℝ ↦ s • (1 : ℂ) + s ^ 2 • Complex.I) 0 = 2 := by
  unfold signedCurvature
  rw [deriv_quad_zero, deriv_deriv_quad_zero, Complex.rightAngleRotation, Complex.areaForm,
    Complex.inner]
  norm_num

/-- The parabolic cylinder `z = x²/2` (the `x`-coordinate parametrised at speed 2), spanned in `E`
by orthonormal `e₁, e₂, e₃`: `X (u, v) = 2u e₁ + v e₂ + 2u² e₃`. -/
def parabolicCylinder (e₁ e₂ e₃ : E) (p : ℝ × ℝ) : E :=
  (2 * p.1) • e₁ + p.2 • e₂ + (2 * p.1 ^ 2) • e₃

theorem parabolicCylinder_line (e₁ e₂ e₃ : E) (v : ℝ × ℝ) :
    (fun t : ℝ ↦ parabolicCylinder e₁ e₂ e₃ (0 + t • v)) =
      fun t : ℝ ↦ t • ((2 * v.1) • e₁ + v.2 • e₂) + t ^ 2 • ((2 * v.1 ^ 2) • e₃) := by
  funext t
  simp only [parabolicCylinder, zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  module

theorem norm_sq_parabolicCylinder_velocity (e₁ e₂ : E) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) (v : ℝ × ℝ) :
    ‖(2 * v.1) • e₁ + v.2 • e₂‖ ^ 2 = 4 * v.1 ^ 2 + v.2 ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h₁₂, norm_smul, norm_smul,
    h₁, h₂, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

theorem ratio_nonneg (v : ℝ × ℝ) : 0 ≤ 4 * v.1 ^ 2 / (4 * v.1 ^ 2 + v.2 ^ 2) := by positivity

theorem ratio_le_one (v : ℝ × ℝ) : 4 * v.1 ^ 2 / (4 * v.1 ^ 2 + v.2 ^ 2) ≤ 1 :=
  div_le_one_of_le₀ (by nlinarith [sq_nonneg v.2]) (by positivity)

instance : Nonempty {v : ℝ × ℝ // v ≠ 0} := ⟨⟨(1, 0), by simp only [ne_eq, Prod.mk_eq_zero,
    one_ne_zero, and_true, not_false_eq_true]⟩⟩

/-- Relative to the normal `e₃`, towards which it bends, the parabolic cylinder has principal
curvatures `(1, 0)` at the origin: `1` along the parabola and `0` along the ruling. -/
theorem principalCurvatures_parabolicCylinder (e₁ e₂ e₃ : E) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₃ : ‖e₃‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0) :
    principalCurvatures (parabolicCylinder e₁ e₂ e₃) 0 e₃ = (1, 0) := by
  have key : ∀ v : ℝ × ℝ, normalCurvature (parabolicCylinder e₁ e₂ e₃) 0 e₃ v =
      4 * v.1 ^ 2 / (4 * v.1 ^ 2 + v.2 ^ 2) := fun v ↦ by
    unfold normalCurvature
    simp only []
    rw [parabolicCylinder_line, deriv_quad_zero, deriv_deriv_quad_zero,
      norm_sq_parabolicCylinder_velocity e₁ e₂ h₁ h₂ h₁₂, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, h₃, ← div_div]
    ring
  unfold principalCurvatures
  refine Prod.ext ?_ ?_
  · refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun v ↦ ?_) (fun w hw ↦ ?_)
    · rw [key]; exact ratio_le_one _
    · exact ⟨⟨(1, 0), by simp only [ne_eq, Prod.mk_eq_zero, one_ne_zero, and_true,
        not_false_eq_true]⟩, by rw [key]; norm_num; exact hw⟩
  · refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun v ↦ ?_) (fun w hw ↦ ?_)
    · rw [key]; exact ratio_nonneg _
    · exact ⟨⟨(0, 1), by simp only [ne_eq, Prod.mk_eq_zero, one_ne_zero, and_false,
        not_false_eq_true]⟩, by rw [key]; norm_num; exact hw⟩

/-- Relative to the opposite normal `-2e₃` (only its direction counts), the parabolic cylinder
bends away, and its principal curvatures are `(0, -1)`: negated and swapped. -/
theorem principalCurvatures_parabolicCylinder_neg (e₁ e₂ e₃ : E) (h₁ : ‖e₁‖ = 1)
    (h₂ : ‖e₂‖ = 1) (h₃ : ‖e₃‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0) :
    principalCurvatures (parabolicCylinder e₁ e₂ e₃) 0 (-((2 : ℝ) • e₃)) = (0, -1) := by
  have key : ∀ v : ℝ × ℝ, normalCurvature (parabolicCylinder e₁ e₂ e₃) 0 (-((2 : ℝ) • e₃)) v =
      -(4 * v.1 ^ 2 / (4 * v.1 ^ 2 + v.2 ^ 2)) := fun v ↦ by
    unfold normalCurvature
    simp only []
    rw [parabolicCylinder_line, deriv_quad_zero, deriv_deriv_quad_zero,
      norm_sq_parabolicCylinder_velocity e₁ e₂ h₁ h₂ h₁₂, inner_neg_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
      h₃, Real.norm_two, ← div_div]
    ring
  unfold principalCurvatures
  refine Prod.ext ?_ ?_
  · refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun v ↦ ?_) (fun w hw ↦ ?_)
    · rw [key, neg_nonpos]; exact ratio_nonneg _
    · exact ⟨⟨(0, 1), by simp only [ne_eq, Prod.mk_eq_zero, one_ne_zero, and_false,
        not_false_eq_true]⟩, by rw [key]; norm_num; exact hw⟩
  · refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun v ↦ ?_) (fun w hw ↦ ?_)
    · rw [key, neg_le_neg_iff]; exact ratio_le_one _
    · exact ⟨⟨(1, 0), by simp only [ne_eq, Prod.mk_eq_zero, one_ne_zero, and_true,
        not_false_eq_true]⟩, by rw [key]; norm_num; exact hw⟩

/-- A flat patch, the affine map `y ↦ L y + b`, has principal curvatures `(0, 0)` at every point
and relative to every normal `n` (the source's plane): every parameter line is a straight line,
so every normal curvature is `0`. -/
theorem principalCurvatures_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] E) (b : E) (x : F) (n : E) :
    principalCurvatures (fun y ↦ L y + b) x n = (0, 0) := by
  have key : ∀ v : F, normalCurvature (fun y ↦ L y + b) x n v = 0 := fun v ↦ by
    have hd : deriv (fun t : ℝ ↦ L (x + t • v) + b) = fun _ ↦ L v := by
      funext t
      have h : HasDerivAt (fun t : ℝ ↦ (L x + b) + t • L v) (L v) t := by
        simpa using ((hasDerivAt_id' (x := t)).smul_const (L v)).const_add (L x + b)
      rw [← h.deriv]
      congr 1
      funext s
      rw [map_add, map_smul]
      abel
    unfold normalCurvature
    simp only []
    rw [hd, deriv_const, inner_zero_left, zero_div]
  unfold principalCurvatures
  simp only [key, Real.iSup_const_zero, Real.iInf_const_zero]

end PlaneCurveCurvatureSanity

end

noncomputable section

open scoped RealInnerProductSpace

open Module ParametrizedCurve ParametrizedSurface PlaneCurveCurvatureSanity

attribute [local instance] Complex.finrank_real_complex_fact

namespace CalculusPlaneCurveCurvatureFallback

/-- The unit circle in `ℂ`, traversed counterclockwise at unit speed. -/
def unitCircle (s : ℝ) : ℂ := Real.cos (1 * s) • ((1 : ℝ) : ℂ) +
  Real.sin (1 * s) • (((1 : ℝ) : ℂ) * Complex.I)

/-- The unit circle has signed curvature `1 ≠ 0` at `0`, a regular
parameter. -/
theorem signedCurvature_unitCircle_ne_fallback :
    signedCurvature Complex.orientation unitCircle 0 ≠ 0 := by
  have h := signedCurvature_circle_ccw (r := 1) (ω := 1) one_pos one_pos
  unfold unitCircle
  rw [h]
  norm_num

/-- The unit circle has curvature `1 ≠ 0` at `0`, a regular parameter. -/
theorem curvature_unitCircle_ne_fallback : curvature unitCircle 0 ≠ 0 := by
  rw [curvature_eq_abs_signedCurvature Complex.orientation]
  exact abs_ne_zero.mpr signedCurvature_unitCircle_ne_fallback

/-- The parabolic cylinder `z = x²/2` has normal curvature `1 ≠ 0`
at the origin along the parabola, relative to the nonzero normal `e₃`. -/
theorem normalCurvature_parabolicCylinder_ne_fallback {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e₁ e₂ e₃ : E) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₃ : ‖e₃‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) :
    normalCurvature (parabolicCylinder e₁ e₂ e₃) 0 e₃ (1, 0) ≠ 0 := by
  unfold normalCurvature
  simp only []
  rw [parabolicCylinder_line, deriv_quad_zero, deriv_deriv_quad_zero,
    norm_sq_parabolicCylinder_velocity e₁ e₂ h₁ h₂ h₁₂, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, h₃]
  norm_num

end CalculusPlaneCurveCurvatureFallback

end

noncomputable section

open scoped RealInnerProductSpace Topology

open Module ParametrizedCurve Filter

namespace PlaneCurveCurvatureSanity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The osculating circle gives the curvature: if the squared distance `s ↦ ‖γ s - c‖²` from the
centre `c` agrees with `r²` to second order (value, first and second derivative) at a parameter
`t` of a plane curve with `ContDiffAt ℝ 2 γ t` and `deriv γ t ≠ 0`, then `curvature γ t = 1/r`. -/
theorem curvature_eq_one_div_of_second_order_contact [Fact (finrank ℝ E = 2)] {γ : ℝ → E}
    {t : ℝ} (hC : ContDiffAt ℝ 2 γ t) (hv : deriv γ t ≠ 0) {c : E} {r : ℝ} (hr : 0 < r)
    (h0 : ‖γ t - c‖ = r) (h1 : deriv (fun s ↦ ‖γ s - c‖ ^ 2) t = 0)
    (h2 : deriv (deriv fun s ↦ ‖γ s - c‖ ^ 2) t = 0) :
    curvature γ t = 1 / r := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  obtain ⟨o⟩ : Nonempty (Orientation ℝ E (Fin 2)) :=
    ⟨(Module.finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = 2)).orientation⟩
  have hκ : curvature γ t =
      |o.areaForm (deriv γ t) (deriv (deriv γ) t)| / ‖deriv γ t‖ ^ 3 := by
    unfold curvature
    rw [← o.inner_sq_add_areaForm_sq, add_sub_cancel_left, Real.sqrt_sq_eq_abs]
  have hev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ γ s :=
    (hC.eventually (by simp only [ne_eq, WithTop.ofNat_eq_coe, ENat.ofNat_ne_top,
      not_false_eq_true])).mono fun s hs ↦ hs.differentiableAt (by norm_num)
  have hγ2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hC.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd1 : deriv (fun s ↦ ‖γ s - c‖ ^ 2) t = 2 * ⟪γ t - c, deriv γ t⟫ :=
    ((hC.differentiableAt (by norm_num)).hasDerivAt.sub_const c).norm_sq.deriv
  have hd2 : deriv (deriv fun s ↦ ‖γ s - c‖ ^ 2) t =
      2 * (⟪γ t - c, deriv (deriv γ) t⟫ + ‖deriv γ t‖ ^ 2) := by
    have hd : deriv (fun s ↦ ‖γ s - c‖ ^ 2) =ᶠ[𝓝 t] fun s ↦ 2 * ⟪γ s - c, deriv γ s⟫ := by
      filter_upwards [hev] with s hs
      exact (hs.hasDerivAt.sub_const c).norm_sq.deriv
    have hγ1 := (hC.differentiableAt (by norm_num)).hasDerivAt.sub_const c
    rw [hd.deriv_eq, ((hγ1.inner ℝ hγ2).const_mul 2).deriv, real_inner_self_eq_norm_sq]
  rw [hd1] at h1
  rw [hd2] at h2
  rw [hκ]
  have hT : 0 < ‖deriv γ t‖ := norm_pos_iff.mpr hv
  have hw : ⟪deriv γ t, γ t - c⟫ = 0 := by rw [real_inner_comm]; linarith
  have hA : ⟪deriv (deriv γ) t, γ t - c⟫ = -‖deriv γ t‖ ^ 2 := by
    rw [real_inner_comm]; linarith
  have k1 := o.inner_mul_inner_add_areaForm_mul_areaForm (deriv γ t) (deriv (deriv γ) t) (γ t - c)
  have k2 := o.inner_mul_inner_add_areaForm_mul_areaForm (deriv γ t) (γ t - c) (γ t - c)
  rw [hw, mul_zero, zero_add, hA] at k1
  rw [hw, mul_zero, zero_add, real_inner_self_eq_norm_sq, h0] at k2
  set a := o.areaForm (deriv γ t) (deriv (deriv γ) t)
  set b := o.areaForm (deriv γ t) (γ t - c)
  set T := ‖deriv γ t‖
  have key : (|a| * r) ^ 2 = (T ^ 3) ^ 2 := by
    have e1 : (a * b) ^ 2 = (T ^ 2 * -T ^ 2) ^ 2 := by rw [k1]
    have e2 : a ^ 2 * (T ^ 2 * r ^ 2) = T ^ 2 * T ^ 6 := by
      rw [← k2]; nlinarith [e1]
    have hT2 : 0 < T ^ 2 := by positivity
    rw [mul_pow, sq_abs]
    nlinarith [e2, hT2]
  have key' : |a| * r = T ^ 3 :=
    (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp key
  rw [div_eq_div_iff (by positivity) hr.ne', one_mul, ← key']

/-- The osculating circle exists: at a parameter `t` of a plane curve with `ContDiffAt ℝ 2 γ t`,
`deriv γ t ≠ 0` and nonzero curvature, there is a centre `c` at distance `1 / curvature γ t` from
`γ t` whose circle has second-order contact with the curve there. -/
theorem exists_second_order_contact_circle [Fact (finrank ℝ E = 2)] {γ : ℝ → E} {t : ℝ}
    (hC : ContDiffAt ℝ 2 γ t) (hv : deriv γ t ≠ 0) (hκ : curvature γ t ≠ 0) :
    ∃ c : E, ‖γ t - c‖ = 1 / curvature γ t ∧ deriv (fun s ↦ ‖γ s - c‖ ^ 2) t = 0 ∧
      deriv (deriv fun s ↦ ‖γ s - c‖ ^ 2) t = 0 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  obtain ⟨o⟩ : Nonempty (Orientation ℝ E (Fin 2)) :=
    ⟨(Module.finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = 2)).orientation⟩
  have hκo : curvature γ t =
      |o.areaForm (deriv γ t) (deriv (deriv γ) t)| / ‖deriv γ t‖ ^ 3 := by
    unfold curvature
    rw [← o.inner_sq_add_areaForm_sq, add_sub_cancel_left, Real.sqrt_sq_eq_abs]
  have hev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ γ s :=
    (hC.eventually (by simp only [ne_eq, WithTop.ofNat_eq_coe, ENat.ofNat_ne_top,
      not_false_eq_true])).mono fun s hs ↦ hs.differentiableAt (by norm_num)
  have hγ2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hC.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd1 : ∀ c : E, deriv (fun s ↦ ‖γ s - c‖ ^ 2) t = 2 * ⟪γ t - c, deriv γ t⟫ := fun c ↦
    ((hC.differentiableAt (by norm_num)).hasDerivAt.sub_const c).norm_sq.deriv
  have hd2 : ∀ c : E, deriv (deriv fun s ↦ ‖γ s - c‖ ^ 2) t =
      2 * (⟪γ t - c, deriv (deriv γ) t⟫ + ‖deriv γ t‖ ^ 2) := fun c ↦ by
    have hd : deriv (fun s ↦ ‖γ s - c‖ ^ 2) =ᶠ[𝓝 t] fun s ↦ 2 * ⟪γ s - c, deriv γ s⟫ := by
      filter_upwards [hev] with s hs
      exact (hs.hasDerivAt.sub_const c).norm_sq.deriv
    have hγ1 := (hC.differentiableAt (by norm_num)).hasDerivAt.sub_const c
    rw [hd.deriv_eq, ((hγ1.inner ℝ hγ2).const_mul 2).deriv, real_inner_self_eq_norm_sq]
  have hT : 0 < ‖deriv γ t‖ := norm_pos_iff.mpr hv
  set a := o.areaForm (deriv γ t) (deriv (deriv γ) t) with ha_def
  have ha : a ≠ 0 := by
    intro h
    apply hκ
    rw [hκo, h, abs_zero, zero_div]
  refine ⟨γ t + (‖deriv γ t‖ ^ 2 / a) • o.rightAngleRotation (deriv γ t), ?_, ?_, ?_⟩
  · rw [hκo, sub_add_cancel_left, norm_neg, norm_smul,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity)]
    field_simp
  · rw [hd1, sub_add_cancel_left, inner_neg_left, real_inner_smul_left,
      o.inner_rightAngleRotation_left, o.areaForm_apply_self]
    ring
  · rw [hd2, sub_add_cancel_left, inner_neg_left, real_inner_smul_left,
      o.inner_rightAngleRotation_left, ← ha_def]
    field_simp
    ring

/-- The osculating circle is unique: two circles of second-order contact with a plane curve at a
parameter `t` with `ContDiffAt ℝ 2 γ t` and `deriv γ t ≠ 0` have the same centre. -/
theorem second_order_contact_circle_unique [Fact (finrank ℝ E = 2)] {γ : ℝ → E} {t : ℝ}
    (hC : ContDiffAt ℝ 2 γ t) (hv : deriv γ t ≠ 0) {c c' : E}
    (h1 : deriv (fun s ↦ ‖γ s - c‖ ^ 2) t = 0)
    (h2 : deriv (deriv fun s ↦ ‖γ s - c‖ ^ 2) t = 0)
    (h1' : deriv (fun s ↦ ‖γ s - c'‖ ^ 2) t = 0)
    (h2' : deriv (deriv fun s ↦ ‖γ s - c'‖ ^ 2) t = 0) :
    c = c' := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  obtain ⟨o⟩ : Nonempty (Orientation ℝ E (Fin 2)) :=
    ⟨(Module.finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = 2)).orientation⟩
  have hev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ γ s :=
    (hC.eventually (by simp only [ne_eq, WithTop.ofNat_eq_coe, ENat.ofNat_ne_top,
      not_false_eq_true])).mono fun s hs ↦ hs.differentiableAt (by norm_num)
  have hγ2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hC.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd1 : ∀ c : E, deriv (fun s ↦ ‖γ s - c‖ ^ 2) t = 2 * ⟪γ t - c, deriv γ t⟫ := fun c ↦
    ((hC.differentiableAt (by norm_num)).hasDerivAt.sub_const c).norm_sq.deriv
  have hd2 : ∀ c : E, deriv (deriv fun s ↦ ‖γ s - c‖ ^ 2) t =
      2 * (⟪γ t - c, deriv (deriv γ) t⟫ + ‖deriv γ t‖ ^ 2) := fun c ↦ by
    have hd : deriv (fun s ↦ ‖γ s - c‖ ^ 2) =ᶠ[𝓝 t] fun s ↦ 2 * ⟪γ s - c, deriv γ s⟫ := by
      filter_upwards [hev] with s hs
      exact (hs.hasDerivAt.sub_const c).norm_sq.deriv
    have hγ1 := (hC.differentiableAt (by norm_num)).hasDerivAt.sub_const c
    rw [hd.deriv_eq, ((hγ1.inner ℝ hγ2).const_mul 2).deriv, real_inner_self_eq_norm_sq]
  rw [hd1] at h1 h1'
  rw [hd2] at h2 h2'
  have hT : 0 < ‖deriv γ t‖ := norm_pos_iff.mpr hv
  have hdT : ⟪deriv γ t, c' - c⟫ = 0 := by
    have : c' - c = (γ t - c) - (γ t - c') := by abel
    rw [this, inner_sub_right, real_inner_comm, real_inner_comm (γ t - c')]; linarith
  have hdA : ⟪deriv (deriv γ) t, c' - c⟫ = 0 := by
    have : c' - c = (γ t - c) - (γ t - c') := by abel
    rw [this, inner_sub_right, real_inner_comm, real_inner_comm (γ t - c')]; linarith
  have hwT : ⟪deriv γ t, γ t - c⟫ = 0 := by rw [real_inner_comm]; linarith
  have hwA : ⟪deriv (deriv γ) t, γ t - c⟫ = -‖deriv γ t‖ ^ 2 := by
    rw [real_inner_comm]; linarith
  have k1 := o.inner_mul_inner_add_areaForm_mul_areaForm (deriv γ t) (deriv (deriv γ) t) (γ t - c)
  rw [hwT, mul_zero, zero_add, hwA] at k1
  have ha : o.areaForm (deriv γ t) (deriv (deriv γ) t) ≠ 0 := by
    intro h; rw [h, zero_mul] at k1; nlinarith [pow_pos hT 4]
  have k3 := o.inner_mul_inner_add_areaForm_mul_areaForm (deriv γ t) (deriv (deriv γ) t) (c' - c)
  rw [hdT, mul_zero, zero_add, hdA, mul_zero] at k3
  have hb : o.areaForm (deriv γ t) (c' - c) = 0 := by
    rcases mul_eq_zero.mp k3 with h | h
    · exact absurd h ha
    · exact h
  have k4 := o.inner_sq_add_areaForm_sq (deriv γ t) (c' - c)
  rw [hdT, hb] at k4
  have : ‖c' - c‖ = 0 := by
    have h0 : ‖deriv γ t‖ ^ 2 * ‖c' - c‖ ^ 2 = 0 := by rw [← k4]; ring
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (by positivity)
    · exact pow_eq_zero_iff two_ne_zero |>.mp h
  exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

/-- The curvature does not depend on the parametrisation: for `φ` with `ContDiffAt ℝ 2 φ s` and
`deriv φ s ≠ 0`, and `γ` with `ContDiffAt ℝ 2 γ (φ s)` and `deriv γ (φ s) ≠ 0`,
`curvature (γ ∘ φ) s = curvature γ (φ s)`. The proof does not use `deriv γ (φ s) ≠ 0`. -/
theorem curvature_comp_of_contDiffAt {γ : ℝ → E} {φ : ℝ → ℝ} {s : ℝ}
    (hC : ContDiffAt ℝ 2 γ (φ s)) (_hv : deriv γ (φ s) ≠ 0) (hφ : ContDiffAt ℝ 2 φ s)
    (hφ' : deriv φ s ≠ 0) :
    curvature (γ ∘ φ) s = curvature γ (φ s) := by
  have hevγ : ∀ᶠ u in 𝓝 (φ s), DifferentiableAt ℝ γ u :=
    (hC.eventually
      (by simp only [ne_eq, WithTop.ofNat_eq_coe, ENat.ofNat_ne_top, not_false_eq_true])).mono
      fun u hu ↦ hu.differentiableAt (by norm_num)
  have hevφ : ∀ᶠ u in 𝓝 s, DifferentiableAt ℝ φ u :=
    (hφ.eventually
      (by simp only [ne_eq, WithTop.ofNat_eq_coe, ENat.ofNat_ne_top, not_false_eq_true])).mono
      fun u hu ↦ hu.differentiableAt (by norm_num)
  have hevγφ : ∀ᶠ u in 𝓝 s, DifferentiableAt ℝ γ (φ u) :=
    (hφ.continuousAt.tendsto).eventually hevγ
  have hd : deriv (γ ∘ φ) =ᶠ[𝓝 s] fun u ↦ deriv φ u • deriv γ (φ u) := by
    filter_upwards [hevφ, hevγφ] with u hu hu'
    exact deriv.scomp u hu' hu
  have hφ2 : HasDerivAt (deriv φ) (deriv (deriv φ) s) s :=
    ((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hγ2 : HasDerivAt (deriv γ) (deriv (deriv γ) (φ s)) (φ s) :=
    ((hC.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hφ1 : HasDerivAt φ (deriv φ s) s := (hφ.differentiableAt (by norm_num)).hasDerivAt
  have hdd : deriv (deriv (γ ∘ φ)) s =
      deriv φ s • deriv φ s • deriv (deriv γ) (φ s) + deriv (deriv φ) s • deriv γ (φ s) := by
    rw [hd.deriv_eq]
    exact (hφ2.smul (hγ2.scomp s hφ1)).deriv
  have hd0 : deriv (γ ∘ φ) s = deriv φ s • deriv γ (φ s) := hd.eq_of_nhds
  unfold curvature
  rw [hdd, hd0]
  set a := deriv φ s
  set b := deriv (deriv φ) s
  set T := deriv γ (φ s)
  set A := deriv (deriv γ) (φ s)
  have hG : ‖a • T‖ ^ 2 * ‖a • a • A + b • T‖ ^ 2 - ⟪a • T, a • a • A + b • T⟫ ^ 2 =
      (|a| ^ 3) ^ 2 * (‖T‖ ^ 2 * ‖A‖ ^ 2 - ⟪T, A⟫ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (a • a • A + b • T),
      ← real_inner_self_eq_norm_sq T, ← real_inner_self_eq_norm_sq A]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm A T, pow_right_comm, sq_abs]
    ring
  rw [hG, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), norm_smul,
    Real.norm_eq_abs, mul_pow]
  have : 0 < |a| ^ 3 := by positivity
  rw [mul_div_mul_left _ _ this.ne']

/-- The unit circle run through at zero speed at `s = 0`, `s ↦ (cos s³, sin s³)`, passes at `0`
through the point `1`, where the unit circle has curvature `1`; it is `C²` at `0`, but its
velocity vanishes there, and the curvature of this parametrisation at `0` is the default `0`. -/
theorem slowCircle_deriv_eq_zero_curvature_zero :
    (fun s : ℝ ↦ Real.cos (s ^ 3) • (1 : ℂ) + Real.sin (s ^ 3) • Complex.I) 0 = 1 ∧
      ContDiffAt ℝ 2 (fun s : ℝ ↦ Real.cos (s ^ 3) • (1 : ℂ) + Real.sin (s ^ 3) • Complex.I) 0 ∧
      deriv (fun s : ℝ ↦ Real.cos (s ^ 3) • (1 : ℂ) + Real.sin (s ^ 3) • Complex.I) 0 = 0 ∧
      curvature (fun s : ℝ ↦ Real.cos (s ^ 3) • (1 : ℂ) + Real.sin (s ^ 3) • Complex.I) 0 = 0 := by
  have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * (0 : ℝ) ^ 2) 0 := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using hasDerivAt_pow 3 (0 : ℝ)
  have hd := ((h3.cos.smul_const (1 : ℂ)).fun_add (h3.sin.smul_const Complex.I)).deriv
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_smul,
    add_zero] at hd
  refine ⟨by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.cos_zero,
    one_smul, Real.sin_zero, zero_smul, add_zero], by fun_prop, hd, ?_⟩
  unfold curvature
  rw [hd, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.real_smul,
    Complex.ofReal_cos, Complex.ofReal_pow, mul_one, Complex.ofReal_sin, zero_mul, inner_zero_left,
    sub_self, Real.sqrt_zero, div_zero]

/-- The cusp `s ↦ (s², s³)` has velocity `0` at `0`, and its curvature there is the default `0`,
as for a straight line. -/
theorem cuspCurve_deriv_eq_zero_curvature_zero :
    deriv (fun s : ℝ ↦ s ^ 2 • (1 : ℂ) + s ^ 3 • Complex.I) 0 = 0 ∧
      curvature (fun s : ℝ ↦ s ^ 2 • (1 : ℂ) + s ^ 3 • Complex.I) 0 = 0 := by
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (0 : ℝ)) 0 := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 (0 : ℝ)
  have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * (0 : ℝ) ^ 2) 0 := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using hasDerivAt_pow 3 (0 : ℝ)
  have hd := ((h2.smul_const (1 : ℂ)).fun_add (h3.smul_const Complex.I)).deriv
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul,
    add_zero] at hd
  refine ⟨hd, ?_⟩
  unfold curvature
  rw [hd, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.real_smul,
    Complex.ofReal_pow, mul_one, zero_mul, inner_zero_left, sub_self, Real.sqrt_zero, div_zero]

end PlaneCurveCurvatureSanity

end

noncomputable section

open scoped RealInnerProductSpace

open Module ParametrizedCurve

namespace PlaneCurveCurvatureSanity

/-- In the plane `ℂ` the curvature is the coordinate expression
`|x' y'' - x'' y'| / (x'² + y'²) ^ (3 / 2)`, where `x'`, `y'` are the real and imaginary parts of
the first derivative of the curve at `t`, and `x''`, `y''` those of the second derivative. -/
theorem curvature_complex (γ : ℝ → ℂ) (t : ℝ) :
    curvature γ t =
      |(deriv γ t).re * (deriv (deriv γ) t).im - (deriv (deriv γ) t).re * (deriv γ t).im| /
        ((deriv γ t).re ^ 2 + (deriv γ t).im ^ 2) ^ (3 / 2 : ℝ) := by
  unfold curvature
  set a := deriv γ t
  set b := deriv (deriv γ) t
  have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hab : ⟪a, b⟫ = a.re * b.re + a.im * b.im := by
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h1 : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 = (a.re * b.im - b.re * a.im) ^ 2 := by
    rw [ha, hb, hab]
    ring
  have h2 : (a.re ^ 2 + a.im ^ 2) ^ (3 / 2 : ℝ) = ‖a‖ ^ 3 := by
    rw [← ha, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg a), ← Real.rpow_natCast]
    norm_num
  rw [h1, h2, Real.sqrt_sq_eq_abs]

/-- The derivative of the plane curve `s ↦ x s + i y s` in `ℂ` from those of its coordinate
functions. -/
theorem hasDerivAt_coordinates {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s : ℝ ↦ (x s : ℂ) + (y s : ℂ) * Complex.I) ((x' : ℂ) + (y' : ℂ) * Complex.I)
      t :=
  hx.ofReal_comp.fun_add (hy.ofReal_comp.mul_const Complex.I)

/-- The formula of the source: for a curve `γ = (x, y)` of class `C²` in the plane, written as
`x + i y` in `ℂ`, the curvature at `t` is `|x' y'' - x'' y'| / (x'² + y'²) ^ (3 / 2)` with the
derivatives of the coordinate functions at `t`. -/
theorem curvature_coordinates {x y : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y) (t : ℝ) :
    curvature (fun s : ℝ ↦ (x s : ℂ) + (y s : ℂ) * Complex.I) t =
      |deriv x t * deriv (deriv y) t - deriv (deriv x) t * deriv y t| /
        (deriv x t ^ 2 + deriv y t ^ 2) ^ (3 / 2 : ℝ) := by
  have hx1 : ∀ s, HasDerivAt x (deriv x s) s := fun s ↦
    (hx.differentiable (by norm_num) s).hasDerivAt
  have hy1 : ∀ s, HasDerivAt y (deriv y s) s := fun s ↦
    (hy.differentiable (by norm_num) s).hasDerivAt
  have hx2 : ∀ s, HasDerivAt (deriv x) (deriv (deriv x) s) s := fun s ↦
    ((hx.iterate_deriv' 1 1).differentiable (by norm_num) s).hasDerivAt
  have hy2 : ∀ s, HasDerivAt (deriv y) (deriv (deriv y) s) s := fun s ↦
    ((hy.iterate_deriv' 1 1).differentiable (by norm_num) s).hasDerivAt
  have h1 : deriv (fun s : ℝ ↦ (x s : ℂ) + (y s : ℂ) * Complex.I) =
      fun s : ℝ ↦ ((deriv x s : ℝ) : ℂ) + ((deriv y s : ℝ) : ℂ) * Complex.I :=
    funext fun s ↦ (hasDerivAt_coordinates (hx1 s) (hy1 s)).deriv
  have h2 : deriv (fun s : ℝ ↦ ((deriv x s : ℝ) : ℂ) + ((deriv y s : ℝ) : ℂ) * Complex.I) t =
      ((deriv (deriv x) t : ℝ) : ℂ) + ((deriv (deriv y) t : ℝ) : ℂ) * Complex.I :=
    (hasDerivAt_coordinates (hx2 t) (hy2 t)).deriv
  rw [curvature_complex, h1, h2]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]

/-- A curve parametrised by arc length, that is, of class `C²` with speed `1` everywhere, has
curvature `‖γ''‖`. -/
theorem curvature_of_norm_deriv_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} (hγ : ContDiff ℝ 2 γ) (h1 : ∀ s, ‖deriv γ s‖ = 1) (t : ℝ) :
    curvature γ t = ‖deriv (deriv γ) t‖ := by
  have h2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hγ.iterate_deriv' 1 1).differentiable (by norm_num) t).hasDerivAt
  have h3 : HasDerivAt (fun s ↦ ⟪deriv γ s, deriv γ s⟫)
      (⟪deriv γ t, deriv (deriv γ) t⟫ + ⟪deriv (deriv γ) t, deriv γ t⟫) t := h2.inner ℝ h2
  have h4 : (fun s ↦ ⟪deriv γ s, deriv γ s⟫) = fun _ ↦ (1 : ℝ) := funext fun s ↦ by
    rw [real_inner_self_eq_norm_sq, h1, one_pow]
  rw [h4] at h3
  have h5 : ⟪deriv γ t, deriv (deriv γ) t⟫ = 0 := by
    have h6 := h3.unique (hasDerivAt_const t (1 : ℝ))
    rw [real_inner_comm (deriv γ t)] at h6
    linarith
  unfold curvature
  rw [h5, h1]
  norm_num

/-- The parabola `y = x² / 4`, run through as `(x, y) = (2 s, s²)`, has curvature `1 / 2` at its
vertex, where the speed is `2`. -/
theorem curvature_parabola_vertex :
    curvature (fun s : ℝ ↦ ((2 * s : ℝ) : ℂ) + ((s ^ 2 : ℝ) : ℂ) * Complex.I) 0 = 1 / 2 := by
  have hx : ContDiff ℝ 2 fun s : ℝ ↦ 2 * s := by fun_prop
  have hy : ContDiff ℝ 2 fun s : ℝ ↦ s ^ 2 := by fun_prop
  have hx1 : deriv (fun s : ℝ ↦ 2 * s) = fun _ ↦ (2 : ℝ) := funext fun s ↦ by
    simp
  have hy1 : deriv (fun s : ℝ ↦ s ^ 2) = fun s ↦ 2 * s := funext fun s ↦ by
    simp
  rw [curvature_coordinates hx hy, hx1, hy1, hx1, deriv_const]
  norm_num

/-- A line run through at a speed that is not constant, `s ↦ s + s²` on the real axis of `ℂ`,
has curvature `0`. -/
theorem curvature_line_real_axis :
    curvature (fun s : ℝ ↦ ((s + s ^ 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) 0 = 0 := by
  have hx : ContDiff ℝ 2 fun s : ℝ ↦ s + s ^ 2 := by fun_prop
  have hy : ContDiff ℝ 2 fun _ : ℝ ↦ (0 : ℝ) := contDiff_const
  rw [curvature_coordinates hx hy]
  simp

/-- At the point of inflection of the cubic `y = x³`, a regular point of the curve
`(x, y) = (s, s³)`, the curvature is `0`. -/
theorem curvature_cubic_inflection :
    deriv (fun s : ℝ ↦ ((s : ℝ) : ℂ) + ((s ^ 3 : ℝ) : ℂ) * Complex.I) 0 ≠ 0 ∧
      curvature (fun s : ℝ ↦ ((s : ℝ) : ℂ) + ((s ^ 3 : ℝ) : ℂ) * Complex.I) 0 = 0 := by
  have hx : ContDiff ℝ 2 fun s : ℝ ↦ s := contDiff_id
  have hy : ContDiff ℝ 2 fun s : ℝ ↦ s ^ 3 := by fun_prop
  have hy1 : deriv (fun s : ℝ ↦ s ^ 3) = fun s ↦ 3 * s ^ 2 := funext fun s ↦ by
    simp
  have hy2 : deriv (fun s : ℝ ↦ 3 * s ^ 2) 0 = 0 := by
    simp
  constructor
  · have h : HasDerivAt (fun s : ℝ ↦ ((s : ℝ) : ℂ) + ((s ^ 3 : ℝ) : ℂ) * Complex.I)
        (((1 : ℝ) : ℂ) + ((3 * (0 : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) 0 :=
      hasDerivAt_coordinates (hasDerivAt_id' (0 : ℝ))
        (by simpa using hasDerivAt_pow 3 (0 : ℝ))
    rw [h.deriv]
    norm_num
  · rw [curvature_coordinates hx hy, hy1, hy2]
    simp

end PlaneCurveCurvatureSanity

end
