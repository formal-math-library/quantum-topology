/-
Model curves, surfaces and motions in the cylinder over the unit disc of the complex plane.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Model curves and surfaces in the cylinder over the unit disc

Facts of plane and solid geometry about the models used to test the cobordisms in the cylinder
`D × [0, 1]` over the closed unit disc `D` of the complex plane: the real diameter and the curtain
over it, a round sphere and a round ball inside the cylinder, a horizontal disc, a circle that
touches the boundary circle from the inside, a round loop and the cup that hangs from it, a
saddle, the rotations of the cylinder about its axis and a twist that fixes the boundary of the
cylinder.
None of them mentions cobordisms.

## Main results

* `BarNatan.CylinderModels.fderiv_apply_eq_zero_of_eventually`: the differential of a function
  vanishes on the velocity of a curve along which the function vanishes.
* `BarNatan.CylinderModels.fderiv_sqDist_ne_zero`: the differential of the square of the distance
  to a point does not vanish on the radial vector.
* `BarNatan.CylinderModels.contDiff_rotation`: the rotations of the cylinder about its axis form
  a smooth family.
* `BarNatan.CylinderModels.twist_eq_self`: the twists fix the boundary of the cylinder.
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace BarNatan

namespace CylinderModels

/-! ### Differentials along curves -/

/-- The differential of a function at `p` vanishes on the velocity of a curve through `p` along
which the function vanishes. -/
theorem fderiv_apply_eq_zero_of_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {γ : ℝ → E} {p v : E} (hg : DifferentiableAt ℝ g p) (hγ : HasDerivAt γ v 0)
    (h0 : γ 0 = p) (h : ∀ᶠ s in 𝓝 (0 : ℝ), g (γ s) = 0) : fderiv ℝ g p v = 0 := by
  subst h0
  have h1 : HasDerivAt (g ∘ γ) (fderiv ℝ g (γ 0) v) 0 := hg.hasFDerivAt.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (fderiv ℝ g (γ 0) v) 0 :=
    h1.congr_of_eventuallyEq (h.mono fun s hs => hs.symm)
  exact h2.unique (hasDerivAt_const 0 0)

/-- The straight line through `p` with the velocity `v`. -/
theorem hasDerivAt_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p v : E) :
    HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p

/-! ### The unit circle and the real diameter -/

/-- The square of the norm of a complex number in its real and imaginary parts. -/
theorem re_mul_re_add_im_mul_im (z : ℂ) : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]

/-- The real axis meets the unit circle in the two points `1` and `-1`. -/
theorem im_eq_zero_iff_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z.im = 0 ↔ z = 1 ∨ z = -1 := by
  have h := re_mul_re_add_im_mul_im z
  rw [hz] at h
  constructor
  · intro him
    rw [him] at h
    have hre : z.re = 1 ∨ z.re = -1 := by
      have : (z.re - 1) * (z.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hre with h1 | h1
    · exact Or.inl (Complex.ext (by simpa using h1) (by simpa using him))
    · exact Or.inr (Complex.ext (by simpa using h1) (by simpa using him))
  · rintro (rfl | rfl) <;> simp

/-- The linear function `(z, t) ↦ im z` on the product of the plane and the line. -/
noncomputable def imFst : ℂ × ℝ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)

/-- The value of `imFst` at `(z, t)` is the imaginary part of `z`. -/
theorem imFst_apply (q : ℂ × ℝ) : imFst q = q.1.im :=
  rfl

/-- The vertical plane over the real axis is closed. -/
theorem isClosed_setOf_fst_im_eq_zero : IsClosed {q : ℂ × ℝ | q.1.im = 0} :=
  isClosed_eq imFst.continuous continuous_const

/-- The points `(z, t)` with `re z ≠ 0` or `‖z‖ < 1` form an open set. -/
theorem isOpen_setOf_re_ne_zero_union :
    IsOpen ({q : ℂ × ℝ | q.1.re ≠ 0} ∪ {q : ℂ × ℝ | ‖q.1‖ < 1}) :=
  (isOpen_ne_fun (Complex.continuous_re.comp continuous_fst) continuous_const).union
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)

/-- Every point over the real axis has `re z ≠ 0` or `‖z‖ < 1`. -/
theorem mem_setOf_re_ne_zero_union {p : ℂ × ℝ} (hp : p.1.im = 0) :
    p ∈ {q : ℂ × ℝ | q.1.re ≠ 0} ∪ {q : ℂ × ℝ | ‖q.1‖ < 1} := by
  by_cases h : p.1.re = 0
  · right
    have : p.1 = 0 := Complex.ext h hp
    rw [mem_ofPred_eq, this, norm_zero]
    exact one_pos
  · exact Or.inl h

/-! ### A round sphere and a round ball inside the cylinder -/

/-- The square of the distance from `(z, t)` to the point `(i / 2, 1 / 2)`. -/
noncomputable def sqDist (q : ℂ × ℝ) : ℝ :=
  ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2

/-- The function `sqDist` is smooth. -/
theorem contDiff_sqDist : ContDiff ℝ ∞ sqDist :=
  ((contDiff_fst.sub contDiff_const).norm_sq ℝ).add ((contDiff_snd.sub contDiff_const).pow 2)

/-- Along the ray from the point `(i / 2, 1 / 2)` the square of the distance to it grows as the
square of the parameter. -/
theorem sqDist_add_smul (q : ℂ × ℝ) (s : ℝ) :
    sqDist (q + s • (q.1 - Complex.I / 2, q.2 - 1 / 2)) = (1 + s) ^ 2 * sqDist q := by
  have h1 : (q + s • (q.1 - Complex.I / 2, q.2 - 1 / 2)).1 - Complex.I / 2 =
      (1 + s) • (q.1 - Complex.I / 2) := by
    simp only [Prod.fst_add, Prod.smul_fst, add_smul, one_smul]
    abel
  have h2 : (q + s • (q.1 - Complex.I / 2, q.2 - 1 / 2)).2 - 1 / 2 = (1 + s) * (q.2 - 1 / 2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  rw [sqDist, h1, h2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sqDist]
  ring

/-- Away from the point `(i / 2, 1 / 2)` the differential of the square of the distance to it
does not vanish on the radial vector. -/
theorem fderiv_sqDist_ne_zero {q : ℂ × ℝ} (hq : 0 < sqDist q) :
    fderiv ℝ (fun q => sqDist q - 1 / 16) q (q.1 - Complex.I / 2, q.2 - 1 / 2) ≠ 0 := by
  have hd : HasFDerivAt (fun q => sqDist q - 1 / 16) (fderiv ℝ (fun q => sqDist q - 1 / 16) q)
      (q + (0 : ℝ) • (q.1 - Complex.I / 2, q.2 - 1 / 2)) := by
    rw [zero_smul, add_zero]
    exact (((contDiff_sqDist.sub contDiff_const).differentiable (by simp)) q).hasFDerivAt
  have h1 := hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_smul q (q.1 - Complex.I / 2, q.2 - 1 / 2))
  have h2 : HasDerivAt (fun s : ℝ => (1 + s) ^ 2 * sqDist q - 1 / 16) (2 * sqDist q) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (sqDist q)).sub_const
      (1 / 16)
    simpa using this
  have heq : ((fun q => sqDist q - 1 / 16) ∘
      fun s : ℝ => q + s • (q.1 - Complex.I / 2, q.2 - 1 / 2)) =
      fun s : ℝ => (1 + s) ^ 2 * sqDist q - 1 / 16 :=
    funext fun s => by rw [Function.comp_apply, sqDist_add_smul]
  rw [heq] at h1
  rw [h1.unique h2]
  positivity

/-- The round ball of radius `1 / 4` about the point `(i / 2, 1 / 2)` lies inside the cylinder
over the unit disc, on the side `1 / 4 ≤ im z` of the curtain over the real diameter. -/
theorem lt_of_sqDist_le {q : ℂ × ℝ} (hq : sqDist q ≤ 1 / 16) :
    ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < 1 ∧ 1 / 4 ≤ q.1.im := by
  have hq' : ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 16 := hq
  have h1 : ‖q.1 - Complex.I / 2‖ ≤ 1 / 4 := by
    nlinarith [norm_nonneg (q.1 - Complex.I / 2), sq_nonneg (q.2 - 1 / 2)]
  have h2 : -(1 / 4) ≤ q.2 - 1 / 2 ∧ q.2 - 1 / 2 ≤ 1 / 4 :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖q.1 - Complex.I / 2‖]) (by norm_num)
  have h3 : ‖Complex.I / 2‖ = 1 / 2 := by simp
  have h4 : ‖q.1‖ ≤ ‖q.1 - Complex.I / 2‖ + ‖Complex.I / 2‖ := by
    simpa using norm_add_le (q.1 - Complex.I / 2) (Complex.I / 2)
  have h5 : |(q.1 - Complex.I / 2).im| ≤ ‖q.1 - Complex.I / 2‖ := Complex.abs_im_le_norm _
  have h6 : (q.1 - Complex.I / 2).im = q.1.im - 1 / 2 := by simp
  rw [h6] at h5
  have h7 := abs_le.1 (h5.trans h1)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The points inside the open cylinder, other than the point `(i / 2, 1 / 2)`, form an open
set. -/
theorem isOpen_setOf_sqDist_pos :
    IsOpen {q : ℂ × ℝ | 0 < sqDist q ∧ ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < 1} :=
  (isOpen_lt continuous_const contDiff_sqDist.continuous).inter
    ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))

/-! ### A circle that touches the unit circle from the inside -/

/-- The circle of radius `1 / 2` about the point `1 / 2`, run from the point `1` with the
velocity `i / 2`. -/
theorem hasDerivAt_half_add_half_exp :
    HasDerivAt (fun θ : ℝ => (1 / 2 : ℂ) + 1 / 2 * Complex.exp (θ * Complex.I)) (Complex.I / 2)
      0 := by
  have h1 : HasDerivAt (fun w : ℂ => w * Complex.I) Complex.I ((0 : ℝ) : ℂ) := by
    simpa using (hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const Complex.I
  have h2 := (((Complex.hasDerivAt_exp _).comp _ h1).const_mul (1 / 2 : ℂ)).const_add (1 / 2 : ℂ)
  have h3 : HasDerivAt (fun w : ℂ => (1 / 2 : ℂ) + 1 / 2 * Complex.exp (w * Complex.I))
      (Complex.I / 2) ((0 : ℝ) : ℂ) := by
    have e : (1 / 2 : ℂ) * (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * Complex.I) =
        Complex.I / 2 := by
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
      ring
    rw [← e]
    exact h2
  exact h3.comp_ofReal

/-- The points `1 / 2 + exp (i θ) / 2` lie on the circle of radius `1 / 2` about the point
`1 / 2`. -/
theorem half_add_half_exp_mem_sphere (θ : ℝ) :
    (1 / 2 : ℂ) + 1 / 2 * Complex.exp (θ * Complex.I) ∈ sphere (1 / 2 : ℂ) (1 / 2) := by
  rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The equation of the circle of radius `1 / 2` about the point `1 / 2` is smooth. -/
theorem contDiff_circleEq :
    ContDiff ℝ ∞ fun z : ℂ => (z.re - 1 / 2) ^ 2 + z.im ^ 2 - 1 / 4 :=
  (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add (Complex.imCLM.contDiff.pow 2)).sub
    contDiff_const

/-- The differential of the equation of the circle of radius `1 / 2` about the point `1 / 2`. -/
theorem fderiv_circleEq_apply (q v : ℂ) :
    fderiv ℝ (fun z : ℂ => (z.re - 1 / 2) ^ 2 + z.im ^ 2 - 1 / 4) q v =
      2 * (q.re - 1 / 2) * v.re + 2 * q.im * v.im := by
  have h1 : HasFDerivAt (fun z : ℂ => z.re - 1 / 2) Complex.reCLM q :=
    Complex.reCLM.hasFDerivAt.sub_const _
  have h2 : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM q := Complex.imCLM.hasFDerivAt
  have h3 : HasFDerivAt (fun z : ℂ => (z.re - 1 / 2) ^ 2 + z.im ^ 2 - 1 / 4)
      ((2 • (q.re - 1 / 2) ^ (2 - 1)) • Complex.reCLM + (2 • q.im ^ (2 - 1)) • Complex.imCLM) q :=
    ((h1.pow 2).add (h2.pow 2)).sub_const (1 / 4)
  rw [h3.fderiv]
  simp

/-- The circle of radius `1 / 2` about the point `1 / 2` by its equation. -/
theorem mem_sphere_half_iff (z : ℂ) :
    z ∈ sphere (1 / 2 : ℂ) (1 / 2) ↔ (z.re - 1 / 2) ^ 2 + z.im ^ 2 - 1 / 4 = 0 := by
  have h := re_mul_re_add_im_mul_im (z - 1 / 2)
  have hre : (z - 1 / 2).re = z.re - 1 / 2 := by simp
  have him : (z - 1 / 2).im = z.im := by simp
  rw [hre, him] at h
  rw [mem_sphere_iff_norm]
  constructor
  · intro hz
    rw [hz] at h
    linarith
  · intro hz
    have h0 := norm_nonneg (z - 1 / 2)
    have : (‖z - 1 / 2‖ - 1 / 2) * (‖z - 1 / 2‖ + 1 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith

/-! ### Horizontal discs -/

/-- The height above the level `c` is a smooth function on the product of the plane and the
line. -/
theorem contDiff_snd_sub_const (c : ℝ) : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.2 - c :=
  contDiff_snd.sub contDiff_const

/-- The differential of the height above the level `c` takes the value `1` on the upward unit
vector. -/
theorem fderiv_snd_sub_const_apply (c : ℝ) (q : ℂ × ℝ) :
    fderiv ℝ (fun q : ℂ × ℝ => q.2 - c) q (0, 1) = 1 := by
  have h : HasFDerivAt (fun q : ℂ × ℝ => q.2 - c) (ContinuousLinearMap.snd ℝ ℂ ℝ) q :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.sub_const c
  rw [h.fderiv]
  rfl

/-! ### A smooth function that vanishes exactly on the round ball -/

/-- A smooth function on the product of the plane and the line whose zero set is the round ball
of radius `1 / 4` about the point `(i / 2, 1 / 2)`. -/
theorem contDiff_expNegInvGlue_sqDist :
    ContDiff ℝ ∞ fun q : ℂ × ℝ => expNegInvGlue (sqDist q - 1 / 16) :=
  expNegInvGlue.contDiff.comp (contDiff_sqDist.sub contDiff_const)

/-- The bump `expNegInvGlue (sqDist q - 1 / 16)` vanishes exactly where `sqDist q ≤ 1 / 16`. -/
theorem expNegInvGlue_sqDist_eq_zero_iff (q : ℂ × ℝ) :
    expNegInvGlue (sqDist q - 1 / 16) = 0 ↔ sqDist q ≤ 1 / 16 := by
  rw [expNegInvGlue.zero_iff_nonpos, sub_nonpos]

/-! ### The rotations of the cylinder about its axis -/

/-- The rotation of the cylinder about its axis by the angle `s π / 2`. -/
noncomputable def rotation (s : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (Complex.exp (((s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) * q.1, q.2)

/-- The rotations form a smooth family. -/
theorem contDiff_rotation : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => rotation x.1 x.2 := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => (((x.1 * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)).mul contDiff_const
  exact ((Complex.contDiff_exp.comp h1).mul (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)

/-- A rotation keeps the distance to the axis. -/
theorem norm_rotation_fst (s : ℝ) (q : ℂ × ℝ) : ‖(rotation s q).1‖ = ‖q.1‖ := by
  rw [rotation, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A rotation keeps the height. -/
theorem rotation_snd (s : ℝ) (q : ℂ × ℝ) : (rotation s q).2 = q.2 :=
  rfl

/-- The rotation by the opposite angle is the inverse rotation. -/
theorem rotation_neg_rotation (s : ℝ) (q : ℂ × ℝ) : rotation (-s) (rotation s q) = q := by
  refine Prod.ext ?_ rfl
  show Complex.exp (((-s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
    (Complex.exp (((s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) * q.1) = q.1
  rw [← mul_assoc, ← Complex.exp_add]
  have : ((-s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I +
      ((s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [this, Complex.exp_zero, one_mul]

/-- The rotation by the angle zero is the identity. -/
theorem rotation_zero (q : ℂ × ℝ) : rotation 0 q = q := by
  refine Prod.ext ?_ rfl
  show Complex.exp ((((0 : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) * q.1 = q.1
  rw [zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

/-- The rotation by a quarter of a turn multiplies the first coordinate by `i`. -/
theorem rotation_one (q : ℂ × ℝ) : rotation 1 q = (Complex.I * q.1, q.2) := by
  refine Prod.ext ?_ rfl
  show Complex.exp ((((1 : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) * q.1 = Complex.I * q.1
  rw [one_mul]
  push_cast
  rw [Complex.exp_mul_I]
  simp

/-! ### A round loop inside the disc and a cup under the upper disc -/

/-- The circle of radius `1 / 2` about the origin by its equation. -/
theorem mem_sphere_zero_half_iff (z : ℂ) :
    z ∈ sphere (0 : ℂ) (1 / 2) ↔ z.re ^ 2 + z.im ^ 2 - 1 / 4 = 0 := by
  have h := re_mul_re_add_im_mul_im z
  rw [mem_sphere_iff_norm, sub_zero]
  constructor
  · intro hz
    rw [hz] at h
    linarith
  · intro hz
    have h0 := norm_nonneg z
    have : (‖z‖ - 1 / 2) * (‖z‖ + 1 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith

/-- The equation of the circle of radius `1 / 2` about the origin is smooth. -/
theorem contDiff_loopEq : ContDiff ℝ ∞ fun z : ℂ => z.re ^ 2 + z.im ^ 2 - 1 / 4 :=
  ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub contDiff_const

/-- The differential of the equation of the circle of radius `1 / 2` about the origin. -/
theorem fderiv_loopEq_apply (q v : ℂ) :
    fderiv ℝ (fun z : ℂ => z.re ^ 2 + z.im ^ 2 - 1 / 4) q v =
      2 * q.re * v.re + 2 * q.im * v.im := by
  have h1 : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM q := Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM q := Complex.imCLM.hasFDerivAt
  have h3 : HasFDerivAt (fun z : ℂ => z.re ^ 2 + z.im ^ 2 - 1 / 4)
      ((2 • q.re ^ (2 - 1)) • Complex.reCLM + (2 • q.im ^ (2 - 1)) • Complex.imCLM) q :=
    ((h1.pow 2).add (h2.pow 2)).sub_const (1 / 4)
  rw [h3.fderiv]
  simp

/-- The equation of the sphere of radius `1 / 2` about the centre `(0, 1)` of the upper disc is
smooth. -/
theorem contDiff_cupEq :
    ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re ^ 2 + q.1.im ^ 2 + (q.2 - 1) ^ 2 - 1 / 4 :=
  ((((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add
    ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)).add
      ((contDiff_snd.sub contDiff_const).pow 2)).sub contDiff_const

/-- The differential of the equation of the sphere of radius `1 / 2` about the centre `(0, 1)`
of the upper disc. -/
theorem fderiv_cupEq_apply (q v : ℂ × ℝ) :
    fderiv ℝ (fun q : ℂ × ℝ => q.1.re ^ 2 + q.1.im ^ 2 + (q.2 - 1) ^ 2 - 1 / 4) q v =
      2 * q.1.re * v.1.re + 2 * q.1.im * v.1.im + 2 * (q.2 - 1) * v.2 := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => q.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℂ × ℝ => q.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have h3 : HasFDerivAt (fun q : ℂ × ℝ => q.2 - 1) (ContinuousLinearMap.snd ℝ ℂ ℝ) q :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.sub_const 1
  have h4 : HasFDerivAt (fun q : ℂ × ℝ => q.1.re ^ 2 + q.1.im ^ 2 + (q.2 - 1) ^ 2 - 1 / 4)
      ((2 • q.1.re ^ (2 - 1)) • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
        (2 • q.1.im ^ (2 - 1)) • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
        (2 • (q.2 - 1) ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℂ ℝ) q :=
    (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).sub_const (1 / 4)
  rw [h4.fderiv]
  simp

/-! ### A twist of the cylinder that fixes its boundary -/

/-- The twist of the cylinder about its axis by the angle `s (1 - ‖z‖ ^ 2) t (1 - t)` at the
point `(z, t)`: the angle vanishes on the boundary of the cylinder. -/
noncomputable def twist (s : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (Complex.exp (((s * ((1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2)) : ℝ) : ℂ) * Complex.I) * q.1, q.2)

/-- The twists form a smooth family. -/
theorem contDiff_twist : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => twist x.1 x.2 := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ =>
      x.1 * ((1 - ‖x.2.1‖ ^ 2) * x.2.2 * (1 - x.2.2)) :=
    contDiff_fst.mul (((contDiff_const.sub ((contDiff_fst.comp contDiff_snd).norm_sq ℝ)).mul
      (contDiff_snd.comp contDiff_snd)).mul (contDiff_const.sub (contDiff_snd.comp contDiff_snd)))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ =>
      ((x.1 * ((1 - ‖x.2.1‖ ^ 2) * x.2.2 * (1 - x.2.2)) : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const
  exact ((Complex.contDiff_exp.comp h2).mul (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)

/-- A twist keeps the distance to the axis. -/
theorem norm_twist_fst (s : ℝ) (q : ℂ × ℝ) : ‖(twist s q).1‖ = ‖q.1‖ := by
  rw [twist, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The twist by the opposite angle is the inverse twist. -/
theorem twist_neg_twist (s : ℝ) (q : ℂ × ℝ) : twist (-s) (twist s q) = q := by
  refine Prod.ext ?_ rfl
  show Complex.exp (((-s * ((1 - ‖(twist s q).1‖ ^ 2) * q.2 * (1 - q.2)) : ℝ) : ℂ) * Complex.I) *
    (Complex.exp (((s * ((1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2)) : ℝ) : ℂ) * Complex.I) * q.1) = q.1
  rw [norm_twist_fst, ← mul_assoc, ← Complex.exp_add]
  have : ((-s * ((1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2)) : ℝ) : ℂ) * Complex.I +
      ((s * ((1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2)) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [this, Complex.exp_zero, one_mul]

/-- The twist by the angle zero is the identity. -/
theorem twist_zero (q : ℂ × ℝ) : twist 0 q = q := by
  refine Prod.ext ?_ rfl
  show Complex.exp ((((0 : ℝ) * ((1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2)) : ℝ) : ℂ) * Complex.I) *
    q.1 = q.1
  rw [zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

/-- A twist fixes every point of the boundary of the cylinder. -/
theorem twist_eq_self (s : ℝ) {q : ℂ × ℝ} (h : ‖q.1‖ = 1 ∨ q.2 = 0 ∨ q.2 = 1) :
    twist s q = q := by
  have h0 : (1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2) = 0 := by
    rcases h with h | h | h <;> rw [h] <;> ring
  refine Prod.ext ?_ rfl
  show Complex.exp (((s * ((1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2)) : ℝ) : ℂ) * Complex.I) * q.1 = q.1
  rw [h0, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

/-- The inverse of the full twist. -/
theorem twist_neg_one (q : ℂ × ℝ) :
    twist (-1) q =
      (Complex.exp (-(((1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2) : ℝ) : ℂ) * Complex.I) * q.1, q.2) := by
  refine Prod.ext ?_ rfl
  show Complex.exp ((((-1 : ℝ) * ((1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2)) : ℝ) : ℂ) * Complex.I) *
    q.1 = Complex.exp (-(((1 - ‖q.1‖ ^ 2) * q.2 * (1 - q.2) : ℝ) : ℂ) * Complex.I) * q.1
  rw [neg_one_mul, Complex.ofReal_neg]

/-- The full twist moves the point `(1 / 2, 1 / 2)` off the real axis. -/
theorem twist_one_fst_im_ne_zero : (twist 1 ((1 / 2 : ℂ), (1 / 2 : ℝ))).1.im ≠ 0 := by
  have h1 : (twist 1 ((1 / 2 : ℂ), (1 / 2 : ℝ))).1 =
      Complex.exp (((3 / 16 : ℝ) : ℂ) * Complex.I) * (1 / 2) := by
    show Complex.exp ((((1 : ℝ) * ((1 - ‖(1 / 2 : ℂ)‖ ^ 2) * (1 / 2) * (1 - 1 / 2)) : ℝ) : ℂ) *
      Complex.I) * (1 / 2) = _
    congr 4
    norm_num
  have h2 : (Complex.exp (((3 / 16 : ℝ) : ℂ) * Complex.I) * (1 / 2)).im =
      Real.sin (3 / 16) / 2 := by
    have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [e, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im]
    ring
  rw [h1, h2]
  have h3 : 0 < Real.sin (3 / 16) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  positivity

/-! ### A saddle -/

/-- On the unit circle the product of the real and the imaginary part vanishes exactly at the
four points `1`, `-1`, `i` and `-i`. -/
theorem re_mul_im_eq_zero_iff_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z.re * z.im = 0 ↔ z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have h := re_mul_re_add_im_mul_im z
  rw [hz] at h
  constructor
  · intro h0
    rcases mul_eq_zero.1 h0 with hre | him
    · rw [hre] at h
      have : (z.im - 1) * (z.im + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h1 | h1
      · have him : z.im = 1 := by linarith
        exact Or.inr (Or.inr (Or.inl (Complex.ext (by simpa using hre) (by simpa using him))))
      · have him : z.im = -1 := by linarith
        exact Or.inr (Or.inr (Or.inr (Complex.ext (by simpa using hre) (by simpa using him))))
    · exact ((im_eq_zero_iff_of_norm_eq_one hz).1 him).elim Or.inl fun h => Or.inr (Or.inl h)
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Away from the origin the gradient `(y + c x, x + c y)` of the function
`x y - c (1 - x ^ 2 - y ^ 2) / 2` does not vanish when `c ^ 2 < 1`. -/
theorem saddle_grad_pos {x y c : ℝ} (h : x ≠ 0 ∨ y ≠ 0) (hc : c ^ 2 < 1) :
    0 < (y + c * x) ^ 2 + (x + c * y) ^ 2 := by
  by_contra hle
  have hA : y + c * x = 0 := by nlinarith [sq_nonneg (y + c * x), sq_nonneg (x + c * y)]
  have hB : x + c * y = 0 := by nlinarith [sq_nonneg (y + c * x), sq_nonneg (x + c * y)]
  have hy : y * (1 - c ^ 2) = 0 := by linear_combination hA - c * hB
  have hx : x * (1 - c ^ 2) = 0 := by linear_combination hB - c * hA
  have h1 : 1 - c ^ 2 ≠ 0 := by linarith
  rcases h with h | h
  · exact h ((mul_eq_zero.1 hx).resolve_right h1)
  · exact h ((mul_eq_zero.1 hy).resolve_right h1)

/-- The function `2 x y - c (1 - x ^ 2 - y ^ 2)` on the plane is smooth. -/
theorem contDiff_saddleLevel (c : ℝ) :
    ContDiff ℝ ∞ fun z : ℂ => 2 * z.re * z.im - c * (1 - (z.re ^ 2 + z.im ^ 2)) :=
  ((contDiff_const.mul Complex.reCLM.contDiff).mul Complex.imCLM.contDiff).sub
    (contDiff_const.mul (contDiff_const.sub
      ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))))

/-- The differential of the function `2 x y - c (1 - x ^ 2 - y ^ 2)` on the plane. -/
theorem fderiv_saddleLevel_apply (c : ℝ) (q v : ℂ) :
    fderiv ℝ (fun z : ℂ => 2 * z.re * z.im - c * (1 - (z.re ^ 2 + z.im ^ 2))) q v =
      (2 * q.im + 2 * c * q.re) * v.re + (2 * q.re + 2 * c * q.im) * v.im := by
  have h1 : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM q := Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM q := Complex.imCLM.hasFDerivAt
  have h3 := ((h1.const_mul 2).mul h2).sub
    ((((h1.pow 2).add (h2.pow 2)).const_sub 1).const_mul c)
  have h4 : fderiv ℝ (fun z : ℂ => 2 * z.re * z.im - c * (1 - (z.re ^ 2 + z.im ^ 2))) q = _ :=
    h3.fderiv
  rw [h4]
  simp
  ring

/-- The function `2 x y - (t - 1 / 2) (1 - x ^ 2 - y ^ 2)` on the product of the plane and the
line is smooth. -/
theorem contDiff_saddle :
    ContDiff ℝ ∞ fun q : ℂ × ℝ =>
      2 * q.1.re * q.1.im - (q.2 - 1 / 2) * (1 - (q.1.re ^ 2 + q.1.im ^ 2)) :=
  ((contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst)).mul
    (Complex.imCLM.contDiff.comp contDiff_fst)).sub
    ((contDiff_snd.sub contDiff_const).mul (contDiff_const.sub
      (((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add
        ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2))))

/-- The differential of the function `2 x y - (t - 1 / 2) (1 - x ^ 2 - y ^ 2)`. -/
theorem fderiv_saddle_apply (q v : ℂ × ℝ) :
    fderiv ℝ (fun q : ℂ × ℝ =>
      2 * q.1.re * q.1.im - (q.2 - 1 / 2) * (1 - (q.1.re ^ 2 + q.1.im ^ 2))) q v =
      (2 * q.1.im + 2 * (q.2 - 1 / 2) * q.1.re) * v.1.re +
        (2 * q.1.re + 2 * (q.2 - 1 / 2) * q.1.im) * v.1.im -
        (1 - (q.1.re ^ 2 + q.1.im ^ 2)) * v.2 := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => q.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℂ × ℝ => q.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have h3 : HasFDerivAt (fun q : ℂ × ℝ => q.2 - 1 / 2) (ContinuousLinearMap.snd ℝ ℂ ℝ) q :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.sub_const (1 / 2)
  have h4 := ((h1.const_mul 2).mul h2).sub (h3.mul (((h1.pow 2).add (h2.pow 2)).const_sub 1))
  have h5 : fderiv ℝ (fun q : ℂ × ℝ =>
      2 * q.1.re * q.1.im - (q.2 - 1 / 2) * (1 - (q.1.re ^ 2 + q.1.im ^ 2))) q = _ := h4.fderiv
  rw [h5]
  simp
  ring

end CylinderModels

end BarNatan
