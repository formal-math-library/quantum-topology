import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Changes of a framing of a plane and their angles

A change of basis of a plane with positive determinant is a rotation followed by a triangular
change with positive diagonal. A real angle of the rotation gives a path to the identity through
changes of basis with positive determinant.

## Main declarations

* `CobordismLow.IsAngle`: a real angle of the first row of a two-by-two matrix.
* `CobordismLow.angleHomotopy`: the path from the identity to a matrix given by such an angle.
* `CobordismLow.contDiffOn_of_isAngle`: a continuous angle of a smooth family is smooth.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace CobordismLow

variable {A : Fin 2 → Fin 2 → ℝ} {φ : ℝ}

/-- The first row of `A` is a positive multiple of `(cos φ, sin φ)`. -/
def IsAngle (A : Fin 2 → Fin 2 → ℝ) (φ : ℝ) : Prop :=
  ∃ r > 0, A 0 0 = r * cos φ ∧ A 0 1 = r * sin φ

/-- The length of the first row of a matrix. -/
def rowNorm (A : Fin 2 → Fin 2 → ℝ) : ℝ := √(A 0 0 ^ 2 + A 0 1 ^ 2)

/-- The direction of the first row of a matrix, as a point of the circle. -/
def rowDirection (A : Fin 2 → Fin 2 → ℝ) : Circle :=
  Circle.exp (Complex.arg ⟨A 0 0, A 0 1⟩)

/-- A matrix of positive determinant has a nonzero first row. -/
theorem rowNorm_pos_of_det_ne_zero (h : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0) : 0 < rowNorm A := by
  refine sqrt_pos.mpr (lt_of_le_of_ne (by positivity) fun h0 ↦ h ?_)
  have h1 : A 0 0 = 0 := by nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1)]
  have h2 : A 0 1 = 0 := by nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1)]
  simp [h1, h2]

/-- The cosine and the sine of an angle of a matrix are the normalised entries of its first row. -/
theorem IsAngle.eq_rowNorm (h : IsAngle A φ) :
    A 0 0 = rowNorm A * cos φ ∧ A 0 1 = rowNorm A * sin φ := by
  obtain ⟨r, hr, h0, h1⟩ := h
  have : rowNorm A = r := by
    rw [rowNorm, h0, h1, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hr.le]
  rw [this]
  exact ⟨h0, h1⟩

/-- The angles of a matrix with nonzero first row are the real lifts of its direction. -/
theorem isAngle_iff_exp_eq (h : 0 < rowNorm A) :
    IsAngle A φ ↔ Circle.exp φ = rowDirection A := by
  set z : ℂ := ⟨A 0 0, A 0 1⟩
  have hz : ‖z‖ = rowNorm A := by
    rw [Complex.norm_def, Complex.normSq_apply, rowNorm]
    simp only [z, sq]
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hz ▸ h)
  constructor
  · intro ha
    obtain ⟨h0, h1⟩ := ha.eq_rowNorm
    apply Circle.ext
    have hmul := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at hmul
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne') ?_
    rw [rowDirection, Circle.coe_exp, Circle.coe_exp, hmul]
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re, z, h0]
    · simp [Complex.exp_ofReal_mul_I_im, z, h1]
  · intro he
    have he' := congrArg (fun w : Circle ↦ (rowNorm A : ℂ) * w) he
    simp only [rowDirection, Circle.coe_exp] at he'
    rw [show (rowNorm A : ℂ) * Complex.exp (z.arg * Complex.I) = z from
      hz ▸ Complex.norm_mul_exp_arg_mul_I z] at he'
    refine ⟨rowNorm A, h, ?_, ?_⟩
    · simpa [Complex.exp_ofReal_mul_I_re, z] using (congrArg Complex.re he').symm
    · simpa [Complex.exp_ofReal_mul_I_im, z] using (congrArg Complex.im he').symm

/-- The direction of the first row is continuous where that row is nonzero. -/
theorem continuousOn_rowDirection :
    ContinuousOn rowDirection {A | 0 < rowNorm A} := by
  have hn : Continuous rowNorm := by unfold rowNorm; fun_prop
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_induced_rng.mpr ?_
  have h00 : Continuous fun A : {A | 0 < rowNorm A} ↦ A.1 0 0 :=
    (continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
  have h01 : Continuous fun A : {A | 0 < rowNorm A} ↦ A.1 0 1 :=
    (continuous_apply (1 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
  refine Continuous.congr (f := fun A : {A | 0 < rowNorm A} ↦
    ((A.1 0 0 : ℂ) + (A.1 0 1 : ℂ) * Complex.I) / (rowNorm A.1 : ℂ)) ?_ fun A ↦ ?_
  · exact ((Complex.continuous_ofReal.comp h00).add
      ((Complex.continuous_ofReal.comp h01).mul continuous_const)).div
      (Complex.continuous_ofReal.comp (hn.comp continuous_subtype_val))
      fun A ↦ Complex.ofReal_ne_zero.mpr A.2.ne'
  · obtain ⟨h0, h1⟩ :=
      ((isAngle_iff_exp_eq (φ := Complex.arg ⟨A.1 0 0, A.1 0 1⟩) A.2).mpr rfl).eq_rowNorm
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr A.2.ne')]
    change _ = (Circle.exp (Complex.arg ⟨A.1 0 0, A.1 0 1⟩) : ℂ) * _
    rw [Circle.coe_exp]
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re]
      linarith
    · simp [Complex.exp_ofReal_mul_I_im]
      linarith

/-- A continuous angle of a smooth family of matrices is smooth. -/
theorem contDiffOn_of_isAngle {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V}
    {M : V → Fin 2 → Fin 2 → ℝ} {ψ : V → ℝ} {n : ℕ∞} (hM : ContDiffOn ℝ n M s)
    (hψ : ContinuousOn ψ s) (h : ∀ p ∈ s, IsAngle (M p) (ψ p)) : ContDiffOn ℝ n ψ s := by
  have hpos : ∀ p ∈ s, 0 < (M p 0 0) ^ 2 + (M p 0 1) ^ 2 := fun p hp ↦ by
    obtain ⟨r, hr, h0, h1⟩ := h p hp
    rw [h0, h1, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    positivity
  have h00 : ContDiffOn ℝ n (fun p ↦ M p 0 0) s := contDiffOn_pi.1 (contDiffOn_pi.1 hM 0) 0
  have h01 : ContDiffOn ℝ n (fun p ↦ M p 0 1) s := contDiffOn_pi.1 (contDiffOn_pi.1 hM 0) 1
  intro p hp
  set a := ψ p
  have hev : ∀ᶠ q in 𝓝[s] p, ψ q - a ∈ Ioo (-(π / 2)) (π / 2) :=
    ((hψ p hp).sub continuousWithinAt_const).eventually
      (isOpen_Ioo.mem_nhds (by simp [pi_pos]))
  refine ((contDiffWithinAt_const (c := a)).add (ContDiffWithinAt.arctan
    (f := fun q ↦ (M q 0 1 * cos a - M q 0 0 * sin a) / (M q 0 0 * cos a + M q 0 1 * sin a))
    (((h01 p hp).mul contDiffWithinAt_const |>.sub ((h00 p hp).mul contDiffWithinAt_const)).div
      ((h00 p hp).mul contDiffWithinAt_const |>.add ((h01 p hp).mul contDiffWithinAt_const))
      ?_))).congr_of_eventuallyEq_of_mem ?_ hp
  · obtain ⟨r, hr, h0, h1⟩ := h p hp
    rw [h0, h1]
    have : r * cos a * cos a + r * sin a * sin a = r := by
      linear_combination r * cos_sq_add_sin_sq a
    linarith
  · filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
    obtain ⟨r, hr, h0, h1⟩ := h q hqs
    rw [h0, h1, show r * sin (ψ q) * cos a - r * cos (ψ q) * sin a = r * sin (ψ q - a) by
        rw [sin_sub]; ring,
      show r * cos (ψ q) * cos a + r * sin (ψ q) * sin a = r * cos (ψ q - a) by
        rw [cos_sub]; ring,
      mul_div_mul_left _ _ hr.ne', ← tan_eq_sin_div_cos, arctan_tan hq.1 hq.2]
    ring

/-- The parameter moved into the unit interval. -/
def unitClamp (τ : ℝ) : ℝ := max 0 (min 1 τ)

/-- The clamped parameter is the projection onto the unit interval. -/
theorem unitClamp_eq_projIcc (τ : ℝ) : unitClamp τ = Set.projIcc 0 1 zero_le_one τ :=
  rfl

/-- The path of matrices from the identity, at parameter `0`, to `A`, at parameter `1`, given by an
angle `φ` of `A`: the angle grows linearly and the triangular part is interpolated linearly. -/
def angleHomotopy (A : Fin 2 → Fin 2 → ℝ) (φ τ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  let σ := unitClamp τ
  let r := rowNorm A
  let a := 1 - σ + σ * r
  let b := σ * ((A 1 0 * A 0 0 + A 1 1 * A 0 1) / r)
  let c := 1 - σ + σ * ((A 0 0 * A 1 1 - A 0 1 * A 1 0) / r)
  ![![a * cos (σ * φ), a * sin (σ * φ)],
    ![b * cos (σ * φ) - c * sin (σ * φ), b * sin (σ * φ) + c * cos (σ * φ)]]

/-- The path starts at the identity. -/
theorem angleHomotopy_zero (A : Fin 2 → Fin 2 → ℝ) (φ : ℝ) :
    angleHomotopy A φ 0 = ![![1, 0], ![0, 1]] := by
  simp [angleHomotopy, unitClamp]

/-- The path ends at the matrix. -/
theorem angleHomotopy_one (h : IsAngle A φ) : angleHomotopy A φ 1 = A := by
  obtain ⟨h0, h1⟩ := h.eq_rowNorm
  have hr : rowNorm A ≠ 0 := fun hr ↦ by
    obtain ⟨r, hr', h0', h1'⟩ := h
    rw [hr, zero_mul] at h0 h1
    rw [h0, h1] at *
    nlinarith [cos_sq_add_sin_sq φ, mul_pos hr' hr']
  have := cos_sq_add_sin_sq φ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [angleHomotopy, unitClamp, h0, h1] <;> field_simp <;> grind

/-- Every matrix on the path has positive determinant. -/
theorem angleHomotopy_det_pos (hA : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0) (φ τ : ℝ) :
    0 < angleHomotopy A φ τ 0 0 * angleHomotopy A φ τ 1 1 -
      angleHomotopy A φ τ 0 1 * angleHomotopy A φ τ 1 0 := by
  have hr := rowNorm_pos_of_det_ne_zero hA.ne'
  have hy : 0 < (A 0 0 * A 1 1 - A 0 1 * A 1 0) / rowNorm A := div_pos hA hr
  have h0 : 0 ≤ unitClamp τ := le_max_left _ _
  have h1 : unitClamp τ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have ha : ∀ r : ℝ, 0 < r → 0 < 1 - unitClamp τ + unitClamp τ * r := fun r hr ↦ by
    rcases h1.lt_or_eq with h | h
    · have := mul_nonneg h0 hr.le
      linarith
    · simp [h, hr]
  simp only [angleHomotopy, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine lt_of_lt_of_eq (mul_pos (ha _ hr) (ha _ hy)) ?_
  linear_combination -(1 - unitClamp τ + unitClamp τ * rowNorm A) *
    (1 - unitClamp τ + unitClamp τ * ((A 0 0 * A 1 1 - A 0 1 * A 1 0) / rowNorm A)) *
    cos_sq_add_sin_sq (unitClamp τ * φ)

/-- The path of the identity with angle zero is constant. -/
theorem angleHomotopy_self (τ : ℝ) :
    angleHomotopy ![![1, 0], ![0, 1]] 0 τ = ![![1, 0], ![0, 1]] := by
  simp [angleHomotopy, rowNorm]

/-- The path depends smoothly on the matrix and the angle, for each value of the parameter. -/
theorem contDiffOn_angleHomotopy (τ : ℝ) {n : ℕ∞} :
    ContDiffOn ℝ n (fun x : (Fin 2 → Fin 2 → ℝ) × ℝ ↦ angleHomotopy x.1 x.2 τ)
      {x | 0 < rowNorm x.1} := by
  intro x hx
  have hm : ∀ k l : Fin 2, ContDiffWithinAt ℝ n (fun y : (Fin 2 → Fin 2 → ℝ) × ℝ ↦ y.1 k l)
      {x | 0 < rowNorm x.1} x := fun k l ↦
    contDiffWithinAt_pi.1 (contDiffWithinAt_pi.1 contDiffWithinAt_fst k) l
  have hsq : x.1 0 0 ^ 2 + x.1 0 1 ^ 2 ≠ 0 := fun h ↦
    (show rowNorm x.1 ≠ 0 from ne_of_gt hx) (by rw [rowNorm, h, sqrt_zero])
  have hr : ContDiffWithinAt ℝ n (fun y : (Fin 2 → Fin 2 → ℝ) × ℝ ↦ rowNorm y.1)
      {x | 0 < rowNorm x.1} x :=
    (((hm 0 0).pow 2).add ((hm 0 1).pow 2)).sqrt hsq
  have hk : ∀ k : ℝ, ContDiffWithinAt ℝ n (fun _ : (Fin 2 → Fin 2 → ℝ) × ℝ ↦ k)
      {x | 0 < rowNorm x.1} x := fun k ↦ contDiffWithinAt_const
  have hφ := (hk (unitClamp τ)).mul contDiffWithinAt_snd
  have ha := (hk (1 - unitClamp τ)).add ((hk (unitClamp τ)).mul hr)
  have hb := (hk (unitClamp τ)).mul
    ((((hm 1 0).mul (hm 0 0)).add ((hm 1 1).mul (hm 0 1))).div hr (ne_of_gt hx))
  have hc := (hk (1 - unitClamp τ)).add ((hk (unitClamp τ)).mul
    ((((hm 0 0).mul (hm 1 1)).sub ((hm 0 1).mul (hm 1 0))).div hr (ne_of_gt hx)))
  have hcos := hφ.cos
  have hsin := hφ.sin
  refine contDiffWithinAt_pi.2 fun i ↦ contDiffWithinAt_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j
  exacts [ha.mul hcos, ha.mul hsin, (hb.mul hcos).sub (hc.mul hsin),
    (hb.mul hsin).add (hc.mul hcos)]

/-- The path at a smoothly varying parameter between zero and one is smooth. -/
theorem contDiffOn_angleHomotopy₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {M : E → Fin 2 → Fin 2 → ℝ} {ψ p : E → ℝ} {n : ℕ∞} (hM : ContDiffOn ℝ n M s)
    (hψ : ContDiffOn ℝ n ψ s) (hp : ContDiffOn ℝ n p s) (hpos : ∀ x ∈ s, 0 < rowNorm (M x))
    (h01 : ∀ x ∈ s, p x ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ n (fun x ↦ angleHomotopy (M x) (ψ x) (p x)) s := by
  have hm : ∀ k l : Fin 2, ContDiffOn ℝ n (fun x ↦ M x k l) s := fun k l ↦
    contDiffOn_pi.1 (contDiffOn_pi.1 hM k) l
  have hr : ContDiffOn ℝ n (fun x ↦ rowNorm (M x)) s :=
    (((hm 0 0).pow 2).add ((hm 0 1).pow 2)).sqrt fun x hx h ↦
      (hpos x hx).ne' (by rw [rowNorm, h, sqrt_zero])
  have hne : ∀ x ∈ s, rowNorm (M x) ≠ 0 := fun x hx ↦ (hpos x hx).ne'
  have h1 := (contDiffOn_const (c := (1 : ℝ)) (s := s) (n := (n : WithTop ℕ∞))).sub hp
  have ha := h1.add (hp.mul hr)
  have hb := hp.mul ((((hm 1 0).mul (hm 0 0)).add ((hm 1 1).mul (hm 0 1))).div hr hne)
  have hc := h1.add (hp.mul ((((hm 0 0).mul (hm 1 1)).sub ((hm 0 1).mul (hm 1 0))).div hr hne))
  have hφ := hp.mul hψ
  have hσ : ∀ x ∈ s, unitClamp (p x) = p x := fun x hx ↦ by
    rw [unitClamp, min_eq_right (h01 x hx).2, max_eq_right (h01 x hx).1]
  refine contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j
  exacts [(ha.mul hφ.cos).congr fun x hx ↦ by simp [angleHomotopy, hσ x hx],
    (ha.mul hφ.sin).congr fun x hx ↦ by simp [angleHomotopy, hσ x hx],
    ((hb.mul hφ.cos).sub (hc.mul hφ.sin)).congr fun x hx ↦ by simp [angleHomotopy, hσ x hx],
    ((hb.mul hφ.sin).add (hc.mul hφ.cos)).congr fun x hx ↦ by simp [angleHomotopy, hσ x hx]]

/-- The path depends continuously on the matrix, the angle and the parameter together. -/
theorem continuousOn_angleHomotopy :
    ContinuousOn (fun x : ((Fin 2 → Fin 2 → ℝ) × ℝ) × ℝ ↦ angleHomotopy x.1.1 x.1.2 x.2)
      {x | 0 < rowNorm x.1.1} := by
  have hc : Continuous unitClamp := by unfold unitClamp; fun_prop
  have hn : Continuous rowNorm := by unfold rowNorm; fun_prop
  have hr : ∀ x ∈ {x : ((Fin 2 → Fin 2 → ℝ) × ℝ) × ℝ | 0 < rowNorm x.1.1},
      rowNorm x.1.1 ≠ 0 := fun _ h ↦ h.ne'
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [angleHomotopy] <;> fun_prop (disch := assumption)

end CobordismLow
