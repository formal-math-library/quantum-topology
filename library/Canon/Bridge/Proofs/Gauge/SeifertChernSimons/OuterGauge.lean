import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Axis
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Path
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.SectorForm
import Canon.Other.Proofs.Lemmas.Manifold.GaugeCovariance

/-!
# The gauge at the outer end of the pair of pants

The connection `α₁ ω₁ X₁ + α₂ ω₂ X₂`, with `ω_j` the closed angular forms about `∓2` and `X_j`
the axis at `u_j`, is carried to `α₃ dθ X₃` far out, `θ` the angle about `-2`, by an explicit gauge when the rotations by
`2π α₁` and `2π α₂` compose to the one by `2π α₃`.  That gauge extends to the plane, constant on
a disc about both holes.

## Main results

* `Gauge.gaugeTransformed_outerGauge`, `Gauge.exists_planarGauge`.
-/

noncomputable section

open Matrix Filter Set Complex
open scoped ContDiff Topology

attribute [-simp] Complex.ofReal_sin Complex.ofReal_cos

namespace Gauge

/-- The rotation by `t` about the axis at `u`. -/
def conjRotation (u : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  u * diagonalRotation t * uᴴ

/-- The axis at `u`. -/
def conjAxis (u : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := u * suAxis * uᴴ

variable {u : Matrix (Fin 2) (Fin 2) ℂ}

theorem diagonalRotation_mem (t : ℝ) : diagonalRotation t ∈ specialUnitaryGroup (Fin 2) ℂ := by
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_mul_self_axisRotation]
  · have h := Real.sin_sq_add_cos_sq t
    simp [diagonalRotation, det_fin_two, Complex.ext_iff]
    constructor <;> linarith

theorem conjRotation_mem (hu : u ∈ specialUnitaryGroup (Fin 2) ℂ) (t : ℝ) :
    conjRotation u t ∈ specialUnitaryGroup (Fin 2) ℂ :=
  mul_mem (mul_mem hu (diagonalRotation_mem t)) (star (⟨u, hu⟩ : specialUnitaryGroup (Fin 2) ℂ)).2

theorem conjRotation_zero (hu : u ∈ unitaryGroup (Fin 2) ℂ) : conjRotation u 0 = 1 := by
  rw [conjRotation, diagonalRotation_zero, mul_one]
  exact mem_unitaryGroup_iff.1 hu

theorem conjRotation_add (hu : u ∈ unitaryGroup (Fin 2) ℂ) (s t : ℝ) :
    conjRotation u (s + t) = conjRotation u s * conjRotation u t := by
  have h : uᴴ * u = 1 := mem_unitaryGroup_iff'.1 hu
  simp only [conjRotation, diagonalRotation_add, mul_assoc]
  rw [← mul_assoc uᴴ u, h, one_mul]

theorem conjTranspose_mul_self_conjRotation (hu : u ∈ unitaryGroup (Fin 2) ℂ) (t : ℝ) :
    (conjRotation u t)ᴴ * conjRotation u t = 1 := by
  have h : uᴴ * u = 1 := mem_unitaryGroup_iff'.1 hu
  simp only [conjRotation, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc uᴴ u, h, one_mul, ← mul_assoc (diagonalRotation t)ᴴ,
    conjTranspose_mul_self_axisRotation, one_mul]
  exact mem_unitaryGroup_iff.1 hu

theorem conjTranspose_conjRotation_conj_conjAxis (hu : u ∈ unitaryGroup (Fin 2) ℂ) (t : ℝ) :
    (conjRotation u t)ᴴ * conjAxis u * conjRotation u t = conjAxis u := by
  have h : uᴴ * u = 1 := mem_unitaryGroup_iff'.1 hu
  simp only [conjRotation, conjAxis, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc uᴴ u, h, one_mul, ← mul_assoc uᴴ u, h, one_mul, ← mul_assoc suAxis,
    suAxis_mul_axisRotation, mul_assoc, ← mul_assoc (diagonalRotation t)ᴴ,
    conjTranspose_mul_self_axisRotation, one_mul]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem differentiableAt_conjRotation {φ : V → ℝ} {y : V} (hφ : DifferentiableAt ℝ φ y)
    (i j : Fin 2) : DifferentiableAt ℝ (fun z => conjRotation u (φ z) i j) y :=
  Canon.differentiableAt_entry_mul (p := fun z => u * diagonalRotation (φ z)) (q := fun _ => uᴴ)
    (Canon.differentiableAt_entry_mul (p := fun _ => u) (fun _ _ => differentiableAt_const _)
      fun i j => (hasFDerivAt_axisRotation_comp hφ.hasFDerivAt i j).differentiableAt)
    (fun _ _ => differentiableAt_const _) i j

theorem matrixDeriv_conjRotation (hu : u ∈ unitaryGroup (Fin 2) ℂ) {φ : V → ℝ} {y : V}
    (hφ : DifferentiableAt ℝ φ y) (v : V) :
    Canon.matrixDeriv (fun z => conjRotation u (φ z)) y v =
      fderiv ℝ φ y v • (conjRotation u (φ y) * conjAxis u) := by
  have h : uᴴ * u = 1 := mem_unitaryGroup_iff'.1 hu
  have h0 : ∀ C : Matrix (Fin 2) (Fin 2) ℂ, Canon.matrixDeriv (fun _ : V => C) y v = 0 :=
    fun C => by
    ext i j
    simp [Canon.matrixDeriv]
  have hr := fun i j => (hasFDerivAt_axisRotation_comp hφ.hasFDerivAt i j).differentiableAt
  simp only [conjRotation]
  rw [Canon.matrixDeriv_mul (g := fun z => u * diagonalRotation (φ z)) (h := fun _ : V => uᴴ)
      (Canon.differentiableAt_entry_mul (p := fun _ => u) (fun _ _ => differentiableAt_const _) hr)
      (fun _ _ => differentiableAt_const _),
    Canon.matrixDeriv_mul (g := fun _ : V => u) (h := fun z => diagonalRotation (φ z))
      (fun _ _ => differentiableAt_const _) hr,
    h0, h0, zero_mul, zero_add, mul_zero, add_zero,
    matrixDeriv_axisRotation_comp hφ.hasFDerivAt]
  simp only [conjAxis, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc uᴴ u, h, one_mul]

theorem contDiffAt_conjRotation {φ : V → ℝ} {y : V} (hφ : ContDiffAt ℝ ∞ φ y) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z => conjRotation u (φ z) i j) y := by
  have hc := ofRealCLM.contDiff.contDiffAt.comp y (Real.contDiff_cos.contDiffAt.comp y hφ)
  have hs := (ofRealCLM.contDiff.contDiffAt.comp y (Real.contDiff_sin.contDiffAt.comp y hφ)).mul
    (contDiffAt_const (c := I))
  have hD : ∀ p q, ContDiffAt ℝ ∞ (fun z => diagonalRotation (φ z) p q) y := fun p q => by
    fin_cases p <;> fin_cases q
    exacts [hc.add hs, contDiffAt_const, contDiffAt_const, hc.sub hs]
  simp only [conjRotation, Matrix.mul_apply]
  exact ContDiffAt.sum fun l _ =>
    (ContDiffAt.sum fun p _ => contDiffAt_const.mul (hD p l)).mul contDiffAt_const

theorem contDiffAt_entry_mul₃ {A B C : V → Matrix (Fin 2) (Fin 2) ℂ} {y : V}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) y)
    (hB : ∀ i j, ContDiffAt ℝ ∞ (fun z => B z i j) y)
    (hC : ∀ i j, ContDiffAt ℝ ∞ (fun z => C z i j) y) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z => (A z * B z * C z) i j) y := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun l _ => (ContDiffAt.sum fun p _ => (hA i p).mul (hB p l)).mul (hC l j)

/-- Undoing two rotations about fixed axes, of which the first is trivial or the second is
stationary, and turning about a third leaves only the third. -/
theorem gaugeTransformed_three_rotations {u₁ u₂ u₃ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : u₁ ∈ unitaryGroup (Fin 2) ℂ) (h₂ : u₂ ∈ unitaryGroup (Fin 2) ℂ)
    (h₃ : u₃ ∈ unitaryGroup (Fin 2) ℂ) {f₁ f₂ f₃ : V → ℝ} {y : V}
    (d₁ : DifferentiableAt ℝ f₁ y) (d₂ : DifferentiableAt ℝ f₂ y)
    (d₃ : DifferentiableAt ℝ f₃ y) {v : V} (hf : f₁ y = 0 ∨ fderiv ℝ f₂ y v = 0) :
    (conjRotation u₁ (-f₁ y) * conjRotation u₂ (-f₂ y) * conjRotation u₃ (f₃ y))ᴴ *
          (fderiv ℝ f₁ y v • conjAxis u₁ + fderiv ℝ f₂ y v • conjAxis u₂) *
          (conjRotation u₁ (-f₁ y) * conjRotation u₂ (-f₂ y) * conjRotation u₃ (f₃ y)) +
        Canon.pureGauge (fun z => conjRotation u₁ (-f₁ z) * conjRotation u₂ (-f₂ z) *
          conjRotation u₃ (f₃ z)) y v = fderiv ℝ f₃ y v • conjAxis u₃ := by
  rw [Canon.pureGauge, Canon.matrixDeriv_mul
      (g := fun z => conjRotation u₁ (-f₁ z) * conjRotation u₂ (-f₂ z))
      (h := fun z => conjRotation u₃ (f₃ z))
      (Canon.differentiableAt_entry_mul (differentiableAt_conjRotation d₁.neg)
        (differentiableAt_conjRotation d₂.neg)) (differentiableAt_conjRotation d₃),
    Canon.matrixDeriv_mul (g := fun z => conjRotation u₁ (-f₁ z))
      (h := fun z => conjRotation u₂ (-f₂ z)) (differentiableAt_conjRotation d₁.neg)
      (differentiableAt_conjRotation d₂.neg),
    matrixDeriv_conjRotation (φ := fun z => -f₁ z) h₁ d₁.neg,
    matrixDeriv_conjRotation (φ := fun z => -f₂ z) h₂ d₂.neg,
    matrixDeriv_conjRotation h₃ d₃, fderiv_fun_neg, fderiv_fun_neg]
  set A := conjRotation u₁ (-f₁ y) with hAdef
  set B := conjRotation u₂ (-f₂ y)
  set C := conjRotation u₃ (f₃ y)
  set X := conjAxis u₁
  set Y := conjAxis u₂
  have hA : Aᴴ * A = 1 := conjTranspose_mul_self_conjRotation h₁ _
  have hB : Bᴴ * B = 1 := conjTranspose_mul_self_conjRotation h₂ _
  have hC : Cᴴ * C = 1 := conjTranspose_mul_self_conjRotation h₃ _
  have eA : ∀ Z, Aᴴ * (A * Z) = Z := fun Z => by rw [← mul_assoc, hA, one_mul]
  have eB : ∀ Z, Bᴴ * (B * Z) = Z := fun Z => by rw [← mul_assoc, hB, one_mul]
  have eC : ∀ Z, Cᴴ * (C * Z) = Z := fun Z => by rw [← mul_assoc, hC, one_mul]
  have eX : ∀ Z, Aᴴ * (X * (A * Z)) = X * Z := fun Z => by
    rw [← mul_assoc, ← mul_assoc, conjTranspose_conjRotation_conj_conjAxis h₁]
  have eY : ∀ Z, Bᴴ * (Y * (B * Z)) = Y * Z := fun Z => by
    rw [← mul_assoc, ← mul_assoc, conjTranspose_conjRotation_conj_conjAxis h₂]
  simp only [_root_.neg_apply, conjTranspose_mul, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, neg_smul, neg_mul, mul_neg, mul_assoc, eA, eB, eC, eX]
  rcases hf with h | h
  · have hA1 : A = 1 := by rw [hAdef, h, neg_zero, conjRotation_zero h₁]
    simp only [hA1, conjTranspose_one, one_mul, eY]
    abel
  · simp [h]

/-- The angle about `-2` less its cut-off branch. -/
def leftAngle (z : ℂ) : ℝ := (z + 2).arg - holeBump (z + 2)

/-- The angle about `2` less the cut-off branch of the mirror image. -/
def rightAngle (z : ℂ) : ℝ := (z - 2).arg - holeBump (2 - z)

/-- The connection `α₁ ω₁ X₁ + α₂ ω₂ X₂`. -/
def sectorConnection (u₁ u₂ : Matrix (Fin 2) (Fin 2) ℂ) (α₁ α₂ : ℝ) (z v : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (α₁ * sectorForm z v) • conjAxis u₁ + (α₂ * sectorForm (-z) (-v)) • conjAxis u₂

/-- The gauge at the outer end. -/
def outerGauge (u₁ u₂ u₃ : Matrix (Fin 2) (Fin 2) ℂ) (α₁ α₂ α₃ : ℝ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  conjRotation u₁ (-(α₁ * leftAngle z)) * conjRotation u₂ (-(α₂ * rightAngle z)) *
    conjRotation u₃ (α₃ * (z + 2).arg)

/-- The same gauge left of the origin, with the cut of the angles turned to the right. -/
def outerGaugeLeft (u₁ u₂ u₃ : Matrix (Fin 2) (Fin 2) ℂ) (α₁ α₂ α₃ : ℝ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  conjRotation u₁ (-(α₁ * ((-(z + 2)).arg + Real.pi - holeBump (z + 2)))) *
    conjRotation u₂ (-(α₂ * Real.pi)) * conjRotation u₃ (α₃ * ((-(z + 2)).arg + Real.pi))

variable {u₁ u₂ u₃ : Matrix (Fin 2) (Fin 2) ℂ} {α₁ α₂ α₃ : ℝ} {z : ℂ}

theorem two_lt_norm_of_four_lt (hz : 4 < ‖z‖) : 2 < ‖z + 2‖ ∧ 2 < ‖2 - z‖ := by
  constructor
  · have := norm_sub_le (z + 2) 2
    simp at this
    linarith
  · have := norm_sub_le (2 : ℂ) (2 - z)
    simp at this
    linarith

theorem leftAngle_eq_zero (hz : 4 < ‖z‖) (hre : -2 ≤ z.re) : leftAngle z = 0 := by
  have h := (two_lt_norm_of_four_lt hz).1
  rw [leftAngle, holeBump_eq_arg (by nlinarith) (by simp; linarith), sub_self]

theorem rightAngle_eq_of_re_lt (hz : 4 < ‖z‖) (hre : z.re < 2) :
    rightAngle z = if 0 < z.im ∨ z.im = 0 then Real.pi else -Real.pi := by
  have h := (two_lt_norm_of_four_lt hz).2
  rw [rightAngle, holeBump_eq_arg (by nlinarith) (by simp; linarith),
    show 2 - z = -(z - 2) by ring]
  rcases lt_trichotomy z.im 0 with him | him | him
  · rw [arg_neg_eq_arg_add_pi_of_im_neg (x := z - 2) (by simpa using him),
      if_neg (by rintro (h | h) <;> linarith)]
    ring
  · rw [if_pos (Or.inr him),
      (arg_eq_zero_iff (z := -(z - 2))).2 ⟨by simp; linarith, by simp [him]⟩,
      (arg_eq_pi_iff (z := z - 2)).2 ⟨by simp; linarith, by simp [him]⟩, sub_zero]
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos (x := z - 2) (by simpa using him), if_pos (Or.inl him)]
    ring

theorem arg_add_two_eq (hz : 4 < ‖z‖) (hre : z.re < 0) :
    (z + 2).arg = if 0 < z.im ∨ z.im = 0 then (-(z + 2)).arg + Real.pi
      else (-(z + 2)).arg + Real.pi - 2 * Real.pi := by
  rcases lt_trichotomy z.im 0 with him | him | him
  · rw [arg_neg_eq_arg_add_pi_of_im_neg (by simpa using him),
      if_neg (by rintro (h | h) <;> linarith)]
    ring
  · have h2 : z.re < -2 := by
      have h := abs_re_eq_norm.2 him
      rw [abs_of_neg hre] at h
      linarith
    rw [if_pos (Or.inr him), (arg_eq_pi_iff (z := z + 2)).2 ⟨by simp; linarith, by simp [him]⟩,
      (arg_eq_zero_iff (z := -(z + 2))).2 ⟨by simp; linarith, by simp [him]⟩, zero_add]
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using him), if_pos (Or.inl him)]
    ring

theorem leftAngle_eq_of_re_neg (hz : 4 < ‖z‖) (hre : z.re < 0) :
    leftAngle z = if 0 < z.im ∨ z.im = 0 then (-(z + 2)).arg + Real.pi - holeBump (z + 2)
      else (-(z + 2)).arg + Real.pi - holeBump (z + 2) - 2 * Real.pi := by
  rw [leftAngle, arg_add_two_eq hz hre]
  split_ifs <;> ring

/-- Left of the origin the two forms of the gauge agree. -/
theorem outerGauge_eq_left (h₁ : u₁ ∈ unitaryGroup (Fin 2) ℂ) (h₂ : u₂ ∈ unitaryGroup (Fin 2) ℂ)
    (h₃ : u₃ ∈ unitaryGroup (Fin 2) ℂ)
    (hrel : conjRotation u₃ (2 * Real.pi * α₃) = conjRotation u₂ (Real.pi * α₂) *
      conjRotation u₁ (2 * Real.pi * α₁) * conjRotation u₂ (Real.pi * α₂))
    (hz : 4 < ‖z‖) (hre : z.re < 0) :
    outerGauge u₁ u₂ u₃ α₁ α₂ α₃ z = outerGaugeLeft u₁ u₂ u₃ α₁ α₂ α₃ z := by
  rw [outerGauge, outerGaugeLeft, leftAngle_eq_of_re_neg hz hre,
    rightAngle_eq_of_re_lt hz (by linarith), arg_add_two_eq hz hre]
  split_ifs with hc
  · rfl
  set s := (-(z + 2)).arg + Real.pi - holeBump (z + 2)
  set t := (-(z + 2)).arg + Real.pi
  rw [show -(α₁ * (s - 2 * Real.pi)) = -(α₁ * s) + 2 * Real.pi * α₁ by ring,
    show α₃ * (t - 2 * Real.pi) = -(2 * Real.pi * α₃) + α₃ * t by ring,
    show -(α₂ * -Real.pi) = Real.pi * α₂ by ring, conjRotation_add h₁, conjRotation_add h₃]
  have key : conjRotation u₁ (2 * Real.pi * α₁) * conjRotation u₂ (Real.pi * α₂) *
      conjRotation u₃ (-(2 * Real.pi * α₃)) = conjRotation u₂ (-(α₂ * Real.pi)) := by
    have e : conjRotation u₁ (2 * Real.pi * α₁) * conjRotation u₂ (Real.pi * α₂) =
        conjRotation u₂ (-(α₂ * Real.pi)) * conjRotation u₃ (2 * Real.pi * α₃) := by
      rw [hrel, ← mul_assoc, ← mul_assoc, ← conjRotation_add h₂,
        show -(α₂ * Real.pi) + Real.pi * α₂ = 0 by ring, conjRotation_zero h₂, one_mul]
    rw [e, mul_assoc, ← conjRotation_add h₃, add_neg_cancel, conjRotation_zero h₃, mul_one]
  rw [← key]
  simp only [mul_assoc]

theorem outerGauge_mem (h₁ : u₁ ∈ specialUnitaryGroup (Fin 2) ℂ)
    (h₂ : u₂ ∈ specialUnitaryGroup (Fin 2) ℂ) (h₃ : u₃ ∈ specialUnitaryGroup (Fin 2) ℂ) (z : ℂ) :
    outerGauge u₁ u₂ u₃ α₁ α₂ α₃ z ∈ specialUnitaryGroup (Fin 2) ℂ :=
  mul_mem (mul_mem (conjRotation_mem h₁ _) (conjRotation_mem h₂ _)) (conjRotation_mem h₃ _)

theorem mem_slitPlane_add_two (hz : 4 < ‖z‖) (hs : z ∈ slitPlane) :
    z + 2 ∈ slitPlane ∧ z - 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hs
  rcases hs with hs | hs
  · constructor
    · exact mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
    · rcases eq_or_ne z.im 0 with him | him
      · refine mem_slitPlane_iff.2 (Or.inl ?_)
        have h := abs_re_eq_norm.2 him
        rw [abs_of_pos hs] at h
        simp
        linarith
      · exact mem_slitPlane_iff.2 (Or.inr (by simpa using him))
  · exact ⟨mem_slitPlane_iff.2 (Or.inr (by simpa using hs)),
      mem_slitPlane_iff.2 (Or.inr (by simpa using hs))⟩

theorem contDiffAt_leftAngle (hz : 4 < ‖z‖) (hs : z ∈ slitPlane) :
    ContDiffAt ℝ ∞ leftAngle z := by
  have h0 : z + 2 ≠ 0 := fun h => by
    have := (two_lt_norm_of_four_lt hz).1
    rw [h, norm_zero] at this
    linarith
  have hadd : ContDiffAt ℝ ∞ (fun y : ℂ => y + 2) z := contDiffAt_id.add contDiffAt_const
  exact ((contDiffAt_arg (mem_slitPlane_add_two hz hs).1).comp z hadd).sub
    ((contDiffAt_holeBump h0).comp z hadd)

theorem contDiffAt_rightAngle (hz : 4 < ‖z‖) (hs : z ∈ slitPlane) :
    ContDiffAt ℝ ∞ rightAngle z := by
  have h0 : 2 - z ≠ 0 := fun h => by
    have := (two_lt_norm_of_four_lt hz).2
    rw [h, norm_zero] at this
    linarith
  exact ((contDiffAt_arg (mem_slitPlane_add_two hz hs).2).comp z
      (contDiffAt_id.sub contDiffAt_const)).sub
    ((contDiffAt_holeBump h0).comp z (contDiffAt_const.sub contDiffAt_id))

theorem fderiv_leftAngle (hz : 4 < ‖z‖) (hs : z ∈ slitPlane) (v : ℂ) :
    fderiv ℝ leftAngle z v = sectorForm z v := by
  have h0 : z + 2 ≠ 0 := fun h => by
    have := (two_lt_norm_of_four_lt hz).1
    rw [h, norm_zero] at this
    linarith
  have hs' := (mem_slitPlane_add_two hz hs).1
  have hadd : HasFDerivAt (fun y : ℂ => y + 2) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).add_const 2
  have h : HasFDerivAt leftAngle _ z :=
    (((contDiffAt_arg hs').differentiableAt (by simp)).hasFDerivAt.comp z hadd).sub
      (((contDiffAt_holeBump h0).differentiableAt (by simp)).hasFDerivAt.comp z hadd)
  rw [h.fderiv, sectorForm, ← fderiv_arg_apply hs']
  simp

theorem fderiv_rightAngle (hz : 4 < ‖z‖) (hs : z ∈ slitPlane) (v : ℂ) :
    fderiv ℝ rightAngle z v = sectorForm (-z) (-v) := by
  have h0 : 2 - z ≠ 0 := fun h => by
    have := (two_lt_norm_of_four_lt hz).2
    rw [h, norm_zero] at this
    linarith
  have hs' := (mem_slitPlane_add_two hz hs).2
  have hA := ((contDiffAt_arg hs').differentiableAt (by simp)).hasFDerivAt
  have hB := ((contDiffAt_holeBump h0).differentiableAt (by simp)).hasFDerivAt
  have hsub : HasFDerivAt (fun y : ℂ => y - 2) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).sub_const 2
  have hsub' : HasFDerivAt (fun y : ℂ => 2 - y) (-ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_sub 2
  have h : HasFDerivAt rightAngle _ z := (HasFDerivAt.comp (f := fun y : ℂ => y - 2) z hA hsub).sub
    (HasFDerivAt.comp (f := fun y : ℂ => 2 - y) z hB hsub')
  rw [h.fderiv, sectorForm, show -z + 2 = 2 - z by ring,
    show -v / (2 - z) = v / (z - 2) by rw [← neg_sub z 2, neg_div_neg_eq],
    ← fderiv_arg_apply hs']
  simp

/-- Far out the outer gauge is smooth. -/
theorem contDiffAt_outerGauge (h₁ : u₁ ∈ unitaryGroup (Fin 2) ℂ)
    (h₂ : u₂ ∈ unitaryGroup (Fin 2) ℂ) (h₃ : u₃ ∈ unitaryGroup (Fin 2) ℂ)
    (hrel : conjRotation u₃ (2 * Real.pi * α₃) = conjRotation u₂ (Real.pi * α₂) *
      conjRotation u₁ (2 * Real.pi * α₁) * conjRotation u₂ (Real.pi * α₂))
    (hz : 4 < ‖z‖) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => outerGauge u₁ u₂ u₃ α₁ α₂ α₃ y i j) z := by
  by_cases hre : z.re < 0
  · have he : (fun y => outerGauge u₁ u₂ u₃ α₁ α₂ α₃ y i j) =ᶠ[𝓝 z]
        fun y => outerGaugeLeft u₁ u₂ u₃ α₁ α₂ α₃ y i j := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz,
        (isOpen_lt continuous_re continuous_const).mem_nhds hre] with y h h'
      rw [outerGauge_eq_left h₁ h₂ h₃ hrel h h']
    refine ContDiffAt.congr_of_eventuallyEq ?_ he
    by_cases hs : z + 2 = 0
    · exact absurd (two_lt_norm_of_four_lt hz).1 (by simp [hs])
    have hneg : ContDiffAt ℝ ∞ (fun y : ℂ => -(y + 2)) z :=
      (contDiffAt_id.add contDiffAt_const).neg
    have hs' : -(z + 2) ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      rcases eq_or_ne z.im 0 with him | him
      · refine Or.inl ?_
        have := abs_re_eq_norm.2 him
        rw [abs_of_neg hre] at this
        simp
        linarith
      · exact Or.inr (by simpa using him)
    have hA : ContDiffAt ℝ ∞ (fun y : ℂ => (-(y + 2)).arg + Real.pi - holeBump (y + 2)) z :=
      (((contDiffAt_arg hs').comp z hneg).add contDiffAt_const).sub
        ((contDiffAt_holeBump hs).comp z (contDiffAt_id.add contDiffAt_const))
    have hθ : ContDiffAt ℝ ∞ (fun y : ℂ => (-(y + 2)).arg + Real.pi) z :=
      ((contDiffAt_arg hs').comp z hneg).add contDiffAt_const
    exact contDiffAt_entry_mul₃
      (A := fun y => conjRotation u₁ (-(α₁ * ((-(y + 2)).arg + Real.pi - holeBump (y + 2)))))
      (B := fun _ => conjRotation u₂ (-(α₂ * Real.pi)))
      (C := fun y => conjRotation u₃ (α₃ * ((-(y + 2)).arg + Real.pi)))
      (contDiffAt_conjRotation (contDiffAt_const.mul hA).neg) (fun _ _ => contDiffAt_const)
      (contDiffAt_conjRotation (contDiffAt_const.mul hθ)) i j
  · have hs : z ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      rcases (not_lt.1 hre).lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr fun him => ?_
        have := abs_re_eq_norm.2 him
        rw [← h, abs_zero] at this
        linarith
    exact contDiffAt_entry_mul₃
      (A := fun y => conjRotation u₁ (-(α₁ * leftAngle y)))
      (B := fun y => conjRotation u₂ (-(α₂ * rightAngle y)))
      (C := fun y => conjRotation u₃ (α₃ * (y + 2).arg))
      (contDiffAt_conjRotation (contDiffAt_const.mul (contDiffAt_leftAngle hz hs)).neg)
      (contDiffAt_conjRotation (contDiffAt_const.mul (contDiffAt_rightAngle hz hs)).neg)
      (contDiffAt_conjRotation (contDiffAt_const.mul
        (((contDiffAt_arg (mem_slitPlane_add_two hz hs).1)).comp z
          (contDiffAt_id.add contDiffAt_const)))) i j

theorem fderiv_const_mul_apply {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (c : ℝ) (v : ℂ) :
    fderiv ℝ (fun y => c * f y) z v = c * fderiv ℝ f z v := by
  simp [fderiv_const_mul hf c]

/-- Far out the sector connection becomes `α₃ dθ X₃`. -/
theorem gaugeTransformed_outerGauge (h₁ : u₁ ∈ unitaryGroup (Fin 2) ℂ)
    (h₂ : u₂ ∈ unitaryGroup (Fin 2) ℂ) (h₃ : u₃ ∈ unitaryGroup (Fin 2) ℂ)
    (hrel : conjRotation u₃ (2 * Real.pi * α₃) = conjRotation u₂ (Real.pi * α₂) *
      conjRotation u₁ (2 * Real.pi * α₁) * conjRotation u₂ (Real.pi * α₂))
    (hz : 4 < ‖z‖) (v : ℂ) :
    (outerGauge u₁ u₂ u₃ α₁ α₂ α₃ z)ᴴ * sectorConnection u₁ u₂ α₁ α₂ z v *
        outerGauge u₁ u₂ u₃ α₁ α₂ α₃ z + Canon.pureGauge (outerGauge u₁ u₂ u₃ α₁ α₂ α₃) z v =
      (α₃ * (v / (z + 2)).im) • conjAxis u₃ := by
  by_cases hre : z.re < 0
  · have hnb : ∀ᶠ y in 𝓝 z, outerGauge u₁ u₂ u₃ α₁ α₂ α₃ y =
        outerGaugeLeft u₁ u₂ u₃ α₁ α₂ α₃ y := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz,
        (isOpen_lt continuous_re continuous_const).mem_nhds hre] with y h h'
      exact outerGauge_eq_left h₁ h₂ h₃ hrel h h'
    have hp : Canon.pureGauge (outerGauge u₁ u₂ u₃ α₁ α₂ α₃) z v =
        Canon.pureGauge (outerGaugeLeft u₁ u₂ u₃ α₁ α₂ α₃) z v := by
      rw [Canon.pureGauge, Canon.pureGauge, hnb.self_of_nhds]
      refine congrArg (HMul.hMul _) ?_
      ext i j
      have e : (fun y => outerGauge u₁ u₂ u₃ α₁ α₂ α₃ y i j) =ᶠ[𝓝 z]
          fun y => outerGaugeLeft u₁ u₂ u₃ α₁ α₂ α₃ y i j :=
        hnb.mono fun y hy => congrFun (congrFun hy i) j
      simp [Canon.matrixDeriv, e.fderiv_eq]
    have hR : sectorForm (-z) (-v) = 0 := by
      refine sectorForm_eq_zero ?_ (by simp; linarith) _
      rw [show -z + 2 = 2 - z by ring]
      linarith [(two_lt_norm_of_four_lt hz).2]
    have hs : -(z + 2) ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      rcases eq_or_ne z.im 0 with him | him
      · refine Or.inl ?_
        have := abs_re_eq_norm.2 him
        rw [abs_of_neg hre] at this
        simp
        linarith
      · exact Or.inr (by simpa using him)
    have h0 : z + 2 ≠ 0 := fun h => slitPlane_ne_zero hs (by simp [h])
    have hadd : HasFDerivAt (fun y : ℂ => y + 2) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).add_const 2
    have hA := ((contDiffAt_arg hs).differentiableAt (by simp)).hasFDerivAt
    have hB := ((contDiffAt_holeBump h0).differentiableAt (by simp)).hasFDerivAt
    have hadd' : HasFDerivAt (fun y : ℂ => -(y + 2)) (-ContinuousLinearMap.id ℝ ℂ) z := hadd.neg
    have hg : HasFDerivAt (fun y : ℂ => (-(y + 2)).arg + Real.pi - holeBump (y + 2)) _ z :=
      ((HasFDerivAt.comp (f := fun y : ℂ => -(y + 2)) z hA hadd').add_const Real.pi).sub
        (HasFDerivAt.comp (f := fun y : ℂ => y + 2) z hB hadd)
    have hθ : HasFDerivAt (fun y : ℂ => (-(y + 2)).arg + Real.pi) _ z :=
      (HasFDerivAt.comp (f := fun y : ℂ => -(y + 2)) z hA hadd').add_const Real.pi
    have e := gaugeTransformed_three_rotations (v := v) h₁ h₂ h₃
      (f₁ := fun y => α₁ * ((-(y + 2)).arg + Real.pi - holeBump (y + 2)))
      (f₂ := fun _ => α₂ * Real.pi) (f₃ := fun y => α₃ * ((-(y + 2)).arg + Real.pi))
      (hg.differentiableAt.const_mul α₁) (differentiableAt_const _)
      (hθ.differentiableAt.const_mul α₃) (Or.inr (by simp))
    have d1 : fderiv ℝ (fun y => α₁ * ((-(y + 2)).arg + Real.pi - holeBump (y + 2))) z v =
        α₁ * sectorForm z v := by
      rw [fderiv_const_mul_apply hg.differentiableAt, hg.fderiv, sectorForm,
        show v / (z + 2) = -v / -(z + 2) by rw [neg_div_neg_eq], ← fderiv_arg_apply hs]
      simp
    have d3 : fderiv ℝ (fun y => α₃ * ((-(y + 2)).arg + Real.pi)) z v =
        α₃ * (v / (z + 2)).im := by
      rw [fderiv_const_mul_apply hθ.differentiableAt, hθ.fderiv,
        show v / (z + 2) = -v / -(z + 2) by rw [neg_div_neg_eq], ← fderiv_arg_apply hs]
      simp
    simp only [d1, d3, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply,
      zero_smul, add_zero] at e
    rw [hp, hnb.self_of_nhds, sectorConnection, hR, mul_zero, zero_smul, add_zero]
    exact e
  · have hs : z ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      rcases (not_lt.1 hre).lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr fun him => ?_
        have := abs_re_eq_norm.2 him
        rw [← h, abs_zero] at this
        linarith
    have hL := (contDiffAt_leftAngle hz hs).differentiableAt (by simp)
    have hR := (contDiffAt_rightAngle hz hs).differentiableAt (by simp)
    have hs2 := (mem_slitPlane_add_two hz hs).1
    have hadd : HasFDerivAt (fun y : ℂ => y + 2) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).add_const 2
    have hA := ((contDiffAt_arg hs2).differentiableAt (by simp)).hasFDerivAt
    have hT : HasFDerivAt (fun y : ℂ => (y + 2).arg) _ z :=
      HasFDerivAt.comp (f := fun y : ℂ => y + 2) z hA hadd
    have e := gaugeTransformed_three_rotations (v := v) h₁ h₂ h₃
      (f₁ := fun y => α₁ * leftAngle y) (f₂ := fun y => α₂ * rightAngle y)
      (f₃ := fun y => α₃ * (y + 2).arg) (hL.const_mul α₁) (hR.const_mul α₂)
      (hT.differentiableAt.const_mul α₃)
      (Or.inl (by simp [leftAngle_eq_zero hz (by linarith [not_lt.1 hre])]))
    simp only [fderiv_const_mul_apply hL, fderiv_const_mul_apply hR,
      fderiv_const_mul_apply hT.differentiableAt, hT.fderiv, ContinuousLinearMap.comp_id,
      fderiv_leftAngle hz hs, fderiv_rightAngle hz hs, fderiv_arg_apply hs2] at e
    exact e

/-- The outer gauge extends to the plane, constant on the disc of radius `5`. -/
theorem exists_planarGauge (h₁ : u₁ ∈ specialUnitaryGroup (Fin 2) ℂ)
    (h₂ : u₂ ∈ specialUnitaryGroup (Fin 2) ℂ) (h₃ : u₃ ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hrel : conjRotation u₃ (2 * Real.pi * α₃) = conjRotation u₂ (Real.pi * α₂) *
      conjRotation u₁ (2 * Real.pi * α₁) * conjRotation u₂ (Real.pi * α₂)) :
    ∃ (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i j, ContDiff ℝ ∞ fun z => G z i j) ∧ (∀ z, G z ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ z, ‖z‖ ≤ 5 → G z = g) ∧
      ∀ z, 26 ≤ ‖z‖ ^ 2 → G z = outerGauge u₁ u₂ u₃ α₁ α₂ α₃ z := by
  set q := fun z => Canon.firstColumnVector (outerGauge u₁ u₂ u₃ α₁ α₂ α₃ z)
  have hmem := fun z => outerGauge_mem (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) h₁ h₂ h₃ z
  have hq : ∀ z, 4 < ‖z‖ → ContDiffAt ℝ ∞ q z := fun z hz =>
    contDiffAt_firstColumnVector fun i j => contDiffAt_outerGauge
      (mem_specialUnitaryGroup_iff.1 h₁).1 (mem_specialUnitaryGroup_iff.1 h₂).1
      (mem_specialUnitaryGroup_iff.1 h₃).1 hrel hz i j
  have hglue : ∀ r : ℝ, 4 < r → ∀ (p : EuclideanSpace ℝ (Fin 4)),
      ContDiff ℝ ∞ fun z => (1 - radialCutoff r z) • p + radialCutoff r z • q z := by
    intro r hr p
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : 4 < ‖z‖
    · exact ((contDiffAt_const.sub (contDiff_radialCutoff r).contDiffAt).smul
        contDiffAt_const).add ((contDiff_radialCutoff r).contDiffAt.smul (hq z hz))
    · refine (contDiffAt_const (c := p)).congr_of_eventuallyEq ?_
      have hzr : ‖z‖ < r := lt_of_le_of_lt (not_lt.1 hz) hr
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hzr] with y hy
      simp [radialCutoff_of_le (le_of_lt hy)]
  obtain ⟨p, hp1, hp⟩ := exists_unit_forall_ne_smul (V := ℂ) (by simp [finrank_real_complex])
    ((hglue (9 / 2) (by norm_num) 0).of_le (by simp))
  set w := fun z => (1 - radialCutoff 5 z) • p + radialCutoff 5 z • q z
  have hw : ∀ z, w z ≠ 0 := by
    intro z h
    by_cases hz : ‖z‖ ≤ 5
    · simp [w, radialCutoff_of_le hz] at h
      simp [h] at hp1
    have h1 : radialCutoff (9 / 2) z = 1 := radialCutoff_of_ge (by nlinarith [not_le.1 hz])
    rcases eq_or_ne (1 - radialCutoff 5 z) 0 with hc | hc
    · simp [w, ← sub_eq_zero.1 hc] at h
      exact ne_zero_of_mem_unit_sphere ⟨_, Canon.firstColumnVector_mem (hmem z)⟩ h
    · refine hp z (-((1 - radialCutoff 5 z)⁻¹ * radialCutoff 5 z)) ?_
      have h' := eq_neg_of_add_eq_zero_left h
      simp only [h1, one_smul, smul_zero, zero_add]
      rw [neg_smul, mul_smul, ← smul_neg, ← h', inv_smul_smul₀ hc]
  refine ⟨fun z => directionMatrix (w z), directionMatrix p, fun i j =>
    contDiff_iff_contDiffAt.2 fun z =>
      contDiffAt_directionMatrix (hglue 5 (by norm_num) p).contDiffAt (hw z) i j,
    fun z => directionMatrix_mem (hw z), fun z hz => ?_, fun z hz => ?_⟩
  · simp [w, radialCutoff_of_le hz]
  · simp [w, radialCutoff_of_ge (show (5 : ℝ) ^ 2 + 1 ≤ ‖z‖ ^ 2 by linarith), q,
      directionMatrix_firstColumnVector (hmem z)]

end Gauge

end
