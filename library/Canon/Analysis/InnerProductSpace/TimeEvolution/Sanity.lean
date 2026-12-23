import Canon.Analysis.InnerProductSpace.TimeEvolution
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for time-evolution operators
-/

namespace TimeEvolutionOperatorSanity

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Evolution for no time is the identity. -/
theorem op_zero (Φ : TimeEvolutionOperator H) : Φ.op 0 = 1 := by
  have h : Φ.op 0 * Φ.op 0 = Φ.op 0 := by
    have h0 := Φ.op_comp_op 0 0
    rwa [add_zero] at h0
  have hu := Unitary.star_mul_self_of_mem (Φ.op_mem_unitary 0)
  calc Φ.op 0 = star (Φ.op 0) * (Φ.op 0 * Φ.op 0) := by rw [← mul_assoc, hu, one_mul]
    _ = 1 := by rw [h, hu]

/-- Evolution backwards in time is the adjoint, the inverse, of the evolution forwards. -/
theorem op_neg (Φ : TimeEvolutionOperator H) (t : ℝ) : Φ.op (-t) = star (Φ.op t) := by
  have h : Φ.op (-t) * Φ.op t = 1 := by
    have h0 := Φ.op_comp_op (-t) t
    rwa [neg_add_cancel, op_zero] at h0
  calc Φ.op (-t) = Φ.op (-t) * (Φ.op t * star (Φ.op t)) := by
        rw [Unitary.mul_star_self_of_mem (Φ.op_mem_unitary t), mul_one]
    _ = star (Φ.op t) := by rw [← mul_assoc, h, one_mul]

/-- Evolution operators commute with one another. -/
theorem op_comm (Φ : TimeEvolutionOperator H) (s t : ℝ) :
    Φ.op s ∘L Φ.op t = Φ.op t ∘L Φ.op s := by
  rw [Φ.op_comp_op, Φ.op_comp_op, add_comm]

/-- Evolution preserves the inner product of states: transition amplitudes do not change. -/
theorem inner_op_op (Φ : TimeEvolutionOperator H) (t : ℝ) (x y : H) :
    ⟪Φ.op t x, Φ.op t y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (Φ.op t).inner_map_map_of_mem_unitary (Φ.op_mem_unitary t) x y

/-- Evolution preserves the norm of a state. -/
theorem norm_op_apply (Φ : TimeEvolutionOperator H) (t : ℝ) (x : H) : ‖Φ.op t x‖ = ‖x‖ :=
  (Φ.op t).norm_map_of_mem_unitary (Φ.op_mem_unitary t) x

/-- The evolution of a system all of whose states have energy `E`: the phase
`Φ_t = e^{-itE}`. -/
noncomputable def phase (E : ℝ) : TimeEvolutionOperator H where
  op t := Complex.exp (-(t * E : ℝ) * Complex.I) • (1 : H →L[ℂ] H)
  op_mem_unitary t := by
    have h : (starRingEnd ℂ) (Complex.exp (-(t * E : ℝ) * Complex.I)) *
        Complex.exp (-(t * E : ℝ) * Complex.I) = 1 := by
      rw [Complex.conj_mul', ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
      norm_num
    rw [Unitary.mem_iff, star_smul, star_one, Complex.star_def]
    constructor
    · rw [smul_mul_smul_comm, one_mul, h, one_smul]
    · rw [smul_mul_smul_comm, one_mul, mul_comm, h, one_smul]
  op_comp_op t t' := by
    change (_ • (1 : H →L[ℂ] H)) * (_ • (1 : H →L[ℂ] H)) = _
    rw [smul_mul_smul_comm, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- The phase evolution of energy `1` on the line `ℂ` is `-1` at time `π`: a real evolution, not
the identity. -/
theorem phase_one_pi : (phase 1 : TimeEvolutionOperator ℂ).op Real.pi = -1 := by
  change Complex.exp (-((Real.pi * 1 : ℝ) : ℂ) * Complex.I) • (1 : ℂ →L[ℂ] ℂ) = -1
  rw [mul_one, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  ext
  simp

/-- There is an evolution that is not the identity at time `π`. -/
theorem exists_op_pi_ne_one : ∃ Φ : TimeEvolutionOperator ℂ, Φ.op Real.pi ≠ 1 := by
  refine ⟨phase 1, ?_⟩
  rw [phase_one_pi]
  intro h
  have h1 := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) h
  norm_num at h1

/-- The rotation of the plane by the angle `t`, as a complex matrix. -/
noncomputable def rotationMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos t : ℂ), -(Real.sin t : ℂ); (Real.sin t : ℂ), (Real.cos t : ℂ)]

/-- Rotations compose by adding angles. -/
theorem rotationMatrix_mul (t t' : ℝ) :
    rotationMatrix t * rotationMatrix t' = rotationMatrix (t + t') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- The conjugate transpose of a rotation is the rotation by the opposite angle. -/
theorem star_rotationMatrix (t : ℝ) : star (rotationMatrix t) = rotationMatrix (-t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin,
      Complex.conj_ofReal]

/-- The rotation by the angle zero is the identity. -/
theorem rotationMatrix_zero : rotationMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix]

/-- Precession of a two-level system: the evolution `e^{-itσ_y}`, which rotates the plane of
states by the angle `t`. -/
noncomputable def precession : TimeEvolutionOperator (EuclideanSpace ℂ (Fin 2)) where
  op t := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (rotationMatrix t)
  op_mem_unitary t := by
    rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, star_rotationMatrix,
      rotationMatrix_mul, rotationMatrix_mul, neg_add_cancel, add_neg_cancel, rotationMatrix_zero,
      map_one]
    exact ⟨rfl, rfl⟩
  op_comp_op t t' := by
    rw [← ContinuousLinearMap.mul_def, ← map_mul, rotationMatrix_mul]

/-- After the time `π / 2` precession has turned the first basis state into the second: this
evolution is not a phase. -/
theorem precession_pi_div_two :
    precession.op (Real.pi / 2) (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
  change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (rotationMatrix (Real.pi / 2))
    (EuclideanSpace.single 0 1) = _
  ext i
  fin_cases i <;> simp [rotationMatrix, Matrix.mulVec, dotProduct]

/-- Exponential growth `t ↦ e^t` composes additively but is not unitary: it is no time
evolution. -/
theorem not_exists_growth :
    ¬ ∃ Φ : TimeEvolutionOperator ℂ, ∀ t, Φ.op t = (Real.exp t : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  rintro ⟨Φ, h⟩
  have h1 := norm_op_apply Φ 1 1
  rw [h] at h1
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one,
    Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, norm_one, Real.exp_eq_one_iff] at h1
  exact one_ne_zero h1

/-- The constant family `-1` is unitary but does not compose additively: it is no time
evolution. -/
theorem not_exists_const :
    ¬ ∃ Φ : TimeEvolutionOperator ℂ, ∀ t, Φ.op t = -1 := by
  rintro ⟨Φ, h⟩
  have h0 := op_zero Φ
  rw [h] at h0
  have h1 := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) h0
  norm_num at h1

end TimeEvolutionOperatorSanity
