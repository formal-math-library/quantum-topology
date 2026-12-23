/-
Unitary frames of the plane.
-/
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# Unitary frames of the plane

A unitary `2 × 2` matrix is fixed by its first column and its determinant.  So a non-zero vector
`v` and a non-zero number `z` give exactly one unitary matrix whose first column is `v / |v|` and
whose determinant is `z / |z|`, the frame of `(v, z)`, and it is equivariant.

## Main definitions

* `UnitaryFrame.length v`, `UnitaryFrame.frame v z`.

## Main results

* `UnitaryFrame.unitary_ext`, `UnitaryFrame.frame_mulVec`.
-/

open Matrix ComplexConjugate

namespace UnitaryFrame

/-- A unitary matrix in terms of its first column and its determinant. -/
theorem unitary_eq (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    g.1 = !![g.1 0 0, -(g.1.det * conj (g.1 1 0)); g.1 1 0, g.1.det * conj (g.1 0 0)] := by
  have h1 : star g.1 * g.1 = 1 := Matrix.UnitaryGroup.star_mul_self g
  have h : g.1.adjugate = g.1.det • star g.1 := by
    calc g.1.adjugate = (star g.1 * g.1) * g.1.adjugate := by rw [h1, one_mul]
      _ = g.1.det • star g.1 := by rw [mul_assoc, mul_adjugate, mul_smul_comm, mul_one]
  rw [adjugate_fin_two] at h
  have h00 : g.1 1 1 = g.1.det * conj (g.1 0 0) := by simpa using congrFun (congrFun h 0) 0
  have h01 : -g.1 0 1 = g.1.det * conj (g.1 1 0) := by simpa using congrFun (congrFun h 0) 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← h00, ← h01]

/-- A unitary matrix is fixed by its first column and its determinant. -/
theorem unitary_ext {g g' : Matrix.unitaryGroup (Fin 2) ℂ} (h₀ : g.1 0 0 = g'.1 0 0)
    (h₁ : g.1 1 0 = g'.1 1 0)
    (hd : g.1.det = g'.1.det) : g = g' :=
  Subtype.ext (by rw [unitary_eq g, unitary_eq g', h₀, h₁, hd])

/-- The determinant of a unitary matrix has norm one. -/
theorem norm_det (g : Matrix.unitaryGroup (Fin 2) ℂ) : ‖g.1.det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary g.2)

/-- The Hermitian length of a vector. -/
noncomputable def length (v : Fin 2 → ℂ) : ℝ :=
  Real.sqrt (Complex.normSq (v 0) + Complex.normSq (v 1))

/-- The length is continuous. -/
theorem continuous_length : Continuous length := by
  unfold length
  fun_prop

/-- The length of a non-zero vector is positive. -/
theorem length_pos {v : Fin 2 → ℂ} (hv : v ≠ 0) : 0 < length v := by
  refine Real.sqrt_pos.2 ?_
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
    have := Complex.normSq_pos.2 h1
    have := Complex.normSq_nonneg (v 0)
    linarith
  · have := Complex.normSq_pos.2 h0
    have := Complex.normSq_nonneg (v 1)
    linarith

/-- A unitary matrix keeps lengths. -/
theorem length_mulVec (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    length (g.1 *ᵥ v) = length v := by
  have key : ∀ w : Fin 2 → ℂ,
      star w ⬝ᵥ w = ((Complex.normSq (w 0) + Complex.normSq (w 1) : ℝ) : ℂ) := fun w => by
    simp [dotProduct, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self]
  have h : star (g.1 *ᵥ v) ⬝ᵥ (g.1 *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
      Matrix.UnitaryGroup.star_mul_self, one_mulVec]
  rw [key, key, Complex.ofReal_inj] at h
  rw [length, length, h]

/-- The entries of the frame of `(v, z)`. -/
noncomputable def frameMatrix (v : Fin 2 → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![v 0 / length v, -(z / ‖z‖ * conj (v 1 / length v));
    v 1 / length v, z / ‖z‖ * conj (v 0 / length v)]

/-- The first column of a unit vector. -/
theorem normSq_div_length {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    conj (v 0 / length v) * (v 0 / length v) + conj (v 1 / length v) * (v 1 / length v) = 1 := by
  have hl : (length v : ℂ) * length v =
      ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, length,
      Real.mul_self_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
  have h0 : (length v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (length_pos hv).ne'
  rw [map_div₀, map_div₀, Complex.conj_ofReal, div_mul_div_comm, div_mul_div_comm, ← add_div,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_add,
    ← hl, div_self (mul_ne_zero h0 h0)]

/-- A non-zero number divided by its norm is a unit of the circle. -/
theorem conj_mul_div_norm {z : ℂ} (hz : z ≠ 0) : conj (z / ‖z‖) * (z / ‖z‖) = 1 := by
  have h0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.conj_mul', sq,
    div_self (mul_ne_zero h0 h0)]

/-- The frame is unitary. -/
theorem frameMatrix_mem {v : Fin 2 → ℂ} (hv : v ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    frameMatrix v z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h := normSq_div_length hv
  have h' := conj_mul_div_norm hz
  unfold frameMatrix
  set a := v 0 / (length v : ℂ)
  set b := v 1 / (length v : ℂ)
  set u := z / (‖z‖ : ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · linear_combination h
  · ring
  · ring
  · linear_combination u * conj u * h + h'

/-- The frame of `(v, z)`. -/
noncomputable def frame (p : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨frameMatrix p.1.1 p.2.1, frameMatrix_mem p.1.2 p.2.2⟩

/-- The determinant of the frame. -/
theorem det_frame (p : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}) :
    (frame p).1.det = p.2.1 / ‖p.2.1‖ := by
  change (frameMatrix _ _).det = _
  rw [frameMatrix, det_fin_two_of]
  linear_combination (p.2.1 / (‖p.2.1‖ : ℂ)) * normSq_div_length p.1.2

/-- The frame is continuous. -/
theorem continuous_frame : Continuous frame := by
  refine Continuous.subtype_mk ?_ _
  have hv : ∀ p : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}, (length p.1.1 : ℂ) ≠ 0 :=
    fun p => Complex.ofReal_ne_zero.2 (length_pos p.1.2).ne'
  have hz : ∀ p : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}, (‖p.2.1‖ : ℂ) ≠ 0 :=
    fun p => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 p.2.2)
  have hl : Continuous fun p : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0} =>
      (length p.1.1 : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_length.comp (by fun_prop))
  have hn : Continuous fun p : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0} => (‖p.2.1‖ : ℂ) := by
    fun_prop
  have h : ∀ i, Continuous fun p : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0} =>
      p.1.1 i / (length p.1.1 : ℂ) := fun i =>
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).div₀ hl hv
  have hu := (continuous_subtype_val.comp (continuous_snd (X := {v : Fin 2 → ℂ // v ≠ 0})
    (Y := {z : ℂ // z ≠ 0}))).div₀ hn hz
  have hc : ∀ i, Continuous fun p : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0} =>
      p.2.1 / (‖p.2.1‖ : ℂ) * conj (p.1.1 i / (length p.1.1 : ℂ)) :=
    fun i => hu.mul (Complex.continuous_conj.comp (h i))
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  exacts [h 0, (hc 1).neg, h 1, hc 0]

/-- The frame of an image is the translated frame. -/
theorem frame_mulVec (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (p : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0})
    (q : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}) (hv : q.1.1 = g.1 *ᵥ p.1.1)
    (hz : q.2.1 = g.1.det * p.2.1) : frame q = g * frame p := by
  have hl : length q.1.1 = length p.1.1 := by rw [hv, length_mulVec]
  refine unitary_ext ?_ ?_ ?_
  · change q.1.1 0 / (length q.1.1 : ℂ) = (g.1 * (frame p).1) 0 0
    rw [hl, hv, Matrix.mul_apply, Fin.sum_univ_two]
    simp [frame, frameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · change q.1.1 1 / (length q.1.1 : ℂ) = (g.1 * (frame p).1) 1 0
    rw [hl, hv, Matrix.mul_apply, Fin.sum_univ_two]
    simp [frame, frameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · rw [det_frame, hz, Matrix.UnitaryGroup.mul_val, det_mul, det_frame, norm_mul, norm_det,
      one_mul, mul_div_assoc]

/-- The frame of the first standard vector and `1`. -/
theorem frame_basis : frame (⟨![1, 0], fun h => one_ne_zero (congrFun h 0)⟩,
    ⟨1, one_ne_zero⟩) = 1 := by
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame, frameMatrix, length]

end UnitaryFrame
