/-
The Clifford multiplication of vectors in three-space on the complex plane, and the spinors on
which a unit vector acts as `-i`.
-/
import Canon.Geometry.Manifold.Spinc.Frame
import Canon.Lemmas.Checks.SeibergWitten.SpinorSpace
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Spinors of three-space

The coordinate vectors of `ℝ³` act on `ℂ²` by the matrices `-i σ₁`, `-i σ₂`, `-i σ₃` of Pauli.  A
unit vector `n` then acts with the eigenvalues `-i` and `i`, each on a complex line, and the line
of `-i` has two unit vectors which depend smoothly on `n`, each defined outside one pole.

## Main definitions and results

* `Checks.SeibergWitten.pauli k`: the action of the coordinate vector `k`.
* `Checks.SeibergWitten.sum_pauli_sum_pauli`: the product of the actions of two vectors.
* `Checks.SeibergWitten.eigenSpinor i n`: the two unit spinors of a unit vector `n`.
* `Checks.SeibergWitten.inner_smul_eq_of_sum_pauli`: the spinors of `n` form a complex line.
-/

open Set
open scoped InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten

/-- The action of the coordinate vector `k` of `ℝ³` on the complex plane: the Pauli matrix times
`-i`. -/
def pauli (k : Fin 3) : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toLpLin 2 2 (-Complex.I • SpincFrame.pauli k)

/-- The action of the first coordinate vector. -/
theorem pauli_zero_apply (s : EuclideanSpace ℂ (Fin 2)) :
    pauli 0 s = !₂[-Complex.I * s 1, -Complex.I * s 0] := by
  ext i
  fin_cases i <;> simp [pauli, SpincFrame.pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The action of the second coordinate vector. -/
theorem pauli_one_apply (s : EuclideanSpace ℂ (Fin 2)) : pauli 1 s = !₂[-s 1, s 0] := by
  ext i
  fin_cases i <;> simp [pauli, SpincFrame.pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The action of the third coordinate vector. -/
theorem pauli_two_apply (s : EuclideanSpace ℂ (Fin 2)) :
    pauli 2 s = !₂[-Complex.I * s 0, Complex.I * s 1] := by
  ext i
  fin_cases i <;> simp [pauli, SpincFrame.pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The three maps satisfy the relations of a Clifford multiplication. -/
theorem isCliffordTriple_pauli : IsCliffordTriple pauli where
  apply_self i s := by
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [pauli_zero_apply, pauli_one_apply, pauli_two_apply, ← mul_assoc]
  apply_comm i j s hij := by
    ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [pauli_zero_apply, pauli_one_apply, pauli_two_apply, ← mul_assoc] at hij ⊢
  apply_volume s := by
    ext k
    fin_cases k <;>
      simp [pauli_zero_apply, pauli_one_apply, pauli_two_apply, ← mul_assoc]
  inner_apply i s t := by
    fin_cases i <;>
      simp [pauli_zero_apply, pauli_one_apply, pauli_two_apply, PiLp.inner_apply,
        Fin.sum_univ_two] <;> ring

/-- The actions are real linear. -/
theorem pauli_smul (k : Fin 3) (r : ℝ) (s : EuclideanSpace ℂ (Fin 2)) :
    pauli k (r • s) = r • pauli k s := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

/-- The product of the actions of two vectors. -/
theorem sum_pauli_sum_pauli (a b : Fin 3 → ℝ) (s : EuclideanSpace ℂ (Fin 2)) :
    ∑ j, a j • pauli j (∑ k, b k • pauli k s) =
      -(a ⬝ᵥ b) • s + ∑ k, crossProduct a b k • pauli k s := by
  obtain ⟨h01, h12, h20, h10, h21, h02⟩ := isCliffordTriple_pauli.apply_apply s
  simp only [Fin.sum_univ_three, dotProduct, map_add, pauli_smul,
    isCliffordTriple_pauli.apply_self, h01, h12, h20, h10, h21, h02, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  module

/-- The square of the action of a vector. -/
theorem sum_pauli_sum_pauli_self (a : Fin 3 → ℝ) (s : EuclideanSpace ℂ (Fin 2)) :
    ∑ j, a j • pauli j (∑ k, a k • pauli k s) = -(a ⬝ᵥ a) • s := by
  rw [sum_pauli_sum_pauli, cross_self]
  simp

/-- Vectors act by skew-Hermitian maps. -/
theorem inner_sum_pauli (a : Fin 3 → ℝ) (s t : EuclideanSpace ℂ (Fin 2)) :
    ⟪∑ k, a k • pauli k s, t⟫_ℂ = -⟪s, ∑ k, a k • pauli k t⟫_ℂ := by
  rw [sum_inner, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    isCliffordTriple_pauli.inner_apply, Complex.conj_ofReal, mul_neg]

/-- The volume element acts by `-1`. -/
theorem sum_pauli_volume {a b c : Fin 3 → ℝ} (hab : a ⬝ᵥ b = 0) (hc : c = crossProduct a b)
    (hc1 : c ⬝ᵥ c = 1) (s : EuclideanSpace ℂ (Fin 2)) :
    ∑ i, a i • pauli i (∑ j, b j • pauli j (∑ k, c k • pauli k s)) = -s := by
  rw [sum_pauli_sum_pauli, hab, ← hc, sum_pauli_sum_pauli_self, hc1]
  simp

/-- The two unit spinors on which the unit vector `n` acts as `-i`: the first is defined outside
the south pole, the second outside the north pole. -/
def eigenSpinor (i : Bool) (n : Fin 3 → ℝ) : EuclideanSpace ℂ (Fin 2) :=
  bif i then ((√(2 * (1 + n 2)))⁻¹ : ℝ) • !₂[(1 + n 2 : ℂ), n 0 + n 1 * Complex.I]
  else ((√(2 * (1 - n 2)))⁻¹ : ℝ) • !₂[n 0 - n 1 * Complex.I, (1 - n 2 : ℂ)]

/-- The height of the pole at which the unit spinor is not defined. -/
def poleHeight (i : Bool) : ℝ := bif i then -1 else 1

/-- The height of a point of the sphere. -/
theorem height_mem_Icc {n : Fin 3 → ℝ} (h : n ⬝ᵥ n = 1) : n 2 ∈ Icc (-1 : ℝ) 1 := by
  have h' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    rw [← h, dotProduct, Fin.sum_univ_three]
  constructor <;> nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1), mul_self_nonneg (n 2)]

/-- The unit spinors have length one. -/
theorem norm_eigenSpinor {i : Bool} {n : Fin 3 → ℝ} (h : n ⬝ᵥ n = 1) (hi : n 2 ≠ poleHeight i) :
    ‖eigenSpinor i n‖ = 1 := by
  have h' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    rw [← h, dotProduct, Fin.sum_univ_three]
  obtain ⟨h1, h2⟩ := height_mem_Icc h
  have hz : ∀ a b : ℝ, ‖(a : ℂ) + b * Complex.I‖ ^ 2 = a * a + b * b := fun a b => by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]; ring
  have hz' : ∀ a b : ℝ, ‖(a : ℂ) - b * Complex.I‖ ^ 2 = a * a + b * b := fun a b => by
    have := hz a (-b)
    rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at this
    rw [this]; ring
  have hr : ∀ a : ℝ, ‖(a : ℂ)‖ ^ 2 = a * a := fun a => by simpa using hz a 0
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  cases i
  · have hp : 0 < 2 * (1 - n 2) := by
      have := lt_of_le_of_ne h2 hi
      linarith
    have e2 : ‖(1 - n 2 : ℂ)‖ ^ 2 = (1 - n 2) * (1 - n 2) := by exact_mod_cast hr (1 - n 2)
    rw [eigenSpinor, cond_false, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hz', e2, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hp.le, inv_mul_eq_one₀ hp.ne']
    linarith
  · have hp : 0 < 2 * (1 + n 2) := by
      have := lt_of_le_of_ne h1 (Ne.symm hi)
      linarith
    have e2 : ‖(1 + n 2 : ℂ)‖ ^ 2 = (1 + n 2) * (1 + n 2) := by exact_mod_cast hr (1 + n 2)
    rw [eigenSpinor, cond_true, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hz, e2, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hp.le, inv_mul_eq_one₀ hp.ne']
    linarith

/-- The unit vector acts as `-i` on its unit spinors. -/
theorem sum_pauli_eigenSpinor {i : Bool} {n : Fin 3 → ℝ} (h : n ⬝ᵥ n = 1) :
    ∑ k, n k • pauli k (eigenSpinor i n) = -Complex.I • eigenSpinor i n := by
  have h' : (n 0 * n 0 + n 1 * n 1 + n 2 * n 2 : ℂ) = 1 := by
    exact_mod_cast (by rw [← h, dotProduct, Fin.sum_univ_three] :
      n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1)
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases i
  · simp only [eigenSpinor, cond_false, pauli_smul, smul_comm (_ : ℝ) ((√(2 * (1 - n 2)))⁻¹ : ℝ),
      ← Finset.smul_sum, smul_comm (-Complex.I) ((√(2 * (1 - n 2)))⁻¹ : ℝ)]
    congr 1
    ext k
    fin_cases k <;> simp [Fin.sum_univ_three, pauli_zero_apply, pauli_one_apply, pauli_two_apply]
    · linear_combination (n 2 * n 1 - n 1 : ℂ) * hI
    · linear_combination (n 0 * n 1 : ℂ) * hI - Complex.I * h'
  · simp only [eigenSpinor, cond_true, pauli_smul, smul_comm (_ : ℝ) ((√(2 * (1 + n 2)))⁻¹ : ℝ),
      ← Finset.smul_sum, smul_comm (-Complex.I) ((√(2 * (1 + n 2)))⁻¹ : ℝ)]
    congr 1
    ext k
    fin_cases k <;> simp [Fin.sum_univ_three, pauli_zero_apply, pauli_one_apply, pauli_two_apply]
    · linear_combination -(n 0 * n 1 : ℂ) * hI - Complex.I * h'
    · linear_combination (n 2 * n 1 + n 1 : ℂ) * hI

/-- The spinors on which a unit vector acts as `-i` form a complex line. -/
theorem inner_smul_eq_of_sum_pauli {n : Fin 3 → ℝ} {s t : EuclideanSpace ℂ (Fin 2)}
    (hs1 : ‖s‖ = 1) (hs : ∑ k, n k • pauli k s = -Complex.I • s)
    (ht : ∑ k, n k • pauli k t = -Complex.I • t) : ⟪s, t⟫_ℂ • s = t := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have key : ∀ r : EuclideanSpace ℂ (Fin 2), ∑ k, n k • pauli k r = -Complex.I • r →
      (1 - n 2) * r 0 = (n 0 - n 1 * Complex.I) * r 1 ∧
        (1 + n 2) * r 1 = (n 0 + n 1 * Complex.I) * r 0 := fun r hr => by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) hr
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) hr
    simp [Fin.sum_univ_three, pauli_zero_apply, pauli_one_apply, pauli_two_apply] at h0 h1
    constructor
    · linear_combination -Complex.I * h0 + (r 0 - n 2 * r 0 - n 0 * r 1) * hI
    · linear_combination -Complex.I * h1 + (r 1 + n 2 * r 1 - n 0 * r 0) * hI
  obtain ⟨s0, s1⟩ := key s hs
  obtain ⟨t0, t1⟩ := key t ht
  have hdet : s 0 * t 1 = s 1 * t 0 := by
    linear_combination (1 / 2 : ℂ) * (t 1 * s0 - s 1 * t0 + s 0 * t1 - t 0 * s1)
  have hn : starRingEnd ℂ (s 0) * s 0 + starRingEnd ℂ (s 1) * s 1 = 1 := by
    have := EuclideanSpace.norm_sq_eq s
    rw [hs1, Fin.sum_univ_two, one_pow] at this
    rw [Complex.conj_mul', Complex.conj_mul']
    exact_mod_cast this.symm
  ext k
  fin_cases k <;> simp [PiLp.inner_apply, Fin.sum_univ_two]
  · linear_combination t 0 * hn + starRingEnd ℂ (s 1) * hdet
  · linear_combination t 1 * hn - starRingEnd ℂ (s 0) * hdet

end Checks.SeibergWitten
