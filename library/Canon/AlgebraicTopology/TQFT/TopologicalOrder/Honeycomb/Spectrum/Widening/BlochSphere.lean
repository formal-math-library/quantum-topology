import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.CrossProduct


open Complex Matrix

noncomputable section

namespace HoneycombSpectrumBlochSphere

theorem trace_half_one_add_pauli_mul_comm (m a b : Fin 3 → ℝ) :
    trace ((1 / 2 : ℂ) • (1 + ∑ k, (m k : ℂ) •
        ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k) *
      (((1 / 2 : ℂ) • ∑ k, (a k : ℂ) • ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k) *
        ((1 / 2 : ℂ) • ∑ k, (b k : ℂ) • ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k) -
       ((1 / 2 : ℂ) • ∑ k, (b k : ℂ) • ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k) *
        ((1 / 2 : ℂ) • ∑ k, (a k : ℂ) • ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k))) =
      I / 2 * ((m ⬝ᵥ crossProduct a b : ℝ) : ℂ) := by
  simp only [one_div, Nat.succ_eq_add_one, Nat.reduceAdd, coe_smul, Fin.sum_univ_three,
    Fin.isValue, cons_val_zero, smul_of, smul_cons, smul_zero, real_smul, mul_one, smul_empty,
    cons_val_one, smul_neg, of_add_of, add_cons, head_cons, add_zero, tail_cons, empty_add_empty,
    cons_val, zero_add, smul_add, smul_eq_mul, mul_neg, cons_mul, vecMul_cons, empty_vecMul,
    neg_smul, neg_cons, neg_neg, neg_empty, empty_mul, Equiv.symm_apply_apply, of_sub_of,
    sub_cons, sub_self, zero_empty, trace_fin_two, Matrix.mul_apply, Matrix.add_apply,
    Matrix.smul_apply, of_apply, cons_val', cons_val_fin_one, Fin.sum_univ_two, one_apply_eq,
    ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, mul_zero, one_ne_zero, dotProduct,
    cross_apply, ofReal_add, ofReal_mul, ofReal_sub]
  ring_nf

theorem hasDerivAt_half_one_add_pauli_apply (f : ℝ → Fin 3 → ℝ) (t : ℝ)
    (hf : ∀ k, DifferentiableAt ℝ (fun t' => f t' k) t) (i j : Fin 2) :
    HasDerivAt (fun t' => ((1 / 2 : ℂ) • (1 + ∑ k, (f t' k : ℂ) •
        ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k)) i j)
      (((1 / 2 : ℂ) • ∑ k, ((deriv (fun t' => f t' k) t : ℝ) : ℂ) •
        ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k) i j) t := by
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Fin.sum_univ_three]
  refine HasDerivAt.const_mul (1 / 2 : ℂ) ?_
  refine HasDerivAt.const_add _ ?_
  exact (((hf 0).hasDerivAt.ofReal_comp.mul_const _).add
    ((hf 1).hasDerivAt.ofReal_comp.mul_const _)).add ((hf 2).hasDerivAt.ofReal_comp.mul_const _)

theorem integral_half_I_mul_ofReal (g : ℝ → ℝ → ℝ) :
    (2 * Real.pi * I)⁻¹ * ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi,
      I / 2 * (g x y : ℂ) =
      (((4 * Real.pi)⁻¹ *
        ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, g x y : ℝ) : ℂ) := by
  have e : ∀ x : ℝ, ∫ y in (0 : ℝ)..2 * Real.pi, I / 2 * (g x y : ℂ) =
      I / 2 * ((∫ y in (0 : ℝ)..2 * Real.pi, g x y : ℝ) : ℂ) := fun x => by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_congr (fun x _ => e x), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem spectralChernNumber_half_one_add_pauli (m : ℝ × ℝ → Fin 3 → ℝ)
    (h₁ : ∀ x y k, DifferentiableAt ℝ (fun x' => m (x', y) k) x)
    (h₂ : ∀ x y k, DifferentiableAt ℝ (fun y' => m (x, y') k) y) :
    spectralChernNumber (fun θ => (1 / 2 : ℂ) • (1 + ∑ k, (m θ k : ℂ) •
        ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k)) =
      (((4 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi,
        m (x, y) ⬝ᵥ crossProduct (fun k => deriv (fun x' => m (x', y) k) x)
          (fun k => deriv (fun y' => m (x, y') k) y) : ℝ) : ℂ) := by
  rw [← integral_half_I_mul_ofReal, spectralChernNumber]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  refine intervalIntegral.integral_congr fun y _ => ?_
  dsimp only
  have hX : (of fun i j => deriv (fun x' => ((1 / 2 : ℂ) • (1 + ∑ k, (m (x', y) k : ℂ) •
      ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k)) i j) x) =
      (1 / 2 : ℂ) • ∑ k, ((deriv (fun x' => m (x', y) k) x : ℝ) : ℂ) •
        ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k := by
    ext i j
    exact (hasDerivAt_half_one_add_pauli_apply (fun x' => m (x', y)) x (h₁ x y) i j).deriv
  have hY : (of fun i j => deriv (fun y' => ((1 / 2 : ℂ) • (1 + ∑ k, (m (x, y') k : ℂ) •
      ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k)) i j) y) =
      (1 / 2 : ℂ) • ∑ k, ((deriv (fun y' => m (x, y') k) y : ℝ) : ℂ) •
        ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k := by
    ext i j
    exact (hasDerivAt_half_one_add_pauli_apply (fun y' => m (x, y')) y (h₂ x y) i j).deriv
  rw [hX, hY, trace_half_one_add_pauli_mul_comm (m (x, y))
    (fun k => deriv (fun x' => m (x', y) k) x) (fun k => deriv (fun y' => m (x, y') k) y)]

end HoneycombSpectrumBlochSphere

end
