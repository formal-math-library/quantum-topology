/-
Bounds for the derivatives of a function by its Laplacian.
-/
import Canon.Lemmas.Analysis.LaplacianGradient

/-!
# The Laplacian and the derivatives

The Laplacian is bounded by the second derivative. Conversely the derivatives of a bounded function
on a Euclidean space are bounded by those of its Laplacian, with a gain of one order.

## Main results

* `LaplacianDecay.norm_laplacian_le`: the Laplacian and the second derivative.
* `LaplacianDecay.exists_norm_iteratedFDeriv_le`: bounds for all derivatives.
-/

open InnerProductSpace Laplacian Module Set
open scoped ContDiff

noncomputable section

namespace LaplacianDecay

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Laplacian is bounded by the second derivative. -/
theorem norm_laplacian_le (f : E → F) (x : E) :
    ‖Δ f x‖ ≤ finrank ℝ E * ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine (norm_sum_le_of_le _ fun i _ => (iteratedFDeriv ℝ 2 f x).le_of_opNorm_le le_rfl _).trans ?_
  simp [Fin.prod_univ_two]

/-- The Laplacian after a multiplication. -/
theorem laplacian_comp_smul {f : E → F} (hf : ContDiff ℝ 2 f) (t : ℝ) (x : E) :
    Δ (fun y => f (t • y)) x = t ^ 2 • Δ f (t • x) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_const_smul t hf,
    smul_apply, Finset.smul_sum]

end

/-- **Bounds for all derivatives** by those of the Laplacian, where the bounds may vary slowly. -/
theorem exists_norm_iteratedFDeriv_le.{u} (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) : ∃ C : ℝ, ∀ {F : Type u} [NormedAddCommGroup F]
      [NormedSpace ℝ F] {f : E → F} {M : E → ℝ}, ContDiff ℝ ∞ f →
        (∀ x y, M x ≤ Real.exp ‖x - y‖ * M y) → (∀ x, ‖f x‖ ≤ M x) →
          (∀ j < n, ∀ x, ‖iteratedFDeriv ℝ j (Δ f) x‖ ≤ M x) →
            ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * M x := by
  induction n with
  | zero => exact ⟨1, fun hf _ h0 _ x => by simpa using h0 x⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C * ((finrank ℝ E + 2) * Real.exp 1), fun {F _ _ f M} hf hM h0 hΔ x => ?_⟩
    have hM0 (x : E) : 0 ≤ M x := (norm_nonneg _).trans (h0 x)
    have h1 (x : E) : ‖fderiv ℝ f x‖ ≤ (finrank ℝ E + 2) * Real.exp 1 * M x := by
      have h2 (y : E) (hy : y ∈ Metric.closedBall x 1) : M y ≤ Real.exp 1 * M x :=
        (hM y x).trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (mem_closedBall_iff_norm.1 hy)) (hM0 x))
      have h3 := norm_fderiv_le_of_contDiffOn (x := x) one_pos isOpen_univ (subset_univ _)
        (contDiff_infty.1 hf 2).contDiffOn (fun y hy => (h0 y).trans (h2 y hy))
        (fun y hy => by simpa using (hΔ 0 n.succ_pos y).trans (h2 y hy))
      have h4 : 0 ≤ Real.exp 1 * M x := mul_nonneg (Real.exp_pos _).le (hM0 x)
      linarith
    have h2 := hC (F := E →L[ℝ] F) (f := fderiv ℝ f)
      (M := fun x => (finrank ℝ E + 2) * Real.exp 1 * M x) (hf.fderiv_right (by simp))
      (fun x y => by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hM x y) (by positivity)) h1 (fun j hj x => by
          rw [funext (laplacian_fderiv (contDiff_infty.1 hf 3)), norm_iteratedFDeriv_fderiv]
          refine (hΔ _ (by omega) x).trans (le_mul_of_one_le_left (hM0 x) ?_)
          refine one_le_mul_of_one_le_of_one_le ?_ (Real.one_le_exp zero_le_one)
          linarith [(finrank ℝ E).cast_nonneg (α := ℝ)]) x
    rw [norm_iteratedFDeriv_fderiv] at h2
    exact h2.trans_eq (mul_assoc _ _ _).symm

end LaplacianDecay
