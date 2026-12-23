/-
The Laplacian of products and of derivatives along a vector field.
-/
import Canon.Lemmas.Analysis.LaplacianBounds

/-!
# Laplacians of products

We compute the Laplacian of a bilinear expression in two functions. For the derivative of a function
along a vector field that changes slowly, it is close to the derivative of the Laplacian. The
Laplacian of the exponential of a function is bounded below.

## Main results

* `LaplacianDecay.laplacian_bilin`: the Laplacian of a product.
* `LaplacianDecay.abs_laplacian_fderiv_apply_sub_le`: derivatives along a vector field.
* `LaplacianDecay.exp_mul_laplacian_le`: exponentials.
-/

open InnerProductSpace Laplacian Module

namespace LaplacianDecay

variable {E A G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_fderiv_apply {f : E → A} (hf : ContDiff ℝ 2 f) (e y : E) :
    HasFDerivAt (fun y => fderiv ℝ f y e) ((fderiv ℝ (fderiv ℝ f) y).flip e) y := by
  simpa using ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    y).hasFDerivAt.clm_apply (hasFDerivAt_const e y)

/-- The Laplacian of a product. -/
theorem laplacian_bilin (B : A →L[ℝ] G →L[ℝ] K) {f : E → A} {g : E → G} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : E) : Δ (fun y => B (f y) (g y)) x =
      B (Δ f x) (g x) + B (f x) (Δ g x) + (2 : ℝ) • ∑ i,
      B (fderiv ℝ f x (stdOrthonormalBasis ℝ E i)) (fderiv ℝ g x (stdOrthonormalBasis ℝ E i)) := by
  have hf1 (y : E) := (hf.differentiable two_ne_zero y).hasFDerivAt
  have hg1 (y : E) := (hg.differentiable two_ne_zero y).hasFDerivAt
  have h1 : ContDiff ℝ 2 fun y => B (f y) (g y) :=
    B.isBoundedBilinearMap.contDiff.comp (hf.prodMk hg)
  have h2 (e : E) : fderiv ℝ (fderiv ℝ fun y => B (f y) (g y)) x e e =
      B (fderiv ℝ (fderiv ℝ f) x e e) (g x) + B (f x) (fderiv ℝ (fderiv ℝ g) x e e) +
        (2 : ℝ) • B (fderiv ℝ f x e) (fderiv ℝ g x e) := by
    have h3 : (fun y => fderiv ℝ (fun y => B (f y) (g y)) y e) =
        fun y => B (f y) (fderiv ℝ g y e) + B (fderiv ℝ f y e) (g y) := by
      funext y
      rw [(B.hasFDerivAt_of_bilinear (hf1 y) (hg1 y)).fderiv]
      simp
    have h4 := hasFDerivAt_fderiv_apply h1 e x
    rw [h3] at h4
    have h5 := DFunLike.congr_fun (h4.unique ((B.hasFDerivAt_of_bilinear (hf1 x)
      (hasFDerivAt_fderiv_apply hg e x)).fun_add (B.hasFDerivAt_of_bilinear
        (hasFDerivAt_fderiv_apply hf e x) (hg1 x)))) e
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.compL_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precompL_apply] at h5
    rw [h5, two_smul]
    abel
  rw [laplacian_eq_sum (stdOrthonormalBasis ℝ E), laplacian_eq_sum (stdOrthonormalBasis ℝ E) f,
    laplacian_eq_sum (stdOrthonormalBasis ℝ E) g]
  simp only [h2, Finset.sum_add_distrib, map_sum, sum_apply, Finset.smul_sum]

/-- **The Laplacian of the derivative along a vector field**. -/
theorem abs_laplacian_fderiv_apply_sub_le {f : E → ℝ} {v : E → E} (hf : ContDiff ℝ 3 f)
    (hv : ContDiff ℝ 2 v) (x : E) :
    |Δ (fun y => fderiv ℝ f y (v y)) x - fderiv ℝ (Δ f) x (v x)| ≤ finrank ℝ E *
      (‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 v x‖ +
        2 * (‖iteratedFDeriv ℝ 2 f x‖ * ‖fderiv ℝ v x‖)) := by
  have h1 := laplacian_bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) (hf.fderiv_right (m := 2)
    (by norm_num)) hv x
  rw [laplacian_fderiv hf] at h1
  simp only [ContinuousLinearMap.id_apply] at h1
  rw [h1, add_assoc, add_sub_cancel_left, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((fderiv ℝ f x).le_opNorm _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_laplacian_le _ _) (norm_nonneg _)
  · have h2 (i : Fin (finrank ℝ E)) : |fderiv ℝ (fderiv ℝ f) x (stdOrthonormalBasis ℝ E i)
        (fderiv ℝ v x (stdOrthonormalBasis ℝ E i))| ≤
          ‖iteratedFDeriv ℝ 2 f x‖ * ‖fderiv ℝ v x‖ := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      have h3 := (stdOrthonormalBasis ℝ E).orthonormal.1 i
      have h4 := (fderiv ℝ v x).le_opNorm (stdOrthonormalBasis ℝ E i)
      refine ((fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ _ _).trans ?_
      rw [h3, mul_one] at h4 ⊢
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    rw [smul_eq_mul, abs_mul, abs_two, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_)) zero_le_two
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The Laplacian of the exponential of a function. -/
theorem exp_mul_laplacian_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    Real.exp (f x) * Δ f x ≤ Δ (fun y => Real.exp (f y)) x := by
  have hf1 (y : E) := (hf.differentiable two_ne_zero y).hasFDerivAt
  have h1 : fderiv ℝ (fun y => Real.exp (f y)) = fun y => Real.exp (f y) • fderiv ℝ f y :=
    funext fun y => (hf1 y).exp.fderiv
  have h2 := (hf1 x).exp.fun_smul ((hf.fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero x).hasFDerivAt
  rw [laplacian_eq_sum (stdOrthonormalBasis ℝ E) f, laplacian_eq_sum (stdOrthonormalBasis ℝ E), h1,
    h2.fderiv, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    le_add_iff_nonneg_right]
  rw [mul_assoc]
  exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)

end LaplacianDecay
