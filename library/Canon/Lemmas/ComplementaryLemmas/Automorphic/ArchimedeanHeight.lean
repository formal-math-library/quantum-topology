/-
The height of the bottom row of an invertible matrix over the archimedean completions.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# Heights over the archimedean completions

The height of a row `(x, y)` over `F_∞ = ℝ^{r₁} × ℂ^{r₂}` is the product of the normalised absolute
values of the lengths `(|x_w|² + |y_w|²)^{1/2}`. For the bottom row of an invertible matrix it is
positive, and a smooth function of the matrix.

## Main definitions

* `ComplementaryLemmas.SphericalVector.archimedeanHeight`: the height of the bottom row.
-/

open NumberField mixedEmbedding

noncomputable section

namespace ComplementaryLemmas.SphericalVector

variable {F : Type*} [Field F]

section Smooth

open scoped Classical

variable [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → mixedSpace F} {e : E} {w : InfinitePlace F}

theorem contDiffAt_normAtPlace_sq (hf : ContDiffAt ℝ (⊤ : ℕ∞) f e) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => normAtPlace w (f x) ^ 2) e := by
  by_cases hw : w.IsReal
  · simp_rw [normAtPlace_apply_of_isReal hw]
    exact (contDiffAt_pi.1 hf.fst _).norm_sq ℝ
  · simp_rw [normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.1 hw)]
    exact (contDiffAt_pi.1 hf.snd _).norm_sq ℝ

theorem contDiffAt_normAtPlace (hf : ContDiffAt ℝ (⊤ : ℕ∞) f e)
    (h : normAtPlace w (f e) ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => normAtPlace w (f x)) e := by
  simpa only [Real.sqrt_sq (normAtPlace_nonneg w _)] using
    (contDiffAt_normAtPlace_sq (w := w) hf).sqrt (pow_ne_zero 2 h)

end Smooth

/-- The height of the bottom row of a matrix over the archimedean completions. -/
def archimedeanHeight [NumberField F] (m : Matrix (Fin 2) (Fin 2) (mixedSpace F)) : ℝ :=
  ∏ w, √(normAtPlace w (m 1 0) ^ 2 + normAtPlace w (m 1 1) ^ 2) ^ w.mult

theorem normAtPlace_row_pos {m : Matrix (Fin 2) (Fin 2) (mixedSpace F)} (hm : IsUnit m)
    (w : InfinitePlace F) : 0 < normAtPlace w (m 1 0) ^ 2 + normAtPlace w (m 1 1) ^ 2 := by
  by_contra h
  have h0 := normAtPlace_nonneg w (m 1 0)
  have h1 := normAtPlace_nonneg w (m 1 1)
  have h0' : normAtPlace w (m 1 0) = 0 := by nlinarith
  have h1' : normAtPlace w (m 1 1) = 0 := by nlinarith
  obtain ⟨u, rfl⟩ := hm
  have := congrArg (fun a : Matrix (Fin 2) (Fin 2) (mixedSpace F) => normAtPlace w (a 1 1)) u.3
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, map_one] at this
  have h2 := normAtPlace_add_le w (u.1 1 0 * u.2 0 1) (u.1 1 1 * u.2 1 1)
  rw [this, map_mul, map_mul, h0', h1', zero_mul, zero_mul, add_zero] at h2
  exact zero_lt_one.not_ge h2

variable [NumberField F]

theorem archimedeanHeight_pos {m : Matrix (Fin 2) (Fin 2) (mixedSpace F)} (hm : IsUnit m) :
    0 < archimedeanHeight m :=
  Finset.prod_pos fun w _ => pow_pos (Real.sqrt_pos.2 (normAtPlace_row_pos hm w)) _

/-- The height of a row multiplied by `d`. -/
theorem archimedeanHeight_eq_mul {m m' : Matrix (Fin 2) (Fin 2) (mixedSpace F)} {d : mixedSpace F}
    (h : ∀ j, m' 1 j = d * m 1 j) :
    archimedeanHeight m' = mixedEmbedding.norm d * archimedeanHeight m := by
  rw [archimedeanHeight, archimedeanHeight, mixedEmbedding.norm_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [h, h, map_mul, map_mul, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (normAtPlace_nonneg w d), mul_pow]

open scoped Classical in
/-- The quotient of `|det m|^{1/2}` by the height is a smooth function of the invertible
matrix `m`. -/
theorem contDiffOn_archimedeanHeight :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun m : Fin 2 → Fin 2 → mixedSpace F =>
      √(mixedEmbedding.norm (Matrix.of m).det) / archimedeanHeight (Matrix.of m))
      {m | IsUnit (Matrix.of m)} := by
  intro m hm
  have he (i j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun m : Fin 2 → Fin 2 → mixedSpace F => m i j) m :=
    contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_id i) j
  have hdet (w : InfinitePlace F) : normAtPlace w (Matrix.of m).det ≠ 0 :=
    (((Matrix.isUnit_iff_isUnit_det _).1 hm).map (normAtPlace w)).ne_zero
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.div (ContDiffAt.sqrt ?_ ?_) ?_
    (archimedeanHeight_pos hm).ne')
  · simp_rw [mixedEmbedding.norm_apply]
    have hd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun m : Fin 2 → Fin 2 → mixedSpace F => (Matrix.of m).det) m := by
      simp_rw [Matrix.det_fin_two, Matrix.of_apply]
      exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
    exact contDiffAt_prod fun w _ => (contDiffAt_normAtPlace hd (hdet w)).pow _
  · rw [mixedEmbedding.norm_apply]
    exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (hdet w)
  · simp_rw [archimedeanHeight, Matrix.of_apply]
    exact contDiffAt_prod fun w _ => (((contDiffAt_normAtPlace_sq (he 1 0)).add
      (contDiffAt_normAtPlace_sq (he 1 1))).sqrt (normAtPlace_row_pos hm w).ne').pow _

end ComplementaryLemmas.SphericalVector

end
