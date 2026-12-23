import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianFamily
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TKernel

/-!
# The kernel of the series `T_g`

The product of the kernels of `g` copies of `T(x₊, x₋)` is Gaussian in all its colours; its
integral along the colours `r±` is `T_g`, which is therefore top-substantial, and gluing through
it is the composition with `T_g`.

## Main results

* `FiniteTypeFoundations.TKernel.tGenus_eq_integral`.
* `FiniteTypeFoundations.TKernel.tGenus_mem_topSubstantial`.
* `FiniteTypeFoundations.TKernel.comp_tGenus_comp`.
-/

noncomputable section

namespace FiniteTypeFoundations.TKernel

open Jacobi Matrix StrandChord

variable {g f h : ℕ}

/-- The matrix between the colours `r±` of `g` copies. -/
def genusClasp (g : ℕ) : Matrix (Fin 2 × Fin g) (Fin 2 × Fin g) ℚ :=
  blockDiagonal fun _ => claspMatrix

/-- The struts between `r±` and the `x₋` of `g` copies. -/
def genusMinus (g : ℕ) : Matrix (Fin 2 × Fin g) (Fin g) ℚ :=
  Matrix.of fun p i => if p.1 = 1 ∧ p.2 = i then 1 else 0

/-- The struts between `r±` and the `x₊` of `g` copies. -/
def genusPlus (g : ℕ) : Matrix (Fin 2 × Fin g) (Fin g) ℚ :=
  Matrix.of fun p i => if p.1 = 0 ∧ p.2 = i then 1 else 0

/-- The matrix of the kernel of `g` copies. -/
def genusMatrix (g : ℕ) :
    Matrix (((Fin 2 × Fin g) ⊕ Fin g) ⊕ Fin g) (((Fin 2 × Fin g) ⊕ Fin g) ⊕ Fin g) ℚ :=
  fromBlocks (fromBlocks (genusClasp g) (genusMinus g) (genusMinus g)ᵀ 0)
    (fromRows (genusPlus g) 0) (fromRows (genusPlus g) (0 : Matrix (Fin g) (Fin g) ℚ))ᵀ 0

/-- The colours of `g` copies sorted by their kind. -/
def sortColours (g : ℕ) :
    ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) × Fin g ≃ ((Fin 2 × Fin g) ⊕ Fin g) ⊕ Fin g where
  toFun p := Sum.elim (Sum.elim (fun r => Sum.inl (Sum.inl (r, p.2)))
    fun _ => Sum.inl (Sum.inr p.2)) (fun _ => Sum.inr p.2) p.1
  invFun := Sum.elim (Sum.elim (fun q => (Sum.inl (Sum.inl q.1), q.2))
    fun i => (Sum.inl (Sum.inr 0), i)) fun i => (Sum.inr 0, i)
  left_inv := by rintro ⟨(r | r) | r, i⟩ <;> fin_cases r <;> rfl
  right_inv := by rintro ((q | i) | i) <;> rfl

variable (Φ : CompletedChordAlgebra ℚ (Fin 3))

/-- The kernel of `g` copies. -/
def genusKernel (g : ℕ) : JacobiSeries ℚ (Empty ⊕ (((Fin 2 × Fin g) ⊕ Fin g) ⊕ Fin g)) :=
  JacobiSeries.recolour ℚ (Sum.map id (sortColours g))
    (∏ i : Fin g, JacobiSeries.recolour ℚ (Sum.map id fun s => (s, i)) (kernel Φ))

/-- The matrix between the `r±` is its own inverse. -/
theorem genusClasp_mul_self (g : ℕ) : genusClasp g * genusClasp g = 1 := by
  have h : claspMatrix * claspMatrix = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [claspMatrix]
  rw [genusClasp, ← blockDiagonal_mul, h]
  exact blockDiagonal_one

/-- It is non-degenerate. -/
theorem det_genusClasp_ne_zero (g : ℕ) : (genusClasp g).det ≠ 0 :=
  (Matrix.isUnit_det_of_right_inverse (genusClasp_mul_self g)).ne_zero

/-- The `x₊` do not meet themselves through it. -/
theorem genusPlus_mul_inv_mul (g : ℕ) :
    (genusPlus g)ᵀ * (genusClasp g)⁻¹ * genusPlus g = 0 := by
  rw [inv_eq_right_inv (genusClasp_mul_self g), genusClasp]
  ext i j
  simp [genusPlus, Matrix.mul_apply, blockDiagonal_apply, claspMatrix, Fintype.sum_prod_type,
    Fin.sum_univ_two]

/-- Sorted by kind, the matrix is the one of the copies. -/
theorem genusMatrix_submatrix (g : ℕ) :
    (genusMatrix g).submatrix (sortColours g) (sortColours g) =
      blockDiagonal fun _ : Fin g => kernelMatrix claspMatrix := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp [sortColours, genusMatrix, kernelMatrix, genusMinus, genusPlus, minusStruts, plusStruts,
      genusClasp, blockDiagonal_apply, ite_and, eq_comm]
  all_goals split_ifs <;> simp_all

variable {Φ} (hQ : IsGaussianAlong claspMatrix (claspSeries Φ))
include hQ

/-- **The kernel of `g` copies is Gaussian in all its colours.** -/
theorem isGaussianAlong_genusKernel (g : ℕ) :
    IsGaussianAlong (genusMatrix g) (genusKernel Φ g) := by
  refine IsGaussianAlong.recolour id (sortColours g) ?_
  rw [genusMatrix_submatrix]
  exact isGaussianAlong_prod (fun _ => id) _ fun _ => isGaussianAlong_kernel hQ

/-- The kernel is Gaussian along its colours `r±`. -/
theorem isGaussianAlong_kernel_integratedColours :
    IsGaussianAlong claspMatrix
      (JacobiSeries.recolour ℚ MiddleIntegral.integratedColours (kernel Φ)) := by
  have hK := CompositeIntegral.isGaussianAlong_linkColours
    (MiddleIntegral.isGaussianAlong_keptColours (isGaussianAlong_kernel hQ))
  rw [JacobiSeries.recolour_recolour_apply] at hK
  refine (congrArg (fun f => IsGaussianAlong claspMatrix (JacobiSeries.recolour ℚ f (kernel Φ)))
    (funext fun x => ?_)).mp hK
  rcases x with x | (x | x) | x <;> rfl

/-- **The integral of the kernel of `g` copies along the `r±` is `T_g`.** -/
theorem tGenus_eq_integral (g : ℕ) :
    tGenus Φ g = JacobiSeries.recolour ℚ (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl)
      (MiddleIntegral.integral (genusClasp g) (genusKernel Φ g)) := by
  let u : Fin g → (Empty ⊕ Fin 1) ⊕ Fin 1 → (Empty ⊕ Fin g) ⊕ Fin g :=
    fun i => Sum.map (Sum.map id fun _ => i) fun _ => i
  have hprod : JacobiSeries.recolour ℚ MiddleIntegral.integratedColours (genusKernel Φ g) =
      ∏ i : Fin g, JacobiSeries.recolour ℚ (Sum.map (u i) fun s => (s, i))
        (JacobiSeries.recolour ℚ MiddleIntegral.integratedColours (kernel Φ)) := by
    rw [genusKernel, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [JacobiSeries.recolour_recolour_apply]
    refine congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun x => ?_)
    rcases x with x | (x | x) | x
    · exact x.elim
    all_goals rfl
  rw [MiddleIntegral.integral, hprod, genusClasp,
    gaussianIntegralAlong_prod (by simp [claspMatrix, det_fin_two]) _ _
      fun _ => isGaussianAlong_kernel_integratedColours hQ, map_prod, tGenus]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tSeries_eq_integral hQ rfl, JacobiSeries.recolour_recolour_apply,
    JacobiSeries.recolour_recolour_apply, MiddleIntegral.integral]
  refine congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun x => ?_)
  rcases x with (x | x) | x
  · exact x.elim
  all_goals rfl

/-- **`T_g` is top-substantial.** -/
theorem tGenus_mem_topSubstantial (g : ℕ) : tGenus Φ g ∈ topSubstantial ℚ g g := by
  rw [tGenus_eq_integral hQ]
  refine JacobiSeries.recolour_mem_substantial _ ?_
    (MiddleIntegral.integral_mem_substantial (isGaussianAlong_genusKernel hQ g)
      (genusPlus_mul_inv_mul g))
  rintro ((x | x) | x) <;> simp
  exact x.elim

/-- **Gluing through the kernel is the composition with `T_g`.** -/
theorem comp_tGenus_comp {Q : Matrix (Fin g) (Fin g) ℚ} (u : TsA ℚ g f) (t : TsA ℚ g g)
    (v : TsA ℚ h g) (hv : IsGaussianAlong Q v.1) (ht : t.1 = tGenus Φ g) :
    JacobiSeries.recolour ℚ (Sum.elim Empty.elim Sum.swap)
        (gaussianIntegralAlong (genusClasp g + genusPlus g * Q * (genusPlus g)ᵀ)
          (MiddleIntegral.integrand (genusKernel Φ g) (JacobiSeries.recolour ℚ Sum.swap u.1) v.1)) =
      (TsA.comp (TsA.comp u t) v).1 :=
  MiddleIntegral.comp_comp_eq (isGaussianAlong_genusKernel hQ g) (det_genusClasp_ne_zero g)
    (genusPlus_mul_inv_mul g) u t v hv (ht.trans (tGenus_eq_integral hQ g))

end FiniteTypeFoundations.TKernel

end
