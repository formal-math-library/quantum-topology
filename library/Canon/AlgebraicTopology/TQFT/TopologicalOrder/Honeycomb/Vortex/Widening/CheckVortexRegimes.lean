import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex.Sanity


noncomputable section

namespace HoneycombVortexRegimes

open Complex Matrix HoneycombVortexSanity Filter Topology


section Doubled

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]

omit [Fintype ι] [DecidableEq ι] in
theorem electronMode_car_check (c : Fin 2 → ι → A) (j : ι) (h0 : c 0 j * c 0 j = 1)
    (h1 : c 1 j * c 1 j = 1) (h01 : c 0 j * c 1 j = -(c 1 j * c 0 j)) :
    electronMode c j * ((1 / 2 : ℂ) • (c 0 j - I • c 1 j)) +
        ((1 / 2 : ℂ) • (c 0 j - I • c 1 j)) * electronMode c j = 1 ∧
      electronMode c j * electronMode c j = 0 := by
  simp only [electronMode, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, smul_smul, h0, h1, h01, smul_neg]
  constructor
  · match_scalars <;> ring_nf <;> simp [I_sq] <;> ring
  · match_scalars <;> ring_nf <;> simp [I_sq]

theorem layerRotation_scalar (g : orthogonalGroup (Fin 2) ℝ) :
    layerRotation g (![fun _ : Unit => (1 : ℂ), fun _ => 0]) =
      fun l _ => (((g : Matrix (Fin 2) (Fin 2) ℝ) l 0 : ℝ) : ℂ) := by
  funext l j
  simp [layerRotation, Fin.sum_univ_two]

end Doubled


theorem reducedResolvent_nonHermitian (E₀ E : ℝ) :
    reducedResolvent !![(0 : ℂ), 1; 0, 0] E₀ E = 0 := by
  refine cfc_apply_of_not_predicate _ fun h => ?_
  have := congrFun (congrFun h.star_eq 1) 0
  simp [star_apply] at this

theorem reducedResolvent_diagonal_zero_one_pole :
    reducedResolvent (diagonal ![(0 : ℂ), 1]) 0 1 = 0 := by
  rw [reducedResolvent, cfc_diagonal_zero_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem reducedResolvent_diagonal_zero_one_of_ne {E : ℝ} (hE : E ≠ 1) :
    reducedResolvent (diagonal ![(0 : ℂ), 1]) 0 E = diagonal ![0, (((E - 1)⁻¹ : ℝ) : ℂ)] ∧
      (((E - 1)⁻¹ : ℝ) : ℂ) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [reducedResolvent, cfc_diagonal_zero_one]
    norm_num
  · have : E - 1 ≠ 0 := sub_ne_zero.2 hE
    exact_mod_cast inv_ne_zero this


theorem greenFunction_of_not_isUnit {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (H : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E : ℝ)
    (h : ¬ IsUnit ((E : ℂ) • (1 : Matrix n n ℂ) - H).det) : greenFunction H Υ E = 0 := by
  rw [greenFunction, nonsing_inv_apply_not_isUnit _ h, Matrix.mul_zero, Matrix.zero_mul]

theorem greenFunction_eq_of_mul_eq_one {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (H X : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E : ℝ)
    (hX : ((E : ℂ) • (1 : Matrix n n ℂ) - H) * X = 1) : greenFunction H Υ E = Υᴴ * X * Υ := by
  rw [greenFunction, inv_eq_right_inv hX]

theorem greenFunction_diagonal_zero_one_pole :
    greenFunction (diagonal ![(0 : ℂ), 1]) !![(1 : ℂ); 0] 0 = 0 := by
  refine greenFunction_of_not_isUnit _ _ _ ?_
  have : ((((0 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - diagonal ![(0 : ℂ), 1]).det = 0 := by
    simp
  rw [this]
  exact not_isUnit_zero


theorem selfEnergy_of_not_summable {n m : Type*} [Fintype n] [DecidableEq n]
    (H₀ V : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ E : ℝ)
    (h : ¬ Summable fun k : ℕ => V * (reducedResolvent H₀ E₀ E * V) ^ k) :
    selfEnergy H₀ V Υ E₀ E = 0 := by
  rw [selfEnergy, tsum_eq_zero_of_not_summable h, Matrix.mul_zero, Matrix.zero_mul]

theorem selfEnergy_diagonal_zero_one_diverges :
    selfEnergy (diagonal ![(0 : ℂ), 1]) 1 !![(1 : ℂ); 0] 0 0 = 0 ∧
      greenFunction (diagonal ![(0 : ℂ), 1] + 1) !![(1 : ℂ); 0] 0 = !![-1] := by
  have hR : reducedResolvent (diagonal ![(0 : ℂ), 1]) 0 0 = diagonal ![0, -1] := by
    rw [reducedResolvent, cfc_diagonal_zero_one]
    norm_num
  have hv : ∀ k : ℕ, (((1 : Matrix (Fin 2) (Fin 2) ℂ) *
      (diagonal ![(0 : ℂ), -1] * 1) ^ k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = (-1) ^ k := by
    intro k
    simp [diagonal_pow]
  refine ⟨selfEnergy_of_not_summable _ _ _ _ _ ?_, ?_⟩
  · rw [hR]
    intro hs
    have hc : Continuous fun X : Matrix (Fin 2) (Fin 2) ℂ => X 1 1 :=
      (continuous_apply 1).comp (continuous_apply 1)
    have he := (hc.tendsto 0).comp hs.tendsto_atTop_zero
    simp only [Function.comp_def, hv] at he
    have hn := (continuous_norm.tendsto (0 : ℂ)).comp he
    simp only [Function.comp_def, norm_pow, norm_neg, norm_one, one_pow, norm_zero] at hn
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hn)
  · have hinv : ((((0 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (diagonal ![(0 : ℂ), 1] + 1))⁻¹ = !![-1, 0; 0, -1 / 2] := by
      apply inv_eq_left_inv
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two, one_apply]
    rw [greenFunction, hinv]
    ext i j
    fin_cases i
    fin_cases j
    simp [mul_apply, Fin.sum_univ_two]

end HoneycombVortexRegimes

end
