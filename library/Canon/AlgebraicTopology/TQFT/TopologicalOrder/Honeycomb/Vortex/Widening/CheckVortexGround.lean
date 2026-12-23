import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex.Sanity
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex.Widening.Agreement


noncomputable section

namespace HoneycombVortexGround

open Complex Matrix HoneycombLattice HoneycombVortexSanity Filter Topology


theorem effectiveHamiltonian_of_not_summable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (H₀ V : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ : ℝ)
    (h : ¬ Summable fun k : ℕ => V * (reducedResolvent H₀ E₀ E₀ * V) ^ k) :
    effectiveHamiltonian H₀ V Υ E₀ = (E₀ : ℂ) • 1 := by
  rw [effectiveHamiltonian, selfEnergy, tsum_eq_zero_of_not_summable h, Matrix.mul_zero,
    Matrix.zero_mul, add_zero]

theorem effectiveHamiltonian_nonHermitian {m : Type*} [Fintype m] [DecidableEq m]
    (V : Matrix (Fin 2) (Fin 2) ℂ) (Υ : Matrix (Fin 2) m ℂ) (E₀ : ℝ) :
    effectiveHamiltonian !![(0 : ℂ), 1; 0, 0] V Υ E₀ = (E₀ : ℂ) • 1 + Υᴴ * V * Υ := by
  have hR : reducedResolvent !![(0 : ℂ), 1; 0, 0] E₀ E₀ = 0 := by
    refine cfc_apply_of_not_predicate _ fun h => ?_
    have := congrFun (congrFun h.star_eq 1) 0
    simp [star_apply] at this
  rw [effectiveHamiltonian, selfEnergy, hR, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]


theorem groundReducedResolvent_diagonal_zero_one_eq_zero_iff (E₀ : ℝ)
    (hH : (diagonal ![(0 : ℂ), 1]).IsHermitian)
    (hE₀ : IsLeast (spectrum ℝ (diagonal ![(0 : ℂ), 1])) E₀) (E : ℝ) :
    groundReducedResolvent (diagonal ![(0 : ℂ), 1]) E₀ hH hE₀ E = 0 ↔ E = 1 := by
  obtain rfl := hE₀.unique isLeast_spectrum_diagonal_zero_one
  rw [groundReducedResolvent, reducedResolvent, cfc_diagonal_zero_one]
  constructor
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp at h11
    exact_mod_cast sub_eq_zero.1 h11
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp


theorem groundGreenFunction_of_not_isUnit {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (H₀ V : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ : ℝ)
    (h : IsGroundEmbedding H₀ Υ E₀) (E : ℝ)
    (hE : ¬ IsUnit ((E : ℂ) • (1 : Matrix n n ℂ) - (H₀ + V)).det) :
    groundGreenFunction H₀ V Υ E₀ h E = 0 := by
  rw [groundGreenFunction, greenFunction, nonsing_inv_apply_not_isUnit _ hE, Matrix.mul_zero,
    Matrix.zero_mul]

theorem groundGreenFunction_eq_of_mul_eq_one {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (H₀ V X : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ : ℝ)
    (h : IsGroundEmbedding H₀ Υ E₀) (E : ℝ)
    (hX : ((E : ℂ) • (1 : Matrix n n ℂ) - (H₀ + V)) * X = 1) :
    groundGreenFunction H₀ V Υ E₀ h E = Υᴴ * X * Υ := by
  rw [groundGreenFunction, greenFunction, inv_eq_right_inv hX]

theorem groundGreenFunction_diagonal_zero_one_pole (E₀ : ℝ)
    (h : IsGroundEmbedding (diagonal ![(0 : ℂ), 1]) !![(1 : ℂ); 0] E₀) :
    groundGreenFunction (diagonal ![(0 : ℂ), 1]) 0 !![(1 : ℂ); 0] E₀ h 0 = 0 := by
  refine groundGreenFunction_of_not_isUnit _ _ _ _ h _ ?_
  have hdet : ((((0 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (diagonal ![(0 : ℂ), 1] + 0)).det = 0 := by
    simp
  rw [hdet]
  exact not_isUnit_zero


theorem groundGreenFunction_eq_inv_groundSelfEnergy
    (h : IsGroundEmbedding (diagonal ![(0 : ℂ), 1]) !![(1 : ℂ); 0] 0) :
    groundGreenFunction (diagonal ![(0 : ℂ), 1]) !![0, 1 / 2; 1 / 2, 0] !![(1 : ℂ); 0] 0 h 0 =
      (((((0 : ℝ) - 0 : ℝ)) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        groundSelfEnergy (diagonal ![(0 : ℂ), 1]) !![0, 1 / 2; 1 / 2, 0] !![(1 : ℂ); 0] 0 h
          0)⁻¹ := by
  rw [groundGreenFunction_diagonal_zero_one 0 h, groundSelfEnergy_diagonal_zero_one 0 h]
  symm
  apply inv_eq_left_inv
  ext i j
  fin_cases i
  fin_cases j
  norm_num

theorem groundSelfEnergy_diagonal_zero_one_diverges
    (h : IsGroundEmbedding (diagonal ![(0 : ℂ), 1]) !![(1 : ℂ); 0] 0) :
    groundSelfEnergy (diagonal ![(0 : ℂ), 1]) 1 !![(1 : ℂ); 0] 0 h 0 = 0 ∧
      groundGreenFunction (diagonal ![(0 : ℂ), 1]) 1 !![(1 : ℂ); 0] 0 h 0 = !![-1] ∧
      groundGreenFunction (diagonal ![(0 : ℂ), 1]) 1 !![(1 : ℂ); 0] 0 h 0 ≠
        (((((0 : ℝ) - 0 : ℝ)) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
          groundSelfEnergy (diagonal ![(0 : ℂ), 1]) 1 !![(1 : ℂ); 0] 0 h 0)⁻¹ := by
  have hR : reducedResolvent (diagonal ![(0 : ℂ), 1]) 0 0 = diagonal ![0, -1] := by
    rw [reducedResolvent, cfc_diagonal_zero_one]
    norm_num
  have hv : ∀ k : ℕ, (((1 : Matrix (Fin 2) (Fin 2) ℂ) *
      (diagonal ![(0 : ℂ), -1] * 1) ^ k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = (-1) ^ k := by
    intro k
    simp [diagonal_pow]
  have hS : groundSelfEnergy (diagonal ![(0 : ℂ), 1]) 1 !![(1 : ℂ); 0] 0 h 0 = 0 := by
    rw [groundSelfEnergy, selfEnergy, tsum_eq_zero_of_not_summable, Matrix.mul_zero,
      Matrix.zero_mul]
    rw [hR]
    intro hs
    have hc : Continuous fun X : Matrix (Fin 2) (Fin 2) ℂ => X 1 1 :=
      (continuous_apply 1).comp (continuous_apply 1)
    have he := (hc.tendsto 0).comp hs.tendsto_atTop_zero
    simp only [Function.comp_def, hv] at he
    have hn := (continuous_norm.tendsto (0 : ℂ)).comp he
    simp only [Function.comp_def, norm_pow, norm_neg, norm_one, one_pow, norm_zero] at hn
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hn)
  have hG : groundGreenFunction (diagonal ![(0 : ℂ), 1]) 1 !![(1 : ℂ); 0] 0 h 0 = !![-1] := by
    have hinv : ((((0 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (diagonal ![(0 : ℂ), 1] + 1))⁻¹ = !![-1, 0; 0, -1 / 2] := by
      apply inv_eq_left_inv
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two, one_apply]
    rw [groundGreenFunction, greenFunction, hinv]
    ext i j
    fin_cases i
    fin_cases j
    simp [mul_apply, Fin.sum_univ_two]
  refine ⟨hS, hG, ?_⟩
  rw [hG, hS]
  intro hc
  have := congrFun (congrFun hc 0) 0
  simp at this


theorem groundEffectiveHamiltonian_of_not_summable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (H₀ V : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ : ℝ)
    (h : IsGroundEmbedding H₀ Υ E₀)
    (hs : ¬ Summable fun k : ℕ => V * (reducedResolvent H₀ E₀ E₀ * V) ^ k) :
    groundEffectiveHamiltonian H₀ V Υ E₀ h = (E₀ : ℂ) • 1 := by
  rw [groundEffectiveHamiltonian, effectiveHamiltonian, selfEnergy,
    tsum_eq_zero_of_not_summable hs, Matrix.mul_zero, Matrix.zero_mul, add_zero]

theorem groundEffectiveHamiltonian_diagonal_zero_one_diverges
    (h : IsGroundEmbedding (diagonal ![(0 : ℂ), 1]) !![(1 : ℂ); 0] 0) :
    groundEffectiveHamiltonian (diagonal ![(0 : ℂ), 1]) 1 !![(1 : ℂ); 0] 0 h = 0 ∧
      ((0 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) +
          ((((0 : ℝ) - 0 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
            (groundGreenFunction (diagonal ![(0 : ℂ), 1]) 1 !![(1 : ℂ); 0] 0 h 0)⁻¹) = 1 := by
  obtain ⟨hS, hG, -⟩ := groundSelfEnergy_diagonal_zero_one_diverges h
  refine ⟨?_, ?_⟩
  · rw [groundSelfEnergy] at hS
    rw [groundEffectiveHamiltonian, effectiveHamiltonian, hS]
    simp
  · rw [hG]
    have hinv : (!![-1] : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = !![-1] := by
      apply inv_eq_left_inv
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [hinv]
    ext i j
    fin_cases i
    fin_cases j
    simp


theorem signFlipRegion_xyLink_of_even {L M : ℕ} (hL : Even L) (hM : Even M)
    (r : ZMod L × ZMod M) (α : Fin 3) (hα : α ≠ 2) :
    evenEnd (r, α) ∈ signFlipRegion L M ↔ oddEnd (r, α) ∈ signFlipRegion L M := by
  have hidx := (effectiveSublattice_index_eq_two_iff L M).2 ⟨hL, hM⟩
  have hx : (linkShift 0 : ZMod L × ZMod M) ∉ effectiveSublattice L M := by
    have e : (linkShift 0 : ZMod L × ZMod M) = (((-1 : ℤ) : ZMod L), ((0 : ℤ) : ZMod M)) := by
      simp [linkShift]
    rw [e, mem_effectiveSublattice_iff_even_add hL hM]
    decide
  have hy : (linkShift 1 : ZMod L × ZMod M) ∉ effectiveSublattice L M := by
    have e : (linkShift 1 : ZMod L × ZMod M) = (((0 : ℤ) : ZMod L), ((-1 : ℤ) : ZMod M)) := by
      simp [linkShift]
    rw [e, mem_effectiveSublattice_iff_even_add hL hM]
    decide
  have hs : (linkShift α : ZMod L × ZMod M) ∉ effectiveSublattice L M := by
    match α, hα with
    | 0, _ => exact hx
    | 1, _ => exact hy
    | 2, h => exact absurd rfl h
  simp only [signFlipRegion, evenEnd, oddEnd, Set.mem_ofPred_eq,
    AddSubgroup.add_mem_iff_of_index_two hidx]
  simp [hs]

theorem signFlipRegion_three_two_xLink :
    evenEnd (((0 : ZMod 3 × ZMod 2)), (0 : Fin 3)) ∉ signFlipRegion 3 2 ∧
      oddEnd (((0 : ZMod 3 × ZMod 2)), (0 : Fin 3)) ∈ signFlipRegion 3 2 := by
  have hmem : ((-1, 0) : ZMod 3 × ZMod 2) ∈ effectiveSublattice 3 2 := by
    rw [effectiveSublattice, AddSubgroup.mem_closure_pair]
    exact ⟨1, 1, by decide⟩
  refine ⟨?_, ?_⟩
  · simp [signFlipRegion, evenEnd, zero_mem]
  · simp [signFlipRegion, oddEnd, linkShift, hmem]

end HoneycombVortexGround

end
