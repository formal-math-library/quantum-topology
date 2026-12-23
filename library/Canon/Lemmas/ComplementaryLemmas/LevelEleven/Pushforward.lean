import Canon.Lemmas.ComplementaryLemmas.LevelEleven.Hecke

/-!
# The map to the modular curve of level eleven

For `11 ∣ M` the map `X₀(M) → X₀(11)` given by `τ ↦ τ` carries some cycle to a nonzero multiple of
the cycle of the matrix `(7 -2; 11 -3)`.

## Main results

* `ComplementaryLemmas.LevelEleven.exists_comp_eq_nsmul`
* `ComplementaryLemmas.LevelEleven.tmul_nsmul_cycleA_ne_zero`
-/

open CongruenceSubgroup TensorProduct ComplementaryLemmas.WeightTwoPeriods
open scoped MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.LevelEleven

/-- The period of a power. -/
theorem eichlerPeriod_pow {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) (γ : Gamma0 N) (k : ℕ) :
    f.eichlerPeriod (γ ^ k) = k * f.eichlerPeriod γ := by
  induction k with
  | zero =>
    have h := eichlerPeriod_mul f 1 1
    rw [mul_one, left_eq_add] at h
    rw [pow_zero, h, Nat.cast_zero, zero_mul]
  | succ k ih =>
    rw [pow_succ, eichlerPeriod_mul, ih]
    push_cast
    ring

/-- A cycle on `X₀(M)` over a nonzero multiple of a cycle on `X₀(11)`. -/
theorem exists_comp_eq_nsmul {M : ℕ} [NeZero M] (hM : 11 ∣ M) :
    ∃ (φ : ModularCurve.jacobianPeriodLattice M) (k : ℕ), k ≠ 0 ∧
      ((k • cycleA : ModularCurve.jacobianPeriodLattice 11) :
        Module.Dual ℂ (CuspForm (Gamma0 11) 2)) =
      (φ : Module.Dual ℂ (CuspForm (Gamma0 M) 2)) ∘ₗ CuspForm.traceTranslate 11 M
        (ModularForm.degeneracyMatrix 1) (det_degeneracyMatrix_pos 1) := by
  obtain ⟨k, hk, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := Gamma0 M)) elevenA
  refine ⟨⟨periodFunctional ⟨_, h⟩, mem_jacobianPeriodLattice_iff.2 ⟨_, rfl⟩⟩, k, hk.ne', ?_⟩
  refine LinearMap.ext fun f => ?_
  have hα : (0 : ℝ) < ((ModularForm.degeneracyMatrix 1).map (Rat.castHom ℝ)).val.det := by
    rw [map_degeneracyMatrix, Matrix.det_fin_two_of]
    norm_num
  have hone : (ModularForm.degeneracyMatrix 1).map (Rat.castHom ℝ) = 1 := Units.ext (by
    rw [map_degeneracyMatrix, Units.val_one, Matrix.one_fin_two]
    simp)
  have h1 := eichlerPeriod_slash (γ := ⟨_, h⟩) (δ := ⟨elevenA, elevenA_mem⟩ ^ k) hα
    (coe_traceTranslate (det_degeneracyMatrix_pos 1)
      (exists_degeneracyMatrix_mul (N := 11) (M := M) (by simpa using! hM)) f)
    (by rw [hone, one_mul, mul_one]; rfl)
  rw [LinearMap.comp_apply]
  refine Eq.trans ?_ h1.symm
  rw [eichlerPeriod_pow]
  simp [cycleA, periodFunctional_apply]

/-- In characteristic zero a nonzero multiple of the cycle is not zero. -/
theorem tmul_nsmul_cycleA_ne_zero (O : Type*) [CommRing O] [CharZero O] {k : ℕ} (hk : k ≠ 0) :
    (1 : O) ⊗ₜ[ℤ] (k • cycleA) ≠ 0 := fun h => by
  have h1 : (latticeEquiv form_ne_zero).symm (k • cycleA) = ((k : ℤ), 0) := by
    rw [LinearEquiv.symm_apply_eq, ← natCast_zsmul]
    refine Subtype.ext (LinearMap.ext fun f => ?_)
    refine Eq.trans ?_ (combination_apply _ f).symm
    simp [cycleA, periodFunctional_apply]
  have h2 := congrArg (coordinates form_ne_zero O) h
  rw [coordinates_tmul, h1, map_zero] at h2
  exact hk (by simpa using congrArg Prod.fst h2)

end ComplementaryLemmas.LevelEleven
