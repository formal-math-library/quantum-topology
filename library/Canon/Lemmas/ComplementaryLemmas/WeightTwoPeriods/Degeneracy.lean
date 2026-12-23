import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HeckeFormula
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.TraceTranslate

/-!
# Degeneracy maps and Hecke operators

The pull-back of cusp forms of weight two along `τ ↦ tτ`, from level `N` to a level `M` that `N t`
divides, commutes with the Hecke operators `T_n` for `n` prime to `t` whose divisors are prime to
`N` exactly when they are prime to `M`. On the lattices of periods the transpose for `t = 1` has a
finite cokernel, since a power of each element of `Γ₀(N)` lies in `Γ₀(M)`.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.traceTranslate_comp_gamma0Hecke`
* `ComplementaryLemmas.WeightTwoPeriods.exists_comp_traceTranslate_eq_smul`
-/

noncomputable section

open UpperHalfPlane CongruenceSubgroup ComplementaryLemmas.HeckeMatrices
open scoped MatrixGroups ModularForm

namespace ComplementaryLemmas.WeightTwoPeriods

variable {N M : ℕ} [NeZero N] [NeZero M]

/-- For `t` prime to `d`, multiplication by `t` permutes the residues modulo `d`. -/
theorem sum_range_mul_mod {A : Type*} [AddCommMonoid A] {t d : ℕ} (h : t.Coprime d) (F : ℕ → A) :
    ∑ b ∈ Finset.range d, F (t * b % d) = ∑ b ∈ Finset.range d, F b := by
  have hm : Set.MapsTo (fun b ↦ t * b % d) (Finset.range d) (Finset.range d) := fun b hb ↦
    Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ ((Nat.zero_le b).trans_lt
      (Finset.mem_range.1 hb))))
  have hi : Set.InjOn (fun b ↦ t * b % d) (Finset.range d) := fun b hb c hc hbc ↦ by
    have hbc : b % d = c % d := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_comm.1 h) hbc
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 hb), Nat.mod_eq_of_lt (Finset.mem_range.1 hc)] at hbc
  exact Finset.sum_nbij _ hm hi (Finset.surjOn_of_injOn_of_card_le _ hm hi le_rfl) fun _ _ ↦ rfl

/-- **The degeneracy maps commute with the Hecke operators** away from the level. -/
theorem traceTranslate_comp_gamma0Hecke {t : ℕ+} (h : N * t ∣ M) {n : ℕ} (ht : (t : ℕ).Coprime n)
    (hn : ∀ a, a ∣ n → (a.Coprime N ↔ a.Coprime M)) :
    CuspForm.traceTranslate N M (ModularForm.degeneracyMatrix t) (det_degeneracyMatrix_pos t) ∘ₗ
        CuspForm.gamma0Hecke N n =
      CuspForm.gamma0Hecke M n ∘ₗ
        CuspForm.traceTranslate N M (ModularForm.degeneracyMatrix t)
          (det_degeneracyMatrix_pos t) := by
  refine LinearMap.ext fun f ↦ DFunLike.coe_injective ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    coe_traceTranslate _ (exists_degeneracyMatrix_mul h), coe_gamma0Hecke, coe_gamma0Hecke,
    coe_traceTranslate _ (exists_degeneracyMatrix_mul h), SlashAction.sum_slash]
  refine Finset.sum_congr (Finset.filter_congr fun p hp ↦
    hn _ (Dvd.intro _ (Nat.mem_divisorsAntidiagonal.1 hp).1)) fun p hp ↦ ?_
  obtain ⟨hp, hn0⟩ := Nat.mem_divisorsAntidiagonal.1 (Finset.mem_filter.1 hp).1
  have hp0 : p.1 * p.2 ≠ 0 := hp.trans_ne hn0
  rw [SlashAction.sum_slash, ← sum_range_mul_mod (ht.coprime_dvd_right (Dvd.intro_left _ hp))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← SlashAction.slash_mul, ← SlashAction.slash_mul]
  refine (slash_eq_of_eq_mul f (γ := ModularGroup.T ^ ((t * b / p.2 : ℕ) : ℤ))
    (A := !![(t : ℤ) * p.1, t * b; 0, p.2]) (B := !![(t : ℤ) * p.1, (t * b % p.2 : ℕ); 0, p.2])
    ?_ ?_ ?_ ?_).symm
  · rw [Gamma0_mem, ModularGroup.coe_T_zpow]
    simp
  · rw [Units.val_mul, map_degeneracyMatrix, val_heckeMatrix hp0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Units.val_mul, map_degeneracyMatrix, val_heckeMatrix hp0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · have h : ((t * b : ℕ) : ℤ) = (t * b % p.2 : ℕ) + (t * b / p.2 : ℕ) * p.2 := by
      exact_mod_cast (Nat.mod_add_div' _ _).symm
    rw [ModularGroup.coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast h

omit [NeZero N] in
/-- The periods of a power. -/
theorem periodFunctional_pow (γ : Gamma0 N) (k : ℕ) :
    periodFunctional (γ ^ k) = k • periodFunctional γ :=
  congrArg Multiplicative.toAdd (map_pow (periodHom N) γ k)

/-- **The degeneracy map `H₁(X₀(M), ℤ) ⟶ H₁(X₀(N), ℤ)` has finite cokernel.** -/
theorem exists_comp_traceTranslate_eq_smul (h : N ∣ M) : ∃ k : ℕ, k ≠ 0 ∧
    ∀ φ ∈ ModularCurve.jacobianPeriodLattice N, ∃ ψ ∈ ModularCurve.jacobianPeriodLattice M,
      ψ ∘ₗ CuspForm.traceTranslate N M (ModularForm.degeneracyMatrix 1)
        (det_degeneracyMatrix_pos 1) = k • φ := by
  have hi : (Gamma0 M).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  refine ⟨_, ((Gamma0 M).index).factorial_ne_zero, fun φ hφ ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := mem_jacobianPeriodLattice_iff.1 hφ
  have hγ := Subgroup.pow_mem_of_index_ne_zero_of_dvd hi (γ : SL(2, ℤ))
    (n := ((Gamma0 M).index).factorial) fun m hm hm' ↦ Nat.dvd_factorial hm hm'
  refine ⟨_, mem_jacobianPeriodLattice_iff.2 ⟨⟨_, hγ⟩, rfl⟩, ?_⟩
  rw [← periodFunctional_pow]
  refine LinearMap.ext fun f ↦ eichlerPeriod_slash (α := (ModularForm.degeneracyMatrix 1).map
    (Rat.castHom ℝ)) ?_ (coe_traceTranslate _ (exists_degeneracyMatrix_mul (by simpa using h)) f) ?_
  · rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact det_degeneracyMatrix_pos 1
  · have h1 : (ModularForm.degeneracyMatrix 1).map (Rat.castHom ℝ) = 1 := Units.ext (by
      rw [map_degeneracyMatrix]
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    rw [h1, one_mul, mul_one]
    rfl

end ComplementaryLemmas.WeightTwoPeriods
