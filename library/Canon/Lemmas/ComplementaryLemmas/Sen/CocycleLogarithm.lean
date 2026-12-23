import Canon.Lemmas.ComplementaryLemmas.Sen.CyclotomicLog
import Canon.Lemmas.ComplementaryLemmas.Sen.OneParameter
import Canon.Lemmas.ComplementaryLemmas.Sen.UltrametricMatrix
import Mathlib.FieldTheory.Galois.Profinite

/-!
# The logarithms of the matrices of a representation

Let `e` be a basis of a `C`-representation in which the matrices `U_σ`, `σ ∈ H`, are fixed by `H`
and depend only on `log χ(σ)`. Then `log U_σ = log χ(σ) Φ` for a matrix `Φ`.
-/

open Filter Topology Module

namespace ComplementaryLemmas.Sen

variable {p : ℕ} [hp : Fact p.Prime] {K Kbar C W : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [MulSemiringAction Gal(Kbar/K) C] [ContinuousSMul Gal(Kbar/K) C] [AddCommGroup W] [Module C W]
  [TopologicalSpace W] [IsModuleTopology C W] (ρ : SemilinearRep Gal(Kbar/K) C W) {d : ℕ}
  (e : Basis (Fin d) C W)

attribute [local instance] matrixNormedRing matrixNormedAlgebra isUltrametricDist_matrix
  completeSpace_matrix

omit [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] in
/-- The matrices of a representation depend continuously on the group element. -/
theorem continuous_cocycleMatrix : Continuous (ρ.cocycleMatrix e) :=
  Units.continuous_val.comp (ρ.cocycle e).continuous_toFun

omit [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] in
/-- The matrix of a group element is `1` if and only if it fixes the basis. -/
theorem cocycleMatrix_eq_one_iff (σ : Gal(Kbar/K)) :
    ρ.cocycleMatrix e σ = 1 ↔ ∀ j, ρ.act σ (e j) = e j := by
  refine ⟨fun h j => e.repr.injective (Finsupp.ext fun i => ?_), fun h => Matrix.ext fun i j => ?_⟩
  · rw [e.repr_self, Finsupp.single_eq_pi_single, Pi.single_apply]
    exact (congrFun (congrFun h i) j).trans (Matrix.one_apply ..)
  · rw [SemilinearRep.cocycleMatrix, Matrix.of_apply, h j, e.repr_self, Finsupp.single_eq_pi_single,
      Pi.single_apply, Matrix.one_apply]

/-- There is a matrix `Φ` with `log U_σ = log χ(σ) Φ` for all `σ ∈ H`. -/
theorem exists_tendsto_cocycleMatrix [IsGalois K Kbar] {H : Subgroup Gal(Kbar/K)}
    (hH : IsClosed (H : Set Gal(Kbar/K)))
    (hfix : ∀ σ ∈ H, ∀ τ ∈ H, σ • ρ.cocycleMatrix e τ = ρ.cocycleMatrix e τ)
    (hker : ∀ σ ∈ H, cyclotomicCharacter.log p K Kbar σ = 0 → ∀ j, ρ.act σ (e j) = e j) :
    ∃ Φ : Matrix (Fin d) (Fin d) C, ∀ σ ∈ H, Tendsto (fun m : ℕ =>
      ((m.factorial : ℕ) : ℚ_[p])⁻¹ • (ρ.cocycleMatrix e σ ^ m.factorial - 1)) atTop
        (𝓝 (cyclotomicCharacter.log p K Kbar σ • Φ)) := by
  have hmul (σ τ : Gal(Kbar/K)) : ρ.cocycleMatrix e (σ * τ) =
      ρ.cocycleMatrix e σ * σ • ρ.cocycleMatrix e τ :=
    congrArg Units.val ((ρ.cocycle e).map_mul' σ τ)
  exact exists_tendsto_smul (continuous_cocycleMatrix ρ e) hH
    ((cocycleMatrix_eq_one_iff ρ e 1).2 fun j => by rw [map_one]; rfl)
    (fun σ hσ τ hτ => by rw [hmul, hfix σ hσ τ hτ]) (continuous_cyclotomicCharacter_log p K Kbar)
    (cyclotomicCharacter_log_mul p K Kbar)
    fun σ hσ h => (cocycleMatrix_eq_one_iff ρ e σ).2 (hker σ hσ h)

omit [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] in
/-- A group element that fixes the coordinates of a vector acts on it by its matrix. -/
theorem act_eq_toLin {σ : Gal(Kbar/K)} {w : W} (hw : ∀ i, σ • e.repr w i = e.repr w i) :
    ρ.act σ w = Matrix.toLin e e (ρ.cocycleMatrix e σ) w := by
  conv_lhs => rw [← e.sum_repr w]
  conv_rhs => rw [← e.sum_repr w]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ρ.act_smul, hw, map_smul, Matrix.toLin_self]
  exact congrArg _ (e.sum_repr _).symm

/-- If `log U_σ = log χ(σ) Φ` for all `σ ∈ H`, then `(γ(w) - w)/log χ(γ)` tends to `Φ(w)` when
`γ ∈ H` tends to `1`, for the vectors `w` whose coordinates are fixed by `H`. -/
theorem tendsto_act_sub {H : Subgroup Gal(Kbar/K)} {Φ : Matrix (Fin d) (Fin d) C}
    (hΦ : ∀ σ ∈ H, Tendsto (fun m : ℕ =>
      ((m.factorial : ℕ) : ℚ_[p])⁻¹ • (ρ.cocycleMatrix e σ ^ m.factorial - 1)) atTop
        (𝓝 (cyclotomicCharacter.log p K Kbar σ • Φ)))
    {w : W} (hw : ∀ σ ∈ H, ∀ i, σ • e.repr w i = e.repr w i) :
    Tendsto (fun γ => algebraMap ℚ_[p] C (cyclotomicCharacter.log p K Kbar γ)⁻¹ • (ρ.act γ w - w))
      (𝓝[{γ | γ ∈ H ∧ cyclotomicCharacter.log p K Kbar γ ≠ 0}] 1) (𝓝 (Matrix.toLin e e Φ w)) := by
  have h := tendsto_inv_smul_sub_one (continuous_cocycleMatrix ρ e)
    ((cocycleMatrix_eq_one_iff ρ e 1).2 fun j => by rw [map_one]; rfl) (S := H) hΦ
  have hcont : Continuous fun M : Matrix (Fin d) (Fin d) C => Matrix.toLin e e M w := by
    have := IsModuleTopology.toContinuousSMul C W
    have := IsModuleTopology.toContinuousAdd C W
    simp only [Matrix.toLin_apply]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
      (continuous_id.matrix_mulVec continuous_const)).smul continuous_const
  refine ((hcont.tendsto Φ).comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  rw [Function.comp_apply, act_eq_toLin ρ e (hw γ hγ.1), ← algebraMap_smul C, map_smul, map_sub,
    Matrix.toLin_one, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]

omit [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [MulSemiringAction Gal(Kbar/K) C] [ContinuousSMul Gal(Kbar/K) C] [AddCommGroup W] [Module C W]
  [TopologicalSpace W] [IsModuleTopology C W] in
/-- Near `1` there are elements of `H` with `log χ(γ) ≠ 0`, if there are any in `H`. -/
theorem neBot_nhdsWithin [IsGalois K Kbar] {H : Subgroup Gal(Kbar/K)} {σ : Gal(Kbar/K)} (hσ : σ ∈ H)
    (hσ0 : cyclotomicCharacter.log p K Kbar σ ≠ 0) :
    (𝓝[{γ | γ ∈ H ∧ cyclotomicCharacter.log p K Kbar γ ≠ 0}] 1).NeBot := by
  have h : Tendsto (fun m : ℕ => σ ^ m.factorial) atTop
      (𝓝[{γ | γ ∈ H ∧ cyclotomicCharacter.log p K Kbar γ ≠ 0}] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_factorial σ, Eventually.of_forall fun m =>
      ⟨pow_mem hσ _, ?_⟩⟩
    rw [cyclotomicCharacter_log_pow]
    exact mul_ne_zero (Nat.cast_ne_zero.2 m.factorial_ne_zero) hσ0
  exact h.neBot

/-- If `log U_σ = log χ(σ) Φ` for all `σ` in an open subgroup `H`, then `Φ = 0` if and only if the
basis is fixed by an open subgroup. -/
theorem eq_zero_iff [IsGalois K Kbar] {H : Subgroup Gal(Kbar/K)}
    (hH : IsOpen (H : Set Gal(Kbar/K))) {Φ : Matrix (Fin d) (Fin d) C}
    (hΦ : ∀ σ ∈ H, Tendsto (fun m : ℕ =>
      ((m.factorial : ℕ) : ℚ_[p])⁻¹ • (ρ.cocycleMatrix e σ ^ m.factorial - 1)) atTop
        (𝓝 (cyclotomicCharacter.log p K Kbar σ • Φ)))
    {σ : Gal(Kbar/K)} (hσ : σ ∈ H) (hσ0 : cyclotomicCharacter.log p K Kbar σ ≠ 0) :
    Φ = 0 ↔ ∀ᶠ γ in 𝓝 (1 : Gal(Kbar/K)), ∀ j, ρ.act γ (e j) = e j := by
  have hU1 := (cocycleMatrix_eq_one_iff ρ e 1).2 fun j => by rw [map_one]; rfl
  constructor
  · rintro rfl
    have h : Tendsto (fun γ => ‖ρ.cocycleMatrix e γ - 1‖) (𝓝 1) (𝓝 0) := by
      have := ((continuous_cocycleMatrix ρ e).sub
        (continuous_const (y := (1 : Matrix (Fin d) (Fin d) C)))).norm.tendsto 1
      rwa [Pi.sub_apply, hU1, sub_self, norm_zero] at this
    filter_upwards [h.eventually_lt_const (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero) :
      0 < ‖(p : ℚ_[p])‖), hH.mem_nhds (one_mem H)] with γ hγ hγH
    refine (cocycleMatrix_eq_one_iff ρ e γ).1 (eq_one_of_tendsto_zero hγ ?_)
    have := hΦ γ hγH
    rw [smul_zero] at this
    exact this
  · intro h
    have := neBot_nhdsWithin hσ hσ0
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_inv_smul_sub_one
      (continuous_cocycleMatrix ρ e) hU1 (S := H) hΦ) tendsto_const_nhds ?_
    filter_upwards [nhdsWithin_le_nhds h] with γ hγ
    rw [(cocycleMatrix_eq_one_iff ρ e γ).2 hγ, sub_self, smul_zero]

end ComplementaryLemmas.Sen
