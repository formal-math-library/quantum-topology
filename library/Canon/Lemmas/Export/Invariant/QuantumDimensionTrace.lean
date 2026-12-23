/-
The trace of the pivotal element as Weyl's product.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.QuantumDim
import Canon.Lemmas.QuantumInvariant.ColourModule
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Lemmas.RootSystem.WeylCharacterValue
import Canon.Lemmas.RootSystem.WeylDimensionFormula
import Canon.Lemmas.RootSystem.WeylProductZeros
import Canon.RootSystem.QuantumDimension

/-!
# The quantum dimension of a block of a sum of modules

At a parameter that is not a root of unity the trace of `K_{-2ρ}` on the block of highest weight
`μ` is Weyl's product, so the image of the quantum dimension `dim_q L(μ)` of `ℚ(v)` under any
substitution `v ↦ s ^ D`.

## Main statements

* `Export.quantumDim_mul_qWeylProduct`
* `Export.quantumDim_eq_map_quantumDimension`
-/

noncomputable section

open QuantumGroup QuantumInvariant WRT.Lie

namespace Export

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K] (s : Kˣ)
  {N : ℕ} (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K)
  {col : Fin N → I → ℤ}

/-- **Weyl's formula for a block.** The quantum dimension of the block of `μ` times Weyl's product
at `ρ` is Weyl's product at `μ + ρ`. -/
theorem quantumDim_mul_qWeylProduct (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {μ : I → ℤ} (hμ : μ ∈ Set.range col) :
    IsStrongKirbyLevel.quantumDim C s ρ col μ * C.qWeylProduct (s ^ C.index) C.rho =
      C.qWeylProduct (s ^ C.index) (μ + C.rho) := by
  classical
  have hq := pow_index_pow_ne_one C s hC hs
  obtain ⟨a, rfl⟩ := hμ
  have hdom : C.IsDominant (col a) := hρ.nonneg hq a
  obtain ⟨N₁, ρ₁, hN, hρ₁⟩ := exists_isHighestWeightSum_const C s hC hq hdom
  have : Nonempty (Fin N₁) := ⟨⟨0, hN⟩⟩
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  rw [quantumDim_eq_of_isHighestWeightSum C s ρ ρ₁ hq hρ hρ₁ hw₀ ⟨a, rfl⟩ ⟨⟨0, hN⟩, rfl⟩]
  have htr : IsStrongKirbyLevel.quantumDim C s ρ₁ (fun _ => col a) (col a) =
      Matrix.trace (ρ₁ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) := by
    simp [IsStrongKirbyLevel.quantumDim, Matrix.trace]
  have hweight : ∀ (ν : I →₀ ℤ) (η : I → ℤ), C.weight η ν = C.form ν η := fun ν η => by
    rw [CartanDatum.weight_apply, Finsupp.sum_fintype _ _ (fun i => by rw [zero_mul])]
    rfl
  rw [htr, trace_K_eq_finsum hq (hρ₁.iSup_weightVectors_eq_top hq),
    ← C.finsum_coeff_weylCharacter_mul_qWeylProduct (s ^ C.index) hC (col a),
    ← C.finsum_coeff_weylCharacter_neg_twoRho (s ^ C.index) hC (col a)]
  refine congrArg (· * _) (finsum_congr fun η => ?_)
  rw [← finrank_weightVectors_eq_coeff_weylCharacter hC hq hdom hρ₁ η, Int.cast_natCast, hweight]

/-- The quantum dimension of a block is the image of `dim_q L(μ)` under a substitution
`v ↦ s ^ D`. -/
theorem quantumDim_eq_map_quantumDimension (hC : C.IsSimple) (hs : ¬ IsOfFinOrder s)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {μ : I → ℤ} (hμ : μ ∈ Set.range col)
    {φ : RatFunc ℚ →+* K} (hφ : φ RatFunc.X = ((s ^ C.index : Kˣ) : K)) :
    IsStrongKirbyLevel.quantumDim C s ρ col μ = φ (C.quantumDimension μ) := by
  classical
  have hq := pow_index_pow_ne_one C s hC.1 hs
  have hdom : C.IsDominant μ := by
    obtain ⟨a, rfl⟩ := hμ
    exact hρ.nonneg hq a
  have hne : C.qWeylProduct (s ^ C.index) C.rho ≠ 0 := by
    rw [C.qWeylProduct_ne_zero_iff _ hC.1]
    intro β hβ hdvd
    have h0 : orderOf ((s ^ C.index) ^ 2) = 0 := orderOf_eq_zero fun h => by
      obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      exact hq (2 * n) (by omega) (by rw [pow_mul, hn1])
    rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
    exact (C.form_pos hβ.2 (C.ne_zero_of_mem_roots hβ.1) fun _ => zero_lt_one).ne' hdvd
  refine mul_right_cancel₀ hne ?_
  rw [quantumDim_mul_qWeylProduct C s ρ hC.1 hs hρ hμ, CartanDatum.quantumDimension,
    if_pos ⟨hC, hdom⟩, finprod_mem_eq_finite_toFinset_prod _ hC.1.finite_positiveRoots,
    map_prod, C.qWeylProduct_eq_prod _ hC.1, C.qWeylProduct_eq_prod _ hC.1,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β hβ => ?_
  rw [C.qWeylProduct_eq_prod _ hC.1, Finset.prod_ne_zero_iff] at hne
  simp only [map_div₀, map_sub, map_zpow₀, hφ, ← Units.val_zpow_eq_zpow_val]
  rw [div_mul_cancel₀ _ (hne β hβ)]

end Export

end
