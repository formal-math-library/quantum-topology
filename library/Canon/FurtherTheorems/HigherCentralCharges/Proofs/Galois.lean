import Canon.Lemmas.FrobeniusSchur.Rotation
import Canon.Lemmas.TensorCat.HigherCentralCharge.Signature
import Canon.Lemmas.TensorCat.HigherGaussSum
import Canon.FurtherTheorems.HigherCentralCharges.Statements

/-!
# Higher central charges of a modular category: proof

The higher central charges of a modular category, pseudounitary or not, are given by the first one
and the signature of the square root of the categorical dimension.
-/

universe v u

namespace FurtherTheorems.HigherCentralCharges

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat

-- the field of algebraic numbers gets the `CharZero` instance with which the statement is read
attribute [local instance 1100] SubsemiringClass.instCharZero

/-- The higher central charges of a modular category.

Route: as in the published proof of Ng, Rowell, Wang and Zhang.  The theorem of Ng, Schopieray and
Wang on `τ_n` and the formula of Dong, Lin and Ng for the twist of the label of `σ` are both in
`TensorCat.IsModular.exists_galois_gaussSum`, and absolute values are taken in
`TensorCat.IsModular.exists_galois_centralCharge`.  That the exponent is the order of the T-matrix,
after Ng and Schauenburg, is `FrobeniusSchur.exponent_eq_orderOf_diagonal_twistScalar`.  Departure:
`σ` is first extended to an automorphism of the complex numbers. -/
theorem higherCentralCharge_eq_algebraicSignature_mul_proved {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular ℂ θ)
    (N : ℕ) (hN : letI : PivotalCategoryB C := twistPivotal θ hC.1.2.1
      N = FrobeniusSchur.exponent ℂ C)
    (ζ : algebraicClosure ℚ ℂ) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) (_hn : IsCoprime n (N : ℤ))
    (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (hσ : σ⁻¹ ζ = ζ ^ n) :
    higherGaussSum ℂ θ n ≠ 0 ∧
    ∃ D : ℝ, 0 < D ∧ (D : ℂ) ^ 2 = premodularDim ℂ θ ∧
      ∃ hξ : higherCentralCharge θ 1 ∈ algebraicClosure ℚ ℂ,
        ∀ γ : ℂ, γ ^ 3 = higherCentralCharge θ 1 → ∃ hγ : γ ∈ algebraicClosure ℚ ℂ,
          higherCentralCharge θ n =
            ((algebraicSignature σ D : ℤ) : ℂ) * (σ ⟨_, hξ⟩ : algebraicClosure ℚ ℂ) *
              (γ ^ n / (σ (σ (⟨γ, hγ⟩ ^ n)) : algebraicClosure ℚ ℂ)) := by
  classical
  have := hC.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have hR := hC.1.2
  have hT := hC.isOfFinOrder_diagonal_twistScalar ℂ
  replace hN : N = orderOf (twistMatrix ℂ θ) :=
    hN.trans (FrobeniusSchur.exponent_eq_orderOf_diagonal_twistScalar hC)
  have hN0 : 0 < N := hN ▸ hT.orderOf_pos
  have : NeZero N := ⟨hN0.ne'⟩
  have hsum : ∀ n : ℤ, higherGaussSum ℂ θ n =
      ∑ a : SimpleClass C, twistScalar ℂ θ a.out ^ n * ribbonScalarDim ℂ θ a.out ^ 2 := fun n => by
    rw [higherGaussSum, if_pos hC.1, finsum_eq_sum_of_fintype]
  have hg1 : higherGaussSum ℂ θ 1 = gaussSum ℂ θ 1 := by
    rw [hsum, IsPremodular.gaussSum_eq_sum ℂ hC.1]
    rfl
  have hξ1 : higherCentralCharge θ 1 = gaussSum ℂ θ 1 / (‖gaussSum ℂ θ 1‖ : ℂ) := by
    rw [higherCentralCharge, hg1]
  have hξ : higherCentralCharge θ 1 ∈ algebraicClosure ℚ ℂ := by
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.mp (hξ1 ▸ hC.isOfFinOrder_gaussSum_div_norm)
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hm (e ▸ isAlgebraic_one))
  obtain ⟨σ', hσ'⟩ := Complex.exists_ringEquiv_extending σ
  -- the automorphism carries the `n`-th powers of the twists to the twists
  have hprim : IsPrimitiveRoot (ζ : ℂ) N :=
    hζ.map_of_injective (f := (algebraicClosure ℚ ℂ).val) Subtype.val_injective
  have hσζ : σ' ((ζ : ℂ) ^ n) = ζ := by
    have h1 : σ (ζ ^ n) = ζ := by rw [← hσ]; exact σ.apply_symm_apply ζ
    have h2 := hσ' (ζ ^ n)
    rwa [h1] at h2
  have htw : ∀ i : SimpleClass C, σ' (twistScalar ℂ θ i.out ^ n) = twistScalar ℂ θ i.out := by
    intro i
    obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one (ξ := twistScalar ℂ θ i.out)
      (by rw [hN]; exact twistScalar_pow_orderOf_diagonal ℂ θ i)
    rw [← hj, ← zpow_natCast, zpow_comm, zpow_natCast, map_pow, hσζ, zpow_natCast]
  have key : ∀ γ : ℂ, γ ^ 3 = higherCentralCharge θ 1 → higherGaussSum ℂ θ n ≠ 0 ∧
      higherCentralCharge θ n = ((dimensionSignature σ C : ℤ) : ℂ) * σ' (higherCentralCharge θ 1) *
        (γ ^ n / σ' (σ' γ) ^ n) := by
    intro γ hγ
    obtain ⟨c, -, -, hne, -, hξn, hsig, -⟩ := hC.exists_galois_centralCharge σ' htw (hξ1 ▸ hγ)
    rw [hsum n]
    refine ⟨hne, ?_⟩
    rw [higherCentralCharge, hsum n, hξn, hsig, hξ1, coe_dimensionSignature_eq_sign hσ' C]
  obtain ⟨hg, hgeq⟩ := re_pos_and_eq_of_isTotallyPositiveB (isTotallyPositive_globalDim ℂ C)
  obtain ⟨γ₀, hγ₀⟩ := IsAlgClosed.exists_pow_nat_eq (higherCentralCharge θ 1) three_pos
  refine ⟨(key γ₀ hγ₀).1, Real.sqrt (globalDim ℂ C).re, Real.sqrt_pos.mpr hg, ?_, hξ,
    fun γ hγ => ⟨mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow three_pos (hγ ▸
      mem_algebraicClosure_iff.mp hξ)), ?_⟩⟩
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hg.le, ← hgeq, hR.globalDim_eq_premodularDim ℂ]
  · rw [(key γ hγ).2, dimensionSignature]
    have h3 : ∀ hγ : γ ∈ algebraicClosure ℚ ℂ,
        ((σ (σ (⟨γ, hγ⟩ ^ n)) : algebraicClosure ℚ ℂ) : ℂ) = σ' (σ' γ) ^ n := fun hγ => by
      rw [← hσ', ← hσ', ← map_zpow₀, ← map_zpow₀]
      rfl
    rw [h3, ← hσ']

end FurtherTheorems.HigherCentralCharges
