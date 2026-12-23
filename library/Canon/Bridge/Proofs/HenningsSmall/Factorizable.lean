/-
The small quantum group of sl₂ is factorizable and has a left integral.
-/
import Canon.Models.QuantumSl2.SmallWeightBasis
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.TwistForm
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RMatrix

/-!
# `u_ζ(sl₂)` is factorizable

Write `π_h` for the weight idempotents and `c_n` for the coefficients of `Θ_ζ`.  As
`D = ∑_i K^i ⊗ π_(-2i)`, the monodromy is

`R₂₁ R = ∑_(n, m, i) c_n c_m E^n K^i F^m K^(i + m) ⊗ F^n π_(-2i) E^m`,

whose second legs form the weight basis and whose first legs span the algebra.

## Main results

* `QuantumGroup.SmallSlTwo.isFactorizable`
* `QuantumGroup.SmallSlTwo.exists_isLeftIntegralOn`
-/

noncomputable section

open TensorProduct HenningsSmall

namespace QuantumGroup.SmallSlTwo

attribute [local instance] isSmallRoot

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ) [hodd : Fact (Odd ℓ)]
  [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- An odd number is not zero. -/
theorem neZero_order : NeZero ℓ := ⟨(order_pos ℓ).ne'⟩

attribute [local instance] neZero_order

/-- The weight idempotent `π_h` of `u_ζ(sl₂)`. -/
def weightProj (h : ZMod ℓ) : SmallSlTwo ζ ℓ := (algEquivQuotient ζ ℓ).symm (weightIdem ζ h)

/-- The weight idempotent is the finite Fourier transform of the powers of `K`. -/
theorem weightProj_eq (h : ZMod ℓ) :
    weightProj ζ ℓ h = (ℓ : k)⁻¹ • ∑ b : ZMod ℓ, rootExp ζ (-(b * h)) • K ζ ℓ ^ b.val := by
  refine (algEquivQuotient ζ ℓ).injective ?_
  rw [weightProj, AlgEquiv.apply_symm_apply, weightIdem]
  simp only [map_smul, map_sum, map_pow, algEquivQuotient_K]

omit hodd hζ in
/-- A power of `K` depends on the exponent modulo `ℓ` only. -/
theorem K_pow_val (n : ℕ) : K ζ ℓ ^ n = K ζ ℓ ^ (n : ZMod ℓ).val := by
  rw [ZMod.val_natCast]
  exact pow_eq_pow_mod n (K_pow ζ ℓ)

/-- The Cartan part of `R_ζ` is `∑_i K^i ⊗ π_(-2i)`. -/
theorem cartanPart_eq :
    (ℓ : k)⁻¹ • ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range ℓ,
        (ζ : k) ^ (2 * i * j) • ((K ζ ℓ ^ i) ⊗ₜ[k] (K ζ ℓ ^ j)) =
      ∑ i : ZMod ℓ, (K ζ ℓ ^ i.val) ⊗ₜ[k] weightProj ζ ℓ (-2 * i) := by
  simp only [weightProj_eq, tmul_smul, tmul_sum, ← Finset.smul_sum]
  congr 1
  have hbij : ∀ {M : Type _} [AddCommMonoid M] (g : ℕ → M),
      ∑ i ∈ Finset.range ℓ, g i = ∑ i : ZMod ℓ, g i.val := fun g =>
    Finset.sum_nbij' (fun i => (i : ZMod ℓ)) ZMod.val (by simp)
      (fun i _ => Finset.mem_range.2 (ZMod.val_lt i))
      (fun i hi => ZMod.val_natCast_of_lt (Finset.mem_range.1 hi))
      (fun i _ => ZMod.natCast_zmod_val i)
      (fun i hi => by rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)])
  rw [hbij]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbij]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← rootExp_natCast hζ.out.pow_eq_one]
  congr 1
  push_cast [ZMod.natCast_zmod_val]
  ring

/-- The coefficient `c_m` of `Θ_ζ`. -/
def thetaCoeff (m : ℕ) : k :=
  ((ζ : k)⁻¹ - ζ) ^ m / ((ζ : k) ^ (m * (m - 1) / 2) * QuantumGroup.qFactorial ζ m)

/-- The coefficients of `Θ_ζ` do not vanish below `ℓ`. -/
theorem thetaCoeff_ne_zero {m : ℕ} (hm : m < ℓ) : thetaCoeff ζ m ≠ 0 := by
  rw [thetaCoeff, thetaCoeff_eq, UqSl2.rCoeff]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ ?_))
    (div_ne_zero ?_ (UqSl2.Gaussian.qFact_ne_zero
      (UqSl2.SmallR.qm_isPrimitiveRoot (q := ζ) (ℓ := ℓ)) hm))
  · exact Units.ne_zero _
  · rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp
    · refine pow_ne_zero _ ?_
      obtain ⟨r, hr⟩ := hodd.out
      exact rootExp_sub_inv_ne_zero hζ.out (by omega)

/-- The monodromy of `R_ζ`. -/
theorem comm_rMatrix_mul_rMatrix :
    TensorProduct.comm k (SmallSlTwo ζ ℓ) (SmallSlTwo ζ ℓ) (rMatrix ζ ℓ) * rMatrix ζ ℓ =
      ∑ n ∈ Finset.range ℓ, ∑ m ∈ Finset.range ℓ, ∑ i : ZMod ℓ,
        (thetaCoeff ζ n * thetaCoeff ζ m) •
          ((E ζ ℓ ^ n * K ζ ℓ ^ i.val * F ζ ℓ ^ m * K ζ ℓ ^ (i + m).val) ⊗ₜ[k]
            (F ζ ℓ ^ n * weightProj ζ ℓ (-2 * i) * E ζ ℓ ^ m)) := by
  have hzero : ∀ (m : ℕ) (i j : ZMod ℓ),
      weightProj ζ ℓ (-2 * i) * E ζ ℓ ^ m * weightProj ζ ℓ (-2 * j) =
        if j = i + m then weightProj ζ ℓ (-2 * i) * E ζ ℓ ^ m else 0 := by
    intro m i j
    refine (algEquivQuotient ζ ℓ).injective ?_
    simp only [apply_ite (algEquivQuotient ζ ℓ), map_mul, map_pow, map_zero, weightProj,
      AlgEquiv.apply_symm_apply, algEquivQuotient_E]
    rw [mul_assoc, E_pow_mul_weightIdem hζ.out.pow_eq_one, ← mul_assoc,
      weightIdem_mul_weightIdem hζ.out]
    have hiff : (-2 : ZMod ℓ) * i = -2 * j + 2 * (m : ZMod ℓ) ↔ j = i + m := by
      constructor
      · intro h
        exact (isUnit_two hodd.out).mul_left_cancel (by linear_combination h)
      · rintro rfl; ring
    by_cases h : j = i + m
    · rw [if_pos h, if_pos (hiff.2 h), ← hiff.2 h]
    · rw [if_neg h, if_neg (mt hiff.1 h), zero_mul]
  have hD : (ℓ : k)⁻¹ • ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range ℓ,
        (ζ : k) ^ (2 * i * j) • ((K ζ ℓ ^ j) ⊗ₜ[k] (K ζ ℓ ^ i)) =
      ∑ i : ZMod ℓ, (K ζ ℓ ^ i.val) ⊗ₜ[k] weightProj ζ ℓ (-2 * i) := by
    rw [← cartanPart_eq, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_right_comm]
  rw [rMatrix, Hopf.comm_mul]
  simp only [map_sum, map_smul, TensorProduct.comm_tmul]
  rw [hD, cartanPart_eq]
  simp only [← thetaCoeff.eq_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum, smul_smul, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single (i + (m : ZMod ℓ)) (fun j _ hj => by
    rw [← mul_assoc (weightProj ζ ℓ (-2 * i)), hzero, if_neg hj, mul_zero, tmul_zero,
      smul_zero]) (by simp),
    ← mul_assoc (weightProj ζ ℓ (-2 * i)) (E ζ ℓ ^ m), hzero, if_pos rfl, mul_comm (thetaCoeff ζ m)]

/-- The swap of `E` and `F`. -/
def swapHom : SmallSlTwo ζ ℓ →ₐ[k] SmallSlTwo ζ ℓ :=
  lift (F ζ ℓ) (E ζ ℓ) (K ζ ℓ ^ (ℓ - 1))
    (by rw [← pow_mul, mul_comm, pow_mul, K_pow, one_pow]) (F_pow ζ ℓ) (E_pow ζ ℓ)
    (Kinv_mul_F ζ ℓ) (Kinv_mul_E ζ ℓ)
    (by rw [K_pow_sub_one_pow, ← neg_sub, E_mul_F_sub, ← smul_neg, neg_sub])

/-- The monomials `E^n F^m K^b` span `u_ζ(sl₂)`. -/
theorem span_E_F_K : Submodule.span k (Set.range fun σ : Fin ℓ × Fin ℓ × ZMod ℓ =>
    E ζ ℓ ^ (σ.1 : ℕ) * F ζ ℓ ^ (σ.2.1 : ℕ) * K ζ ℓ ^ σ.2.2.val) = ⊤ := by
  have hsurj : Function.Surjective (swapHom ζ ℓ) := fun x => ⟨swapHom ζ ℓ x, by
    refine DFunLike.congr_fun (show (swapHom ζ ℓ).comp (swapHom ζ ℓ) = AlgHom.id k _ from
      algHom_ext ζ ℓ ?_ ?_ ?_) x <;> simp [swapHom, K_pow_sub_one_pow]⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := hsurj x
  obtain ⟨z, rfl⟩ := (algEquivQuotient ζ ℓ).symm.surjective y
  rw [← (UqSl2.smallPbwBasis ζ ℓ).sum_repr z]
  simp only [map_sum, map_smul]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
  obtain ⟨a, b, c⟩ := σ
  rw [UqSl2.smallPbwBasis_apply]
  simp only [map_mul, map_pow, algEquivQuotient, AlgEquiv.ofAlgHom_symm, AlgEquiv.ofAlgHom_apply,
    ofQuotient_gen, quotientGen, swapHom, lift_E, lift_F, lift_K]
  rw [← pow_mul, K_pow_val ζ ℓ ((ℓ - 1) * b.val)]
  set d : ZMod ℓ := (((ℓ - 1) * b.val : ℕ) : ZMod ℓ)
  rw [mul_assoc, QOscillator.mul_pow_of_mul_eq_smul (K_pow_mul_F ζ ℓ d.val) (c : ℕ),
    mul_smul_comm, ← mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, c, d), rfl⟩)

/-- **`u_ζ(sl₂)` is factorizable** for `R_ζ`. -/
theorem isFactorizable : Hopf.IsFactorizable k (rMatrix ζ ℓ) := by
  have := module_finite ζ ℓ
  refine ⟨isUniversalRMatrix ζ ℓ, ?_⟩
  let φ : Module.Dual k (SmallSlTwo ζ ℓ) →ₗ[k] SmallSlTwo ζ ℓ :=
    { toFun := fun f => TensorProduct.rid k _ (f.lTensor _
        (TensorProduct.comm k _ _ (rMatrix ζ ℓ) * rMatrix ζ ℓ))
      map_add' := fun f g => by simp [LinearMap.lTensor_add]
      map_smul' := fun c f => by simp [LinearMap.lTensor_smul] }
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← span_E_F_K ζ ℓ, Submodule.span_le]
    rintro _ ⟨⟨n, m, b⟩, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i : ZMod ℓ, b = i + (i + (m : ℕ)) := by
      obtain ⟨u, hu⟩ := isUnit_two hodd.out
      refine ⟨(↑u⁻¹ : ZMod ℓ) * (b - (m : ℕ)), ?_⟩
      linear_combination (-(b - ((m : ℕ) : ZMod ℓ))) * u.mul_inv +
        ((↑u⁻¹ : ZMod ℓ) * (b - ((m : ℕ) : ZMod ℓ))) * hu
    let f : Module.Dual k (SmallSlTwo ζ ℓ) :=
      weightCoeff hζ.out (n : ℕ) (-2 * i) (m : ℕ) ∘ₗ (algEquivQuotient ζ ℓ).toLinearMap
    have hf : φ f = (thetaCoeff ζ n * thetaCoeff ζ m) •
        (E ζ ℓ ^ (n : ℕ) * K ζ ℓ ^ i.val * F ζ ℓ ^ (m : ℕ) * K ζ ℓ ^ (i + (m : ℕ)).val) := by
      show TensorProduct.rid k _ (f.lTensor _ _) = _
      rw [comm_rMatrix_mul_rMatrix]
      simp only [map_sum, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      have hfv : ∀ (n' m' : ℕ) (i' : ZMod ℓ),
          f (F ζ ℓ ^ n' * weightProj ζ ℓ (-2 * i') * E ζ ℓ ^ m') =
            if n' = n ∧ i' = i ∧ m' = m then 1 else 0 := fun n' m' i' => by
        simp only [f, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, map_pow,
          algEquivQuotient_F, algEquivQuotient_E, weightProj, AlgEquiv.apply_symm_apply]
        refine (weightCoeff_weightMon hζ.out n.isLt m.isLt _ _).trans ?_
        simp only [neg_mul, neg_inj, (isUnit_two hodd.out).mul_right_inj]
      simp only [hfv, ite_smul, one_smul, zero_smul, smul_ite, smul_zero]
      rw [Finset.sum_eq_single (n : ℕ) (fun x _ hx => by simp [hx]) (by simp),
        Finset.sum_eq_single (m : ℕ) (fun x _ hx => by simp [hx]) (by simp),
        Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (by simp)]
      simp
    have hp : (((ζ : k) ^ 2)⁻¹) ^ i.val ≠ 0 := pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ ζ.ne_zero))
    have hswap : ∃ c : k, c ≠ 0 ∧ E ζ ℓ ^ (n : ℕ) * K ζ ℓ ^ i.val * F ζ ℓ ^ (m : ℕ) *
        K ζ ℓ ^ (i + (m : ℕ)).val =
          c • (E ζ ℓ ^ (n : ℕ) * F ζ ℓ ^ (m : ℕ) * K ζ ℓ ^ (i + (i + (m : ℕ))).val) := by
      refine ⟨_, pow_ne_zero (m : ℕ) hp, ?_⟩
      rw [mul_assoc (E ζ ℓ ^ (n : ℕ)) (K ζ ℓ ^ i.val),
        QOscillator.mul_pow_of_mul_eq_smul (K_pow_mul_F ζ ℓ i.val) (m : ℕ)]
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, ← pow_add]
      rw [K_pow_val ζ ℓ (i.val + _)]
      push_cast [ZMod.natCast_zmod_val]
      rfl
    obtain ⟨c, hc, hswap⟩ := hswap
    rw [hswap, smul_smul] at hf
    refine ⟨((thetaCoeff ζ n * thetaCoeff ζ m) * c)⁻¹ • f, ?_⟩
    rw [map_smul, hf, smul_smul, inv_mul_cancel₀, one_smul]
    exact mul_ne_zero (mul_ne_zero (thetaCoeff_ne_zero ζ ℓ n.isLt)
      (thetaCoeff_ne_zero ζ ℓ m.isLt)) hc
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq).2 hsurj, hsurj⟩

/-- `u_ζ(sl₂)` has a non-zero left integral on it. -/
theorem exists_isLeftIntegralOn :
    ∃ lam : SmallSlTwo ζ ℓ →ₗ[k] k, Hopf.IsLeftIntegralOn k lam ∧ lam ≠ 0 := by
  have := module_finite ζ ℓ
  obtain ⟨lam, h0, h⟩ := Hopf.exists_isLeftIntegralOn_ne_zero k (SmallSlTwo ζ ℓ)
  exact ⟨lam, h, h0⟩

/-- A left integral on `u_ζ(sl₂)` is invariant under the adjoint action. -/
theorem isAdInvariant_of_isLeftIntegralOn {lam : SmallSlTwo ζ ℓ →ₗ[k] k}
    (h : Hopf.IsLeftIntegralOn k lam) : Hopf.IsAdInvariant k lam := by
  have := module_finite ζ ℓ
  exact (isRibbonElement ζ ℓ).isAdInvariant_of_isLeftIntegralOn (isFactorizable ζ ℓ) h

end QuantumGroup.SmallSlTwo

end
