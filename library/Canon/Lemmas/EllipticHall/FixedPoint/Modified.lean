/-
Modified Macdonald functions under `p_k ↦ 1 - u^k`, and the inversion of `t` in the principal
specialisation.
-/
import Canon.Lemmas.EllipticHall.FixedPoint.PrincipalValue
import Canon.Lemmas.SkeinStructure.EllipticHall.RayMap
import Canon.Lemmas.SymmetricFunction.PrincipalSpecialization

/-!
# Sums over the torus fixed points

With `Θ : p_k ↦ p_k / (1 - T^(-k))` the modified Macdonald function of `μ` is
`H_μ(Q, T) = T^(n(μ)) Θ(J_μ(Q, T⁻¹))`.  The map `p_k ↦ 1 - u^k` sends it to `∏ (1 - u Q^j T^i)`
over the boxes `(i, j)`, so it sends `∑ c_μ H_μ` to the sum of the exterior classes of the
tautological bundle at the fixed points with weights `c_μ`.

## Main results

* `EllipticHall.FixedPoint.apply_modifiedMacdonald`: the value of one modified function.
* `EllipticHall.FixedPoint.apply_sum_modifiedMacdonald`: the sum over fixed points.
* `EllipticHall.FixedPoint.principalSpecialization_inv`: the specialisations at `t` and `t⁻¹`.
-/

noncomputable section

namespace EllipticHall.FixedPoint

open SymmetricFunction DAHA.TypeA SkeinStructure SkeinStructure.Deformation

variable {K : Type*} [Field K]

/-- On a homogeneous function, scaling the value of each `h_k` by `c^k` scales by `c^D`. -/
theorem aeval_scale_of_isWeightedHomogeneous {R : Type*} [CommRing R] [Algebra K R] (c : R)
    (x : ℕ → R) {f : MvPolynomial ℕ K} {D : ℕ}
    (hf : MvPolynomial.IsWeightedHomogeneous partWeight f D) :
    MvPolynomial.aeval (fun m => c ^ (m + 1) * x m) f = c ^ D * MvPolynomial.aeval x f := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq,
    MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mul_left_comm]
  congr 1
  rw [← hf (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun m _ => by
    rw [mul_pow, ← pow_mul, partWeight, smul_eq_mul, mul_comm (m + 1)]

/-- **Inverting `t` in the principal specialisation**: on degree `D` the value at `t⁻¹`, `u` is
`(u t)^D` times that at `t`, `u⁻¹`, in every field over the coefficients. -/
theorem principalSpecialization_inv {L : Type*} [Field L] [Algebra K L] {t : K} {u : L}
    (ht0 : t ≠ 0) (hu : u ≠ 0) (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) {f : MvPolynomial ℕ K} {D : ℕ}
    (hf : MvPolynomial.IsWeightedHomogeneous partWeight f D) :
    principalSpecialization t⁻¹ u f =
      (u * algebraMap K L t) ^ D * principalSpecialization t u⁻¹ f := by
  rw [principalSpecialization, principalSpecialization,
    ← aeval_scale_of_isWeightedHomogeneous (u * algebraMap K L t) _ hf]
  refine congrArg (fun F : MvPolynomial ℕ K →ₐ[K] L => F f) (congrArg MvPolynomial.aeval ?_)
  funext m
  rw [show (u * algebraMap K L t) ^ (m + 1) = ∏ _i ∈ Finset.range (m + 1), u * algebraMap K L t by
    rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : algebraMap K L t ^ (i + 1) - 1 ≠ 0 := sub_ne_zero.2 (by
    rw [← map_pow, ← map_one (algebraMap K L), (algebraMap K L).injective.ne_iff]; exact ht i)
  have h2 : 1 - algebraMap K L t ^ (i + 1) ≠ 0 := fun h => h1 (by rw [← neg_sub, h, neg_zero])
  have hT : algebraMap K L t ≠ 0 := (map_ne_zero _).2 ht0
  have hti := pow_ne_zero i hT
  simp only [map_inv₀, map_sub, map_one, map_pow, inv_pow]
  rw [pow_succ] at h1 h2 ⊢
  field_simp
  ring

variable [CharZero K] {R : Type*} [CommRing R] [Algebra K R]

/-- The composite of `p_k ↦ p_k / (1 - T^(-k))` and `p_k ↦ 1 - u^k` is the principal
specialisation at `T⁻¹` and `u`. -/
theorem comp_eq_principalSpecialization {T : K} (hT : ∀ k : ℕ, T⁻¹ ^ (k + 1) ≠ 1) (u : R)
    (σ : MvPolynomial ℕ K →ₐ[K] R) (hσ : ∀ k, 0 < k → σ (powerSum K k) = 1 - u ^ k)
    (Θ : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K)
    (hΘ : ∀ k, 0 < k → Θ (powerSum K k) = (1 - T⁻¹ ^ k)⁻¹ • powerSum K k) :
    σ.comp Θ = principalSpecialization T⁻¹ u := by
  refine algHom_ext_powerSum fun k hk => ?_
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [AlgHom.comp_apply, hΘ _ hk, map_smul, hσ _ hk,
    ← SymmetricFunction.principalSpecialization_powerSum hT u k, Algebra.smul_def, mul_left_comm,
    ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 (hT k).symm), map_one, mul_one]

/-- **The value of a modified Macdonald function**: for `Q = r²`, `T⁻¹ = v²` the map
`p_k ↦ 1 - u^k` sends `T^(n(μ)) Θ(J_μ(Q, T⁻¹))` to `∏ (1 - u Q^j T^i)` over the boxes `(i, j)`. -/
theorem apply_modifiedMacdonald {r v : Kˣ} (hgen : IndependentParameters (r ^ 2) v) {Q T : K}
    (hQ : Q = (r : K) ^ 2) (hT : T⁻¹ = (v : K) ^ 2) {μ : YoungDiagram} {P : MvPolynomial ℕ K}
    (hP : IsMacdonaldFunction Q T⁻¹ μ P) (u : R) (σ : MvPolynomial ℕ K →ₐ[K] R)
    (hσ : ∀ k, 0 < k → σ (powerSum K k) = 1 - u ^ k)
    (Θ : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K)
    (hΘ : ∀ k, 0 < k → Θ (powerSum K k) = (1 - T⁻¹ ^ k)⁻¹ • powerSum K k) :
    σ (T ^ (∑ b ∈ μ.cells, b.1) • Θ ((∏ b ∈ μ.cells,
        (1 - Q ^ (μ.rowLen b.1 - b.2 - 1) * T⁻¹ ^ (μ.colLen b.2 - b.1))) • P)) =
      ∏ b ∈ μ.cells, (1 - u * algebraMap K R (Q ^ b.2 * T ^ b.1)) := by
  have hT0 : T ≠ 0 := fun h => by
    rw [h, inv_zero] at hT
    exact pow_ne_zero 2 v.ne_zero hT.symm
  have hne : (∏ b ∈ μ.cells,
      (1 - Q ^ (μ.rowLen b.1 - b.2 - 1) * T⁻¹ ^ (μ.colLen b.2 - b.1))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun b hb => sub_ne_zero.2 fun h => ?_
    have hb' : b.1 < μ.colLen b.2 :=
      YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hb)
    have h' := hgen.eq_zero (a := ((μ.rowLen b.1 - b.2 - 1 : ℕ) : ℤ))
      (b := ((2 * (μ.colLen b.2 - b.1) : ℕ) : ℤ)) (Units.ext (by
        rw [Units.val_one, Units.val_mul, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
          Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_mul (v : K), ← hQ, ← hT]
        exact h.symm))
    omega
  have hpow : ∀ k : ℕ, T⁻¹ ^ (k + 1) ≠ 1 := pow_ne_one_of_isMacdonaldFunction hP
  have hval : σ (Θ P) = algebraMap K R (∏ b ∈ μ.cells,
      (1 - Q ^ (μ.rowLen b.1 - b.2 - 1) * T⁻¹ ^ (μ.colLen b.2 - b.1)))⁻¹ *
        ∏ b ∈ μ.cells, (algebraMap K R (T⁻¹ ^ b.1) - algebraMap K R (Q ^ b.2) * u) := by
    rw [← AlgHom.comp_apply, comp_eq_principalSpecialization hpow u σ hσ Θ hΘ,
      principalSpecialization_eq_aeval]
    rw [hQ, hT] at hP
    rw [hQ, hT, principalSpecialization_macdonald hgen hP]
    simp
  rw [map_smul, map_smul, map_smul, hval, smul_smul, Algebra.smul_def, ← mul_assoc, ← map_mul,
    mul_assoc, mul_inv_cancel₀ hne, mul_one, ← Finset.prod_pow_eq_pow_sum, map_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [mul_sub, ← map_mul, ← mul_pow, mul_inv_cancel₀ hT0, one_pow, map_one, map_mul]
  ring

/-- **The sum over fixed points**: `p_k ↦ 1 - u^k` sends a combination of modified Macdonald
functions to the same combination of the products `∏ (1 - u Q^j T^i)`. -/
theorem apply_sum_modifiedMacdonald {r v : Kˣ} (hgen : IndependentParameters (r ^ 2) v) {Q T : K}
    (hQ : Q = (r : K) ^ 2) (hT : T⁻¹ = (v : K) ^ 2) {P : YoungDiagram → MvPolynomial ℕ K}
    (hP : ∀ μ, IsMacdonaldFunction Q T⁻¹ μ (P μ)) (u : R) (σ : MvPolynomial ℕ K →ₐ[K] R)
    (hσ : ∀ k, 0 < k → σ (powerSum K k) = 1 - u ^ k)
    (Θ : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K)
    (hΘ : ∀ k, 0 < k → Θ (powerSum K k) = (1 - T⁻¹ ^ k)⁻¹ • powerSum K k)
    (s : Finset YoungDiagram) (c : YoungDiagram → K) :
    σ (∑ μ ∈ s, c μ • T ^ (∑ b ∈ μ.cells, b.1) • Θ ((∏ b ∈ μ.cells,
        (1 - Q ^ (μ.rowLen b.1 - b.2 - 1) * T⁻¹ ^ (μ.colLen b.2 - b.1))) • P μ)) =
      ∑ μ ∈ s, algebraMap K R (c μ) *
        ∏ b ∈ μ.cells, (1 - u * algebraMap K R (Q ^ b.2 * T ^ b.1)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, apply_modifiedMacdonald hgen hQ hT (hP μ) u σ hσ Θ hΘ, Algebra.smul_def]

end EllipticHall.FixedPoint

end
