/-
Products of integral linear forms on the quantum group of `sl₂`.
-/
import Canon.QuantumGroup.QuantumSlTwo.UpperGlobalBasis
import Canon.Lemmas.QuantumGroup.IntegralFormHopf

/-!
# Products of integral linear forms on `U_q(sl₂)`

Let `U` be the quantum group of `sl₂` over `ℚ(q)`, let `U_Z` be its integral form over
`A = ℤ[q, q⁻¹]`, and let `D : U → U ⊗ U` be an algebra map with Kashiwara's values

`D E = E ⊗ K⁻¹ + 1 ⊗ E`, `D F = F ⊗ 1 + K ⊗ F`, `D K = K ⊗ K`.

On the divided powers it takes the values

* `D E^(n) = ∑ s, q ^ (s (n - s)) E^(s) ⊗ K^(-s) E^(n - s)`,
* `D F^(n) = ∑ s, q ^ (-s (n - s)) F^(s) K^(n - s) ⊗ F^(n - s)`.

Hence `D` maps `U_Z` into the image of `U_Z ⊗ U_Z`, and the product dual to `D` of two linear forms
with values in `A` on `U_Z` has values in `A` on `U_Z`.

## Main results

* `ComparisonTheorems.KashiwaraBasis.comul_dividedPower_E`, `comul_dividedPower_F`: the values of `D` on
  the divided powers.
* `ComparisonTheorems.KashiwaraBasis.comul_mem_range_tensorVal`: `D` maps `U_Z` into the image of
  `U_Z ⊗ U_Z`.
* `ComparisonTheorems.KashiwaraBasis.mul_apply_mem_laurentSubalgebra`: the product of two integral forms
  is integral.
-/

noncomputable section

open QuantumGroup QuantumSlTwo

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

section Values

variable {k : Type*} [Field k] {q : kˣ}
  {D : QuantumSlTwo q →ₐ[k] QuantumSlTwo q ⊗[k] QuantumSlTwo q}

/-- `E K⁻¹ = q² K⁻¹ E`. -/
theorem E_mul_Kinv : E q * Kinv q = (q : k) ^ 2 • (Kinv q * E q) := by
  have h := congrArg (Kinv q * ·) (K_mul_E_mul_Kinv q)
  simpa only [← mul_assoc, Kinv_mul_K, one_mul, mul_smul_comm] using h

/-- `D K⁻¹ = K⁻¹ ⊗ K⁻¹`, for an algebra map `D` with `D K = K ⊗ K`. -/
theorem comul_Kinv_of_comul_K (hK : D (K q) = K q ⊗ₜ K q) :
    D (Kinv q) = Kinv q ⊗ₜ Kinv q := by
  have h1 : D (Kinv q) * (K q ⊗ₜ K q) = 1 := by rw [← hK, ← map_mul, Kinv_mul_K, map_one]
  have h2 : (K q ⊗ₜ[k] K q) * (Kinv q ⊗ₜ Kinv q) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, K_mul_Kinv, Algebra.TensorProduct.one_def]
  exact left_inv_eq_right_inv h1 h2

/-- The value of Kashiwara's coproduct on a divided power of `E`:
`D E^(n) = ∑ s, q ^ (s (n - s)) E^(s) ⊗ K^(-s) E^(n - s)`. -/
theorem comul_dividedPower_E (hE : D (E q) = E q ⊗ₜ Kinv q + 1 ⊗ₜ E q) {n : ℕ}
    (hn : qFactorial q n ≠ 0) :
    D (dividedPowerB q (E q) n) = ∑ s ∈ Finset.range (n + 1), ((q : k) ^ (s * (n - s))) •
      (dividedPowerB q (E q) s ⊗ₜ[k] (Kinv q ^ s * dividedPowerB q (E q) (n - s))) := by
  have h : ((1 : QuantumSlTwo q) ⊗ₜ[k] E q) * (E q ⊗ₜ[k] Kinv q) =
      ((q : k) ^ 2) • ((E q ⊗ₜ[k] Kinv q) * ((1 : QuantumSlTwo q) ⊗ₜ[k] E q)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      E_mul_Kinv, TensorProduct.tmul_smul]
  rw [map_dividedPower, hE, dividedPower_eq_inv_smul, inv_qFactorial_smul_add_pow_of_qcomm q h n hn]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
    TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, ← dividedPower_eq_inv_smul, ← dividedPower_eq_inv_smul]

/-- The value of Kashiwara's coproduct on a divided power of `F`:
`D F^(n) = ∑ s, q ^ (-s (n - s)) F^(s) K^(n - s) ⊗ F^(n - s)`. -/
theorem comul_dividedPower_F (hF : D (F q) = F q ⊗ₜ 1 + K q ⊗ₜ F q) {n : ℕ}
    (hn : qFactorial q n ≠ 0) :
    D (dividedPowerB q (F q) n) =
      ∑ s ∈ Finset.range (n + 1), (((q⁻¹ : kˣ) : k) ^ (s * (n - s))) •
        ((dividedPowerB q (F q) s * K q ^ (n - s)) ⊗ₜ[k] dividedPowerB q (F q) (n - s)) := by
  have h : (K q ⊗ₜ[k] F q) * (F q ⊗ₜ[k] (1 : QuantumSlTwo q)) =
      (((q⁻¹ : kˣ) : k) ^ 2) • ((F q ⊗ₜ[k] (1 : QuantumSlTwo q)) * (K q ⊗ₜ[k] F q)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      K_mul_F, ← TensorProduct.smul_tmul', zpow_neg, zpow_ofNat, Units.val_inv_eq_inv_val, inv_pow]
  rw [map_dividedPower, hF, ← dividedPower_inv, dividedPower_eq_inv_smul,
    inv_qFactorial_smul_add_pow_of_qcomm q⁻¹ h n (by rwa [qFactorial_inv])]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
    TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, ← dividedPower_eq_inv_smul, ← dividedPower_eq_inv_smul, dividedPower_inv,
    dividedPower_inv]

end Values

section Integral

/-- The divided powers of `E` lie in the integral form. -/
theorem dividedPower_E_mem_integralForm (n : ℕ) :
    dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) n ∈ integralForm :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨n, rfl⟩))

/-- The divided powers of `F` lie in the integral form. -/
theorem dividedPower_F_mem_integralForm (n : ℕ) :
    dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) n ∈ integralForm :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨n, rfl⟩))

/-- The element `K` lies in the integral form. -/
theorem K_mem_integralForm : K (genericParameter ℚ) ∈ integralForm :=
  Algebra.subset_adjoin (Or.inr (Or.inl rfl))

/-- The element `K⁻¹` lies in the integral form. -/
theorem Kinv_mem_integralForm : Kinv (genericParameter ℚ) ∈ integralForm :=
  Algebra.subset_adjoin (Or.inr (Or.inr rfl))

/-- A power of the indeterminate of `ℚ(q)` comes from `ℤ[q, q⁻¹]`. -/
theorem genericParameter_pow_mem_range (n : ℕ) :
    ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ n ∈
      (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)).range :=
  ⟨⟨_, pow_mem genericParameter_mem_laurentSubalgebra n⟩, rfl⟩

/-- A power of the inverse of the indeterminate of `ℚ(q)` comes from `ℤ[q, q⁻¹]`. -/
theorem genericParameter_inv_pow_mem_range (n : ℕ) :
    (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ n ∈
      (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)).range :=
  ⟨⟨_, pow_mem genericParameter_inv_mem_laurentSubalgebra n⟩, rfl⟩

variable {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
    QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
  (hE : D (E _) = E _ ⊗ₜ Kinv _ + 1 ⊗ₜ E _) (hF : D (F _) = F _ ⊗ₜ 1 + K _ ⊗ₜ F _)
  (hK : D (K _) = K _ ⊗ₜ K _)

include hE hF hK in
/-- **Kashiwara's coproduct preserves the integral form**: it maps `U_Z` into the image of
`U_Z ⊗ U_Z`. -/
theorem comul_mem_range_tensorVal {x : QuantumSlTwo (genericParameter ℚ)} (hx : x ∈ integralForm) :
    D x ∈ (integralForm.tensorVal (K := RatFunc ℚ)).range := by
  have hn (n : ℕ) : qFactorial (genericParameter ℚ) n ≠ 0 :=
    qFactorial_ne_zero _ genericParameter_rat_zpow_eq_one n
  have h : ∀ y ∈ lusztigGenerators, D y ∈ (integralForm.tensorVal (K := RatFunc ℚ)).range := by
    rintro y ((⟨n, rfl⟩ | ⟨n, rfl⟩) | (rfl | rfl))
    · rw [comul_dividedPower_E hE (hn n)]
      refine Subalgebra.sum_mem _ fun s _ => Uq.smul_mem_of_mem_range _
        (genericParameter_pow_mem_range _) (Subalgebra.tmul_mem_range_tensorVal _ ?_ ?_)
      · exact dividedPower_E_mem_integralForm s
      · exact mul_mem (pow_mem Kinv_mem_integralForm s) (dividedPower_E_mem_integralForm _)
    · rw [comul_dividedPower_F hF (hn n)]
      refine Subalgebra.sum_mem _ fun s _ => Uq.smul_mem_of_mem_range _
        (genericParameter_inv_pow_mem_range _) (Subalgebra.tmul_mem_range_tensorVal _ ?_ ?_)
      · exact mul_mem (dividedPower_F_mem_integralForm s) (pow_mem K_mem_integralForm _)
      · exact dividedPower_F_mem_integralForm _
    · rw [hK]
      exact Subalgebra.tmul_mem_range_tensorVal _ K_mem_integralForm K_mem_integralForm
    · rw [comul_Kinv_of_comul_K hK]
      exact Subalgebra.tmul_mem_range_tensorVal _ Kinv_mem_integralForm Kinv_mem_integralForm
  have hle : integralForm ≤ (integralForm.tensorVal (K := RatFunc ℚ)).range.comap
      (D.restrictScalars (laurentSubalgebra ℤ ℚ)) := Algebra.adjoin_le h
  exact hle hx

include hE hF hK in
/-- **The product of integral forms is integral**: if two linear forms on `U` take values in
`ℤ[q, q⁻¹]` on `U_Z`, so does their product dual to Kashiwara's coproduct. -/
theorem mul_apply_mem_laurentSubalgebra
    {φ ψ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}
    (hφ : ∀ x ∈ integralForm, φ x ∈ laurentSubalgebra ℤ ℚ)
    (hψ : ∀ x ∈ integralForm, ψ x ∈ laurentSubalgebra ℤ ℚ)
    {x : QuantumSlTwo (genericParameter ℚ)} (hx : x ∈ integralForm) :
    LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) (TensorProduct.map φ ψ (D x)) ∈
      laurentSubalgebra ℤ ℚ := by
  obtain ⟨t, ht⟩ := comul_mem_range_tensorVal hE hF hK hx
  change integralForm.tensorVal (K := RatFunc ℚ) t = D x at ht
  rw [← ht]
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mem]
  | tmul a b =>
    rw [Subalgebra.tensorVal_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
    exact mul_mem (hφ _ a.2) (hψ _ b.2)
  | add a b ha hb => simpa only [map_add] using add_mem ha hb

end Integral

end ComparisonTheorems.KashiwaraBasis
