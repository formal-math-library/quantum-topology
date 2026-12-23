import Canon.Bridge.Proofs.HenningsSmall.TraceElement
import Canon.Bridge.Proofs.HenningsSmall.SmallIntegral
import Canon.Lemmas.Hopf.Ribbon
import Canon.Models.QuantumSl2.SmallGroupLike
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RibbonQuotient

/-!
# The left integral at the traces of the double braiding times `v⁻¹`

For the ribbon element `v = K⁻¹ u` of `u_q(sl₂)` one has `Δ(v⁻¹) = R₂₁ R (v⁻¹ ⊗ v⁻¹)`. A left
integral `λ` on `u_q(sl₂)` then takes at `(χ ⊗ id)(R₂₁ R) v⁻¹` the value `λ(v⁻¹) χ(v)`.
-/

noncomputable section

open UqSl2 TensorProduct

namespace HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [IsSmallRoot q ℓ]

/-- `Δ(v⁻¹) = R₂₁ R (v⁻¹ ⊗ v⁻¹)`. -/
theorem comul_inverse_ribbonV :
    Coalgebra.comul (R := k) (Ring.inverse (ribbonV q ℓ)) =
      TensorProduct.comm k _ _ (rMatrix q ℓ) * rMatrix q ℓ *
        (Ring.inverse (ribbonV q ℓ) ⊗ₜ[k] Ring.inverse (ribbonV q ℓ)) := by
  have hu : IsUnit (ribbonV q ℓ) := ribbonV_isUnit
  have e : Coalgebra.comul (R := k) (Ring.inverse (ribbonV q ℓ)) *
      (ribbonV q ℓ ⊗ₜ[k] ribbonV q ℓ) =
        TensorProduct.comm k _ _ (rMatrix q ℓ) * rMatrix q ℓ := by
    rw [← comul_ribbonV_mul, ← mul_assoc, ← Bialgebra.comul_mul, Ring.inverse_mul_cancel _ hu,
      Bialgebra.comul_one, one_mul]
  rw [← e, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Ring.mul_inverse_cancel _ hu,
    ← Algebra.TensorProduct.one_def, mul_one]

/-- The inverse of the ribbon element is central. -/
theorem commute_inverse_ribbonV (x : SmallU q ℓ) : Commute (Ring.inverse (ribbonV q ℓ)) x := by
  obtain ⟨u, hu⟩ := ribbonV_isUnit (q := q) (ℓ := ℓ)
  rw [← hu, Ring.inverse_unit]
  exact Commute.units_inv_left (hu ▸ ribbonV_commute x)

/-- A left integral at a contraction of the double braiding times `v⁻¹`. -/
theorem integral_lid_rTensor_mul_inverse_ribbonV {φ ψ : SmallU q ℓ →ₗ[k] k}
    (hψ : Hopf.IsLeftIntegralOn k ψ) :
    ψ (TensorProduct.lid k (SmallU q ℓ) (φ.rTensor (SmallU q ℓ)
        (TensorProduct.comm k _ _ (rMatrix q ℓ) * rMatrix q ℓ)) * Ring.inverse (ribbonV q ℓ)) =
      ψ (Ring.inverse (ribbonV q ℓ)) * φ (ribbonV q ℓ) := by
  set w := Ring.inverse (ribbonV q ℓ)
  have hcontr : ∀ M : SmallU q ℓ ⊗[k] SmallU q ℓ,
      ψ (TensorProduct.lid k (SmallU q ℓ) (φ.rTensor (SmallU q ℓ) M) * w) =
        φ (TensorProduct.rid k (SmallU q ℓ) (ψ.lTensor (SmallU q ℓ) (M * (1 ⊗ₜ[k] w)))) := by
    intro M
    induction M using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  have hright : ∀ N : SmallU q ℓ ⊗[k] SmallU q ℓ,
      TensorProduct.rid k (SmallU q ℓ) (ψ.lTensor (SmallU q ℓ) (N * (ribbonV q ℓ ⊗ₜ[k] 1))) =
        TensorProduct.rid k (SmallU q ℓ) (ψ.lTensor (SmallU q ℓ) N) * ribbonV q ℓ := by
    intro N
    induction N using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  have e : TensorProduct.comm k _ _ (rMatrix q ℓ) * rMatrix q ℓ * ((1 : SmallU q ℓ) ⊗ₜ[k] w) =
      Coalgebra.comul (R := k) w * (ribbonV q ℓ ⊗ₜ[k] 1) := by
    rw [comul_inverse_ribbonV, mul_assoc _ _ (ribbonV q ℓ ⊗ₜ[k] (1 : SmallU q ℓ)),
      Algebra.TensorProduct.tmul_mul_tmul, Ring.inverse_mul_cancel _ ribbonV_isUnit, mul_one]
  rw [hcontr, e, hright, hψ w, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

end HenningsSmall

end
