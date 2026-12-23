/-
Kashiwara's quantized coordinate ring of `SL₂` is the quantum coordinate ring `O_q(SL₂)`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Pairing
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.RingEquiv
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Uniqueness
import Canon.QuantumGroup.OqSL2.KashiwaraRing

/-!
# Kashiwara's quantized coordinate ring is `O_q(SL₂)`

Let `v` be the indeterminate of `ℚ(v)`. Kashiwara's quantized coordinate ring `A_v(sl₂)` is
isomorphic to `O_q(SL₂)` for `q = v⁻¹`: the generators `a`, `b`, `c`, `d` correspond to the matrix
coefficients of the two-dimensional module.

## Main definitions

* `linearForm`: the linear form on `QuantumGroup.QuantumSlTwo` under an element of `A_v(sl₂)`.

## Main results

* `exists_algEquiv_kashiwaraRing`: the isomorphism, in terms of linear forms.
* `IsPairing.eq_matrixCoefficient`: the images of the generators.
-/

open QuantumGroup QuantumSlTwo

open scoped TensorProduct

noncomputable section

namespace ComparisonTheorems.KashiwaraBasis

/-- The linear form on the quantum group under an element of Kashiwara's coordinate ring. -/
def linearForm : kashiwaraRing →ₗ[RatFunc ℚ]
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) :=
  kashiwaraSlTwo.ofAlgebra.toLinearMap.dualMap ∘ₗ toDual

/-- An element of Kashiwara's coordinate ring is determined by its linear form. -/
theorem linearForm_injective : Function.Injective linearForm := fun φ ψ h =>
  DFunLike.ext φ ψ fun x => LinearMap.congr_fun (f := linearForm φ) (g := linearForm ψ) h x

/-- The linear form of the matrix coefficient at a coordinate form and a vector of the standard
basis. -/
theorem linearForm_matrixCoefficient (n : ℕ) (k l : Fin n.succ) :
    linearForm (matrixCoefficient n (LinearMap.proj k ⊗ₜ Pi.single l 1)) = weylCoeff ⟨n, k, l⟩ :=
  LinearMap.ext fun x => congrFun (Matrix.mulVec_single_one (simpleRep n x) l) k

/-- **Kashiwara's quantized coordinate ring is `O_q(SL₂)`** for `q = v⁻¹`. -/
theorem exists_algEquiv_kashiwaraRing :
    ∃ Φ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ ≃ₐ[RatFunc ℚ] kashiwaraRing,
      IsPairing (comulHom (genericParameter ℚ)) (genericWeylRep 1)
        (linearForm ∘ₗ Φ.toLinearMap) := by
  obtain ⟨Θ, hΘ⟩ := exists_algHom_isPairing (k := RatFunc ℚ) (H := kashiwaraSlTwo)
    (D := comulHom (genericParameter ℚ)) (ρ := genericWeylRep 1) kashiwaraSlTwo.ofAlgebra
    (fun u => by
      have h : Algebra.TensorProduct.map kashiwaraSlTwo.ofAlgebra.toAlgHom
          kashiwaraSlTwo.ofAlgebra.toAlgHom = AlgHom.id _ _ := Algebra.TensorProduct.map_id
      rw [h]
      rfl) (fun u => rfl) (comulHom_E _) (comulHom_F _) (comulHom_K _)
    (by
      rw [weylRep_E]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.E_apply])
    (by
      rw [weylRep_F]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.F_apply])
    (by
      rw [weylRep_K]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.K])
  obtain ⟨e, he⟩ := exists_algEquiv_coeffSubalgebra kashiwaraSlTwo.ofAlgebra
    genericParameter_rat_zpow_eq_one hΘ (fun x y h => hΘ.injective (by simp [h])) integrableReps
    (fun M => isIntegrable_iff.trans (by
      simp only [Units.val_zpow_eq_zpow_val]
      rfl))
  have h : linearForm ∘ₗ e.toLinearMap = kashiwaraSlTwo.ofAlgebra.toLinearMap.dualMap ∘ₗ
      (WithConv.linearEquiv (RatFunc ℚ) (kashiwaraSlTwo →ₗ[RatFunc ℚ] RatFunc ℚ)).toLinearMap ∘ₗ
        Θ.toLinearMap := LinearMap.ext fun x => LinearMap.ext fun u =>
    congrArg (fun φ : WithConv (kashiwaraSlTwo →ₗ[RatFunc ℚ] RatFunc ℚ) =>
      φ (kashiwaraSlTwo.ofAlgebra u)) (he x)
  exact ⟨e, h ▸ hΘ⟩

/-- The generators `a`, `b`, `c`, `d` of `O_q(SL₂)` correspond to the matrix coefficients of the
two-dimensional module. -/
theorem IsPairing.eq_matrixCoefficient
    {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
      QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
    {Φ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ ≃ₐ[RatFunc ℚ] kashiwaraRing}
    (h : IsPairing D (genericWeylRep 1) (linearForm ∘ₗ Φ.toLinearMap)) :
    Φ OqSL2.a = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 0 1) ∧
      Φ OqSL2.b = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 1 1) ∧
      Φ OqSL2.c = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 0 1) ∧
      Φ OqSL2.d = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 1 1) := by
  have h1 {x : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹} {i j : Fin 2}
      (hx : ∀ u, (linearForm ∘ₗ Φ.toLinearMap) x u = genericWeylRep 1 u i j) :
      Φ x = matrixCoefficient 1 (LinearMap.proj i ⊗ₜ Pi.single j 1) :=
    linearForm_injective ((LinearMap.ext hx).trans (linearForm_matrixCoefficient 1 i j).symm)
  exact ⟨h1 h.apply_a, h1 h.apply_b, h1 h.apply_c, h1 h.apply_d⟩

end ComparisonTheorems.KashiwaraBasis
