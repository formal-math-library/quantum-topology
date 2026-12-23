/-
The Peter–Weyl theorem for Kashiwara's quantized coordinate ring of `SL₂`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.CoefficientBasis
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.KashiwaraRing

/-!
# The Peter–Weyl theorem for Kashiwara's quantized coordinate ring

The maps `Φ_n : V(n)^* ⊗ V(n) → A_v(sl₂)` given by the matrix coefficients of the simple modules of
the quantum group `U` of `sl₂` are maps of bimodules over `U`, and together they are an isomorphism
from the direct sum of the `V(n)^* ⊗ V(n)` onto `A_v(sl₂)`.

## Main results

* `exists_matrixCoefficient_apply`: the values of the matrix coefficients and of their translates.
* `bijective_toModule_matrixCoefficient`: the isomorphism.
-/

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo

/-- The module `V(n)` is integrable, and its matrix coefficients are a map of bimodules over the
quantum group: for the action `ρ` of the quantum group on `V(n)`, the matrix coefficient of `f` and
`w` sends `x` to `f (ρ x w)`, and its translate by `y` and `z` is the matrix coefficient of
`f ∘ ρ y` and `ρ z w`. -/
theorem exists_matrixCoefficient_apply (n : ℕ) :
    ∃ ρ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (Fin n.succ → RatFunc ℚ),
      IsIntegrable ρ ∧ ∀ f w (x : kashiwaraSlTwo), matrixCoefficient n (f ⊗ₜ w) x = f (ρ x w) ∧
        ∀ y z, matrixCoefficient n ((f ∘ₗ ρ y) ⊗ₜ ρ z w) x =
          matrixCoefficient n (f ⊗ₜ w) (y * x * z) := by
  refine ⟨(simpleModule n).ρ, isIntegrable_simpleModule n, fun f w x => ⟨rfl, fun y z => ?_⟩⟩
  change _ = f ((simpleModule n).ρ (y * x * z) w)
  rw [map_mul, map_mul]
  rfl

/-- **The Peter–Weyl theorem**: the matrix coefficients of the simple modules are an isomorphism
from the direct sum of the `V(n)^* ⊗ V(n)` onto Kashiwara's coordinate ring. -/
theorem bijective_toModule_matrixCoefficient
    {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
      QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
    {ρ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
    (e : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ ≃ₐ[RatFunc ℚ] kashiwaraRing)
    (h : IsPairing D ρ (linearForm ∘ₗ e.toLinearMap)) :
    Function.Bijective (DirectSum.toModule (RatFunc ℚ) ℕ kashiwaraRing matrixCoefficient) :=
  h.bijective_peterWeyl linearForm_injective
    (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 e.surjective)).symm
    fun _ _ _ _ => rfl

end ComparisonTheorems.KashiwaraBasis
