/-
The full texts of the two theorems, given the identity on closed braids.
-/
import Canon.Bridge.Proofs.HenningsSmall.Reduction
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Bridge

/-!
# The theorems of Chen, Kuppum and Srinivasan from the identity on closed braids

## Main results

* `QuantumGroup.SmallSlTwo.HasDetMultiple.hennings_eq_card_mul_wrt`
* `QuantumGroup.SmallSlTwo.HasDetMultiple.hennings_eq_zero_of_infinite_homology`
-/

noncomputable section

open scoped Manifold ContDiff

namespace QuantumGroup.SmallSlTwo

variable {ℓ : ℕ} [Fact (Odd ℓ)] {ζ : ℂˣ} [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)]

/-- `ψ_ζ = |H₁| τ_ζ` with finite homology, given the identity on closed braids. -/
theorem HasDetMultiple.hennings_eq_card_mul_wrt (h : HasDetMultiple ℓ ζ) (hℓ : 1 < ℓ) :
    Module.Finite ℂ (SmallSlTwo ζ ℓ) ∧ Module.finrank ℂ (SmallSlTwo ζ ℓ) = ℓ ^ 3 ∧
      Hopf.IsRibbonElement ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) ∧
      Hopf.IsFactorizable ℂ (rMatrix ζ ℓ) ∧
      (∃ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam ∧ lam ≠ 0) ∧
      ∀ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam → lam ≠ 0 →
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
          (o : Manifold.Orientation (𝓡∂ 3) M),
          Finite ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) →
          ∃ ψ τ : ℂ,
            (∀ z : ℂ, Hennings.IsBottomTangleInvariant ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) lam M
              o z ↔ z = ψ) ∧
            (∀ z : ℂ, IsWRTValue ζ ℓ M o z ↔ z = τ) ∧
            ψ = Nat.card ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) * τ :=
  ⟨module_finite ζ ℓ, finrank_eq ζ ℓ, isRibbonElement ζ ℓ, isFactorizable ζ ℓ,
    exists_isLeftIntegralOn ζ ℓ,
    fun _ hint h0 _ _ _ _ _ _ _ _ _ o hfin =>
      have := hfin
      h.exists_values hℓ hint h0 o⟩

/-- `ψ_ζ = 0` with infinite homology, given the identity on closed braids. -/
theorem HasDetMultiple.hennings_eq_zero_of_infinite_homology (h : HasDetMultiple ℓ ζ)
    (hℓ : 1 < ℓ) :
    Module.Finite ℂ (SmallSlTwo ζ ℓ) ∧ Hopf.IsFactorizable ℂ (rMatrix ζ ℓ) ∧
      (∀ v : SmallSlTwo ζ ℓ,
        Hopf.IsRibbonElement ℂ (rMatrix ζ ℓ) v ↔ v = ribbonElement ζ ℓ) ∧
      (∃ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam ∧ lam ≠ 0) ∧
      ∀ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam → lam ≠ 0 →
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
          (o : Manifold.Orientation (𝓡∂ 3) M),
          Infinite ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) →
            ∀ z : ℂ, Hennings.IsBottomTangleInvariant ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) lam M
              o z ↔ z = 0 :=
  ⟨module_finite ζ ℓ, isFactorizable ζ ℓ,
    fun _ => ⟨fun hv => ribbonElement_unique ζ ℓ hv, fun hv => hv ▸ isRibbonElement ζ ℓ⟩,
    exists_isLeftIntegralOn ζ ℓ,
    fun _ hint h0 _ _ _ _ _ _ _ _ _ o hinf z =>
      have := hinf
      h.isBottomTangleInvariant_iff_zero hℓ hint h0 o z⟩

end QuantumGroup.SmallSlTwo

end
