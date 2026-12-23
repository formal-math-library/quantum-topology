/-
The two theorems on the Hennings invariant of u_ζ(sl₂) from the identity on closed braids.
-/
import Canon.Bridge.Proofs.HenningsSmall.Conversion
import Canon.Bridge.Proofs.HenningsSmall.OmegaTrace
import Canon.Bridge.Proofs.HenningsSmall.Factorizable
import Canon.Bridge.Proofs.HenningsSmall.SmallValues
import Canon.QuantumGroup.SmallSlTwoInvariant

/-!
# The Hennings invariant and the SO(3) invariant of `u_ζ(sl₂)` from closed braids

Let `λ` be a left integral and `N = r^(-ℓ) - 1`.  All that the theorems of Chen, Kuppum and
Srinivasan need beyond the algebra of `u_ζ(sl₂)` is the identity `Hennings.IsDetMultiple` on
closed braids between `λ` and `λ (· N)` with the factor `ℓ⁻¹`: on the centre `λ (· N)` is `ℓ c`
times the quantum trace in `∑ [2i + 1] V_{2i}`.

## Main definitions

* `QuantumGroup.SmallSlTwo.HasDetMultiple`: this hypothesis.

## Main results

* `QuantumGroup.SmallSlTwo.HasDetMultiple.exists_values`
* `QuantumGroup.SmallSlTwo.HasDetMultiple.isBottomTangleInvariant_iff_zero`
-/

noncomputable section

open scoped Manifold ContDiff

namespace QuantumGroup.SmallSlTwo

variable (ℓ : ℕ) [Fact (Odd ℓ)] (ζ : ℂˣ) [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)]

/-- On closed braids with linking matrix `B` on `n` components every left integral `λ` has
`ℓ ^ (-n) det B` times the value of `λ (· (r^(-ℓ) - 1))`. -/
def HasDetMultiple : Prop :=
  ∀ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam →
    Hennings.IsDetMultiple (isRibbonElement ζ ℓ) lam
      (lam ∘ₗ LinearMap.mulRight ℂ (Ring.inverse (ribbonElement ζ ℓ) ^ ℓ - 1)) (ℓ : ℂ)⁻¹

variable {ℓ ζ}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  {lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ}

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
  [ConnectedSpace M] in
/-- The constant of a left integral, with the identity against the quantum trace in `ω` on the
presentations of every manifold. -/
theorem HasDetMultiple.exists_isPresentedDetMultiple (h : HasDetMultiple ℓ ζ) (hℓ : 3 ≤ ℓ)
    (hint : Hopf.IsLeftIntegralOn ℂ lam) (h0 : lam ≠ 0) (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ c : ℂ, c ≠ 0 ∧
      lam (Ring.inverse (ribbonElement ζ ℓ)) =
        c * omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) ∧
      lam (ribbonElement ζ ℓ) = -c * omegaTrace ζ ℓ (ribbonElement ζ ℓ) ∧
      Hennings.IsPresentedDetMultiple (rMatrix ζ ℓ) (ribbonElement ζ ℓ) lam (omegaTrace ζ ℓ) c
        M o := by
  have : NeZero ℓ := ⟨by omega⟩
  obtain ⟨c, hc, hpos, hneg, -, hconv⟩ := exists_integral_values hℓ hint h0
  set N : SmallSlTwo ζ ℓ := Ring.inverse (ribbonElement ζ ℓ) ^ ℓ - 1 with hN
  have hcN : ∀ x, N * x = x * N := fun x => by
    have hi : Commute (Ring.inverse (ribbonElement ζ ℓ)) x := by
      rw [← (isUnit_ribbonElement ζ ℓ).unit_spec, Ring.inverse_unit]
      exact Commute.units_inv_left (by
        rw [IsUnit.unit_spec]
        exact ribbonElement_central ζ ℓ x)
    exact ((hi.pow_left ℓ).sub_left (Commute.one_left x)).eq
  have hlam := isAdInvariant_of_isLeftIntegralOn ζ ℓ hint
  have hχ : Hopf.IsAdInvariant ℂ (lam ∘ₗ LinearMap.mulRight ℂ N) := by
    have e : lam ∘ₗ LinearMap.mulRight ℂ N = lam ∘ₗ LinearMap.mulLeft ℂ N :=
      LinearMap.ext fun x => congrArg lam (hcN x).symm
    exact e ▸ hlam.comp_mulLeft hcN
  have hp := (h lam hint).isPresentedDetMultiple_of_central hlam hχ
    (isAdInvariant_omegaTrace ζ ℓ) (e := (ℓ : ℂ) * c) hconv o
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_mul] at hp
  exact ⟨c, hc, hpos, hneg, hp⟩

/-- An odd number greater than one is at least three. -/
theorem three_le_of_one_lt (hℓ : 1 < ℓ) : 3 ≤ ℓ := by
  obtain ⟨j, hj⟩ := (inferInstance : Fact (Odd ℓ)).out
  omega

/-- With finite first homology `ψ_ζ` and `τ_ζ` have one value each, and `ψ = |H₁| τ`. -/
theorem HasDetMultiple.exists_values (h : HasDetMultiple ℓ ζ) (hℓ : 1 < ℓ)
    (hint : Hopf.IsLeftIntegralOn ℂ lam) (h0 : lam ≠ 0) (o : Manifold.Orientation (𝓡∂ 3) M)
    [Finite ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M))] :
    ∃ ψ τ : ℂ,
      (∀ z : ℂ, Hennings.IsBottomTangleInvariant ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) lam M
        o z ↔ z = ψ) ∧
      (∀ z : ℂ, IsWRTValue ζ ℓ M o z ↔ z = τ) ∧
      ψ = Nat.card ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) * τ := by
  have hℓ3 := three_le_of_one_lt hℓ
  have : NeZero ℓ := ⟨by omega⟩
  obtain ⟨c, hc, hpos, hneg, hid⟩ := h.exists_isPresentedDetMultiple hℓ3 hint h0 o
  obtain ⟨hom1, hom2⟩ := omegaTrace_ribbonElement_ne_zero (k := ℂ) (ζ := ζ) hℓ3
  have := module_finite ζ ℓ
  obtain ⟨ψ, τ, hψ, hτ, he⟩ := hid.exists_values (isAdInvariant_of_isLeftIntegralOn ζ ℓ hint)
    (isRibbonElement ζ ℓ) hint hc hom1 hom2 hpos hneg
  exact ⟨ψ, τ, hψ, fun z => Iff.trans ⟨fun hz => hz.2.2.2, fun hz => ⟨hℓ, hom1, hom2, hz⟩⟩ (hτ z),
    he⟩

/-- With infinite first homology `ψ_ζ` is zero. -/
theorem HasDetMultiple.isBottomTangleInvariant_iff_zero (h : HasDetMultiple ℓ ζ) (hℓ : 1 < ℓ)
    (hint : Hopf.IsLeftIntegralOn ℂ lam) (h0 : lam ≠ 0) (o : Manifold.Orientation (𝓡∂ 3) M)
    [Infinite ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M))] (z : ℂ) :
    Hennings.IsBottomTangleInvariant ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) lam M o z ↔ z = 0 := by
  have hℓ3 := three_le_of_one_lt hℓ
  have : NeZero ℓ := ⟨by omega⟩
  obtain ⟨c, hc, hpos, hneg, hid⟩ := h.exists_isPresentedDetMultiple hℓ3 hint h0 o
  obtain ⟨hom1, hom2⟩ := omegaTrace_ribbonElement_ne_zero (k := ℂ) (ζ := ζ) hℓ3
  have := module_finite ζ ℓ
  refine hid.isBottomTangleInvariant_iff_zero (isAdInvariant_of_isLeftIntegralOn ζ ℓ hint)
    (isRibbonElement ζ ℓ) hint ?_ ?_ z
  · rw [hneg]
    exact mul_ne_zero (neg_ne_zero.2 hc) hom1
  · rw [hpos]
    exact mul_ne_zero hc hom2

end QuantumGroup.SmallSlTwo

end
