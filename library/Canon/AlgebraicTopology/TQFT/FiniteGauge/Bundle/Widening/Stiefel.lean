import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle

noncomputable section

namespace FiniteGaugeBundleWidening.StiefelProbe

open MulOpposite
open scoped lp

/-- `ℤ`, written multiplicatively, is infinite. -/
theorem infinite_multiplicative_int : Infinite (Multiplicative ℤ) :=
  Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective

/-- `EΓ` is non-empty for every countable group `Γ`, finite or not. -/
theorem nonempty_stiefelEG_of_countable (Γ : Type) [Group Γ] [Countable Γ] :
    Nonempty (StiefelEG Γ) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat Γ
  exact ⟨⟨_, (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)).orthonormal.comp f hf⟩⟩

/-- Both facts at one instance, `Γ = ℤ`: `EΓ` has a point `v`, on which `Γ` acts freely, with an
image `StiefelEG.proj v` in `BΓ`; and `Γ` is not finite. -/
theorem stiefel_int :
    (∃ v : StiefelEG (Multiplicative ℤ),
      (∀ g : Multiplicative ℤ, op g • v = v → g = 1) ∧
        ∃ b : StiefelBG (Multiplicative ℤ), StiefelEG.proj _ v = b) ∧
      ¬ Finite (Multiplicative ℤ) := by
  have := infinite_multiplicative_int
  have : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  refine ⟨?_, not_finite_iff_infinite.2 inferInstance⟩
  obtain ⟨v⟩ := nonempty_stiefelEG_of_countable (Multiplicative ℤ)
  refine ⟨v, fun g h => ?_, _, rfl⟩
  have h1 : v.1 (1 * g⁻¹) = v.1 1 := congrFun (congrArg Subtype.val h) 1
  have h2 := v.2.linearIndependent.injective h1
  rwa [one_mul, inv_eq_one] at h2

end FiniteGaugeBundleWidening.StiefelProbe
