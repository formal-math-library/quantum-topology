/-
Resurgence of the Galois conjugates of a series with coefficients in a number field.
-/
import Canon.Lemmas.Algebra.ComplexEmbedding
import Canon.Lemmas.KnotResurgence.BorelDerivative

/-!
# Resurgence of the Galois conjugates of a series

Let the coefficients of a series lie in a countable field, such as the trace field of a hyperbolic
knot.  Every embedding of the field in the complex numbers is the restriction of an endomorphism of
the complex numbers, so the conjugates of the series by the one are those by the other.

## Main results

* `PowerSeries.forall_isResurgent_map_iff`: their resurgence.
-/

open scoped Nat

namespace PowerSeries

/-- **Resurgence of the conjugates** of a series `∑ Aₖ hᵏ` with coefficients in a field `F`, which
`i` embeds in the complex numbers.  Every endomorphism of the complex numbers turns the series into
a resurgent one exactly when, for every embedding `σ` of `F` in the complex numbers, the Borel
transform `∑ σ(Aₖ₊₁) ζᵏ / k!` has a positive radius of convergence, and there is a closed discrete
set `Ω` such that its germ at `0` continues along every path that starts at `0` and afterwards
avoids `Ω`. -/
theorem forall_isResurgent_map_iff {F : Type} [Field F] [Countable F] (i : F →+* ℂ)
    (A : PowerSeries F) : (∀ σ : ℂ →+* ℂ, (map σ (map i A)).IsResurgent) ↔
      ∀ σ : F →+* ℂ,
        0 < (FormalMultilinearSeries.ofScalars ℂ fun k => σ (coeff (k + 1) A) / (k ! : ℂ)).radius ∧
        ∃ Ω : Set ℂ, IsClosed Ω ∧ IsDiscrete Ω ∧
          ∀ γ : C(unitInterval, ℂ), γ 0 = 0 → (∀ t, t ≠ 0 → γ t ∉ Ω) → ContinuesAlong
            (FormalMultilinearSeries.ofScalars ℂ fun k => σ (coeff (k + 1) A) / (k ! : ℂ)) γ := by
  have key : ∀ σ : F →+* ℂ, (map σ A).IsResurgent ↔ _ := fun σ =>
    isResurgent_iff_continuesAlong (map σ A)
  simp only [coeff_map] at key
  simp only [← key]
  constructor
  · intro h σ
    obtain ⟨τ, hτ⟩ := Complex.exists_ringEquiv_apply_eq i σ
    have e : map (τ : ℂ →+* ℂ) (map i A) = map σ A := by
      ext n
      simp [hτ]
    exact e ▸ h τ
  · intro h σ
    have e : map σ (map i A) = map (σ.comp i) A := by
      ext n
      simp
    exact e ▸ h (σ.comp i)

end PowerSeries
