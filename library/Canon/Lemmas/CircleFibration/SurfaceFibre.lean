/-
The fibres of a fibration of a 3-manifold over the circle have a complexity.
-/
import Canon.Manifold3.FibersOverCircle
import Canon.Lemmas.Surface.PiecesChiMinus

/-!
# The fibres of a fibred class and their complexity

`Manifold3.FibersOverCircle` says that the fibres are compact orientable surfaces by writing out
their pieces; such a fibre is the same as a fibre with some complexity `χ₋`
(`Surface.exists_hasChiMinus_iff`).

## Main result

* `Manifold3.fibersOverCircle_iff_forall_hasChiMinus`: the notion, with the fibres described by
  `Surface.HasChiMinus`.
-/

open Bundle

namespace Manifold3

/-- The pair `(N, φ)` fibers over the circle exactly when a locally trivial map to the circle
that induces `φ` has fibres each of which has some complexity `χ₋`. -/
theorem fibersOverCircle_iff_forall_hasChiMinus {N : Type*} [TopologicalSpace N] {x₀ : N}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} :
    FibersOverCircle φ ↔ ∃ f : C(N, Circle),
      (∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) ∧
        (∀ b : Circle, ∃ c : ℕ, Surface.HasChiMinus ↥(f ⁻¹' {b}) c) ∧
          ∀ γ : FundamentalGroup N x₀,
            Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ := by
  simp only [FibersOverCircle, Surface.exists_hasChiMinus_iff]

end Manifold3
