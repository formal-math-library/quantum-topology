/-
The spin theory of a channel whose closed values are the spin parts.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Closed.Model
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Theory.Realisation
import Canon.WRT.SpinRefinement

/-!
# A spin theory with the spin parts as closed values

A realisation of spin bordisms in a category with a channel, whose value on every connected
closed spin manifold is a fixed multiple of its spin part, times `κ` to the power of the weight,
gives a spin field theory with these closed values.

## Main results

* `WRT.exists_theory_of_channel`
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB

noncomputable section

namespace WRT

universe v u

/-- A realisation with a channel whose closed values are `c` times the spin parts, up to the power of
`κ` given by the weight, gives a spin theory with these closed values. -/
theorem exists_theory_of_channel {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
    [SymmetricCategory 𝒞] {r : ℕ} {A : ℂˣ} {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ} (C : Canon.SpinTQFT.Channel τ)
    (R : Canon.SpinTQFT.Realisation 𝒞) (c : ℂ)
    (hval : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o)
      (σ : Manifold.SpinStructureB o p₀)
      (X : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty) (z : ℂ),
      X.toSpinBordism.IsSpinManifold σ → IsSpinPartValue r A σ z →
        τ (R.unitIso.hom ≫ R.mor X ≫ R.unitIso.inv) =
          c * (kappa (2 * r) A ^ X.toExtendedBordismB.weight * z)) :
    ∃ Z : SpinExtendedTQFT,
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o)
        (σ : Manifold.SpinStructureB o p₀),
        (∃ X : SpinBordism SpinSurface.empty SpinSurface.empty, X.IsSpinManifold σ) ∧
        ∀ (X : SpinBordism SpinSurface.empty SpinSurface.empty) (n : ℤ) (z : ℂ),
          X.IsSpinManifold σ → IsSpinPartValue r A σ z →
            Z.closedValue X n = c * (kappa (2 * r) A ^ n * z) := by
  refine ⟨R.theory C, fun M _ _ _ _ _ _ o p₀ σ => ⟨?_, fun X n z hX hz => ?_⟩⟩
  · obtain ⟨Y, hY, -⟩ := exists_isSpinManifold σ 0
    exact ⟨Y.toSpinBordism, hY⟩
  · let Y := ExtendedSpinBordism.ofSpinBordism (S := ExtendedSpinSurface.empty)
      (T := ExtendedSpinSurface.empty) X n
    exact (R.closedValue_theory C Y).trans (hval M o p₀ σ Y z hX hz)

end WRT

end
