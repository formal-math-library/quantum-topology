/-
Straight balls replaced by one strand.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Fusion

/-!
# The values of straight balls between two strands

Between two upward strands of members of a family with scalar endomorphisms and no other morphisms
a shown straight ball has a multiple of the value of one straight strand, and zero for different
members.

## Main results

* `SkeinStructure.GraphBasis.IsLocalFunction.strand_step`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set
open scoped ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type*} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {S₀ S : DecoratedSurface C} {M : DecoratedCobordism S₀ S} {N : Type*} [AddCommGroup N]
  [Module k N] {v : DecoratedCobordism S₀ S → N}
  {δ : ℝ} {Γ rest : Figure C} {U : Set (ℝ × ℝ × ℝ)} {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **A straight ball between two strands has the value of one strand.** -/
theorem IsLocalFunction.strand_step (hv : IsLocalFunction k θ v) {ι : Type*} {V : ι → C}
    (hend : ∀ a, ∀ f : V a ⟶ V a, ∃ c : k, f = c • 𝟙 (V a))
    (hoff : ∀ a b, a ≠ b → ∀ f : V a ⟶ V b, f = 0) {a b : ι}
    (hΓ : IsStraightBall (.of (V a, true)) (.of (V b, true)) δ Γ) (hU : IsOpen U)
    (hcol : column ⊆ U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (hinj : InjOn Ψ U)
    (hmaps : MapsTo Ψ U (drawingSpace M))
    (hdet : ∀ p ∈ U, 0 < det3 (fderiv ℝ Ψ p (1, 0, 0)) (fderiv ℝ Ψ p (0, 1, 0))
      (fderiv ℝ Ψ p (0, 0, 1)))
    (hrest : Avoids rest Ψ) (hsh : IsShown M (rest ⊔ Γ.map Ψ)) :
    figureValue v M (rest ⊔ Γ.map Ψ) ∈ Submodule.span k
      {x | ∃ Δ ∈ {Δ | a = b ∧ Δ = columnFigure (RibbonDiagramB.id (.of (V a, true)))},
        IsShown M (rest ⊔ Δ.map Ψ) ∧ x = figureValue v M (rest ⊔ Δ.map Ψ)} := by
  obtain ⟨L, hL, e, he⟩ := hv.exists_ballMap hΓ hU hcol hΨ hinj hmaps hdet hrest.1 hrest.2 hsh
  rw [he]
  rcases eq_or_ne a b with rfl | hab
  · obtain ⟨c, hc⟩ := hend a e
    obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.id (.of (V a, true)))
    obtain ⟨h1, h2⟩ := hL D _ ⟨D, .refl _, hD⟩
    rw [diagramColumnFigure_eq_columnFigure hD] at h1 h2
    have : L e = c • L (RibbonDiagramB.eval θ (RibbonDiagramB.id (.of (V a, true)))) := by
      rw [← map_smul]
      exact congrArg L hc
    rw [this]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨_, ⟨rfl, rfl⟩, h1, h2.symm⟩)
  · rw [hoff a b hab e]
    exact (map_zero L).symm ▸ Submodule.zero_mem _

end SkeinStructure.GraphBasis

end
