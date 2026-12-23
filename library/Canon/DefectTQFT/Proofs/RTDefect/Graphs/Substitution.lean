/-
Substitution of drawings in the graphs of a bordism.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.MapSubstitution
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# Substitution of drawings in the graphs of a bordism

Two graphs in one bordism which agree outside the column of a chart and show there drawings with
one value give one linear map.

## Main results

* `DefectTQFT.RTDefect.map_eq_of_presentedVal_eq`: the substitution.
-/

open Set CategoryTheory MonoidalCategory TensorCat BordismB DGGPR DGGPR.Spanning RibbonGraphB
open scoped Manifold ContDiff
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  (hθ : IsModular k θ) (hD : D ^ 2 = premodularDim k θ) {S S' : DecoratedSurface C}
  {V : BordismB S.surface S'.surface}

include hθ hD in
/-- **Drawings with one value in one column give one map.** -/
theorem map_eq_of_presentedVal_eq {A A' : Boundary C} (hA : A.IsCentred) (hA' : A'.IsCentred)
    {d₀ d₁ : Diagram A A'}
    (hd₀ : ∀ c, ∀ q ∈ unitSquare, (d₀.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₀.plaque c) q (0, 1) = (0, 0, s))
    (hd₁ : ∀ c, ∀ q ∈ unitSquare, (d₁.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₁.plaque c) q (0, 1) = (0, 0, s))
    (he : d₀.presentedVal hθ.1.2 hA hA' = d₁.presentedVal hθ.1.2 hA hA')
    {G₀ G₁ : CobordismGraph V} {n : ℤ} {χ : ℝ × ℝ × ℝ → V.carrier} {U : Set (ℝ × ℝ × ℝ)}
    {rest : BordismFigure C V.carrier} (hχ : IsSpaceChart V.orientation χ U) (hcU : column ⊆ U)
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (h₀ : G₀.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (RT.drawingColumn A A' d₀.figure))
    (h₁ : G₁.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (RT.drawingColumn A A' d₁.figure)) :
    Z.map ⟨V, G₀, n⟩ = Z.map ⟨V, G₁, n⟩ :=
  Z.map_eq_of_presentedVal_eq hA hA' hθ hD hd₀ hd₁ he (n := n) hχ hcU hr₁ hr₂
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl V, rfl,
      (BordismFigure.map_id_eq G₀.figure).trans h₀⟩
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl V, rfl,
      (BordismFigure.map_id_eq G₁.figure).trans h₁⟩

end DefectTQFT.RTDefect

end
