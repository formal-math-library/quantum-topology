/-
Local modifications of triples in a manifold modelled on space.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceFrame
import Canon.CGP.ZInvariant

/-!
# Local modifications in a manifold modelled on space

`CGP.IsProjectiveModification` is stated on the models with boundary of decorated cobordisms; the
readings of triples live in closed manifolds modelled on space, where the same data are asked.

## Main definitions

* `CGP.IsModelModification`: the local modification.
-/

open CategoryTheory MonoidalCategory Set AlgebraicTopology QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff
open RibbonSkein.OtherBridge (SpaceChart)

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The pair `(T', w')` is a local modification of `(T, w)` along an edge with a projective colour,
in a manifold modelled on space: in a chart of space over the cube `T` is one vertical ribbon and
`T'` the bigon of two coupons, and off the cube graphs and classes agree. -/
def IsModelModification (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (T' : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) : Prop :=
  ∃ (P W : WeightModuleB r) (α : ℂ) (f : P ⟶ typicalModule r α ⊗ W)
    (g : typicalModule r α ⊗ W ⟶ P) (ψ : SpaceChart o),
    Projective P ∧ (∀ n : ℤ, α ≠ n) ∧ f ≫ g = 𝟙 P ∧ cube ⊆ ψ.nhd ∧
    ({x ∈ T.figure.1 | x.1 ∈ ψ.chart '' cube},
        {c ∈ T.figure.2 | ∃ p, c.1 p ∈ ψ.chart '' cube}) =
      RibbonGraphB.Figure.image (𝓡 3) ψ.chart
        (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure ∧
    ({x ∈ T'.figure.1 | x.1 ∈ ψ.chart '' cube},
        {c ∈ T'.figure.2 | ∃ p, c.1 p ∈ ψ.chart '' cube}) =
      RibbonGraphB.Figure.image (𝓡 3) ψ.chart
        (RibbonDiagramB.comp
          (RibbonDiagramB.coupon (FreeMonoidalCategory.of (P, true))
            (FreeMonoidalCategory.of (typicalModule r α, true) ⊗
              FreeMonoidalCategory.of (W, true)) f)
          (RibbonDiagramB.coupon
            (FreeMonoidalCategory.of (typicalModule r α, true) ⊗
              FreeMonoidalCategory.of (W, true))
            (FreeMonoidalCategory.of (P, true)) g)).figure ∧
    ({x ∈ T.figure.1 | x.1 ∈ (ψ.chart '' cube)ᶜ},
        {c ∈ T.figure.2 | ∃ p, c.1 p ∈ (ψ.chart '' cube)ᶜ}) =
      ({x ∈ T'.figure.1 | x.1 ∈ (ψ.chart '' cube)ᶜ},
        {c ∈ T'.figure.2 | ∃ p, c.1 p ∈ (ψ.chart '' cube)ᶜ}) ∧
    (∃ (ι : C(↥(T.support ∪ ψ.chart '' cube)ᶜ, ↥(T.support)ᶜ))
        (ι' : C(↥(T.support ∪ ψ.chart '' cube)ᶜ, ↥(T'.support)ᶜ)),
      (∀ y, (ι y : M) = y) ∧ (∀ y, (ι' y : M) = y) ∧
      singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w =
        singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' w') ∧
    IsCompatible r T' w'

end CGP

end
