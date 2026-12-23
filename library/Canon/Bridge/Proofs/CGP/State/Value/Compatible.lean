/-
A triple drawn with one meridian disc of the right degree on each ribbon is compatible.
-/
import Canon.Bridge.Proofs.CGP.PresentationClass
import Canon.Bridge.Proofs.CGP.State.Value.MeridianClass
import Canon.CGP.CompatibleTriple
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.MeridianDisc

/-!
# Compatibility from one disc on each ribbon

The meridians of an edge of a drawn graph are homologous, so a class has one value on them: the
triple of a drawn graph is compatible as soon as the colour of each ribbon has the degree of the
value on the boundary of one flat meridian disc of the ribbon.

## Main results

* `CGP.isCompatible_graph_of_discs`
-/

open AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB Set
open scoped Manifold ContDiff

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Compatibility from one disc on each ribbon.** -/
theorem isCompatible_graph_of_discs (P : InManifold.Drawing (WeightModuleB r) o)
    {w : singularCohomologyB ℤ ↥(P.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : ∀ ρ, ∃ (p u v : ℝ × ℝ × ℝ) (μ : C(Circle, ↥(P.graph.support)ᶜ)),
      P.diagram.IsMeridianDisc ρ p u v ∧
      (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ P.nhd) ∧
      (∀ z : Circle, (μ z : M) = P.chart (p + (z : ℂ).re • u + (z : ℂ).im • v)) ∧
      WeightModuleB.hasDegree r
        (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop μ) w) (P.diagram.colouring.ribbon ρ)) :
    IsCompatible r P.graph w := by
  intro e X he μ hμ
  obtain ⟨ρ, rfl, hρ⟩ := P.exists_ribbon_of_isMeridian he hμ
  obtain ⟨p, u, v, μ₁, hd, hn, hμ₁, hdeg⟩ := h ρ
  have h₁ := P.isMeridian_of_isMeridianDisc hd hn hμ₁
  obtain ⟨φ, hφ⟩ :=
    singularCohomologyB.exists_loopHomologyHom (ContinuousMap.id ↥(P.graph.support)ᶜ) w
  have e₁ := congrArg φ (P.loopHomologyClass_eq_of_isMeridian hρ h₁)
  rw [hφ, hφ] at e₁
  exact e₁.symm ▸ hdeg

end CGP

end
