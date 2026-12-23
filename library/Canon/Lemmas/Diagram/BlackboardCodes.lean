import Canon.Diagram.BlackboardDiagram
import Canon.Lemmas.Diagram.BlackboardPicture
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.Diagram.Presents

/-!
# Codes of framed links by self-linking numbers

A code is a diagram of a framed link with the blackboard framing exactly when it is a diagram of the
link and the self-linking number of each component is the number of the crossings of the component
with itself, counted with signs. Every framed knot has such a code.

## Main results

* `Diagram.PD.isBlackboardDiagramOf_iff`: the framed links of which a code is a blackboard diagram.
* `Diagram.PD.exists_isBlackboardDiagramOf`: every framed knot has a blackboard diagram.
-/

open Filter Topology
open scoped Real

namespace Diagram.PD

/-- **Blackboard diagrams by self-linking numbers.** A code is a diagram of the framed link `L` with
the blackboard framing if and only if it is a diagram of the link, its components being numbered as
`e` says, and every component of `L` links its small push-offs along the field as many times as the
component of the code crosses itself, counted with signs. -/
theorem isBlackboardDiagramOf_iff {k : ℕ} {P : PD} {o : P.Orientation}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {e : P.Component ≃ Fin k} :
    P.IsBlackboardDiagramOf o L e ↔
      (∃ (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
        D.IsDiagramOf L.toLink ∧ P.IsMarking o D comp par ∧ ∀ d, e (P.componentOf d) = comp d) ∧
      ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Knot.linkingIntegral (L.toFun i) (L.pushoff i ε) =
        4 * π * P.linking o (e.symm i) (e.symm i) := by
  constructor
  · rintro ⟨K, D, comp, par, hK, hD, hm, he⟩
    obtain ⟨h, h'⟩ := PlaneDiagram.exists_isotopicB_isBlackboardProjectionOf_iff.1 ⟨K, hK, hD⟩
    refine ⟨⟨D, comp, par, h, hm, he⟩, fun i => ?_⟩
    rw [hm.linking_symm_self e he i]
    exact h' i
  · rintro ⟨⟨D, comp, par, h, hm, he⟩, h'⟩
    obtain ⟨K, hK, hD⟩ := PlaneDiagram.exists_isotopicB_isBlackboardProjectionOf_iff.2
      ⟨h, fun i => hm.linking_symm_self e he i ▸ h' i⟩
    exact ⟨K, D, comp, par, hK, hD, hm, he⟩

/-- **Every framed knot has a code that is a diagram with the blackboard framing.** -/
theorem exists_isBlackboardDiagramOf (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin 1), P.IsBlackboardDiagramOf o K e := by
  obtain ⟨D, K', hK, hD⟩ := PlaneDiagram.exists_isBlackboardProjectionOf_isotopicB K
  obtain ⟨P, o, comp, par, hm⟩ := exists_presents D
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  exact ⟨P, o, e, K', D, comp, par, hK, hD, hm, he⟩

end Diagram.PD
