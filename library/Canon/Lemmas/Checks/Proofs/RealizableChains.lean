/-
Links with diagrams joined by Reidemeister moves on realizable Gauss diagrams.
-/
import Canon.Virtual.GaussDiagramOf.Proofs

/-!
# Chains of moves through realizable Gauss diagrams

Two links in `ℝ³` are equivalent exactly when the Gauss diagrams of their plane diagrams are joined
by a chain of Reidemeister moves that goes only through realizable diagrams.  So the classes of
`GaussDiagramB.RealizableEquiv` on realizable Gauss diagrams are the types of oriented links, and a
chain through arbitrary Gauss diagrams does not join more of them.

## Main results

* `Checks.RealizableChains.equivalent_iff_realizableEquiv`: links with `n` components.
* `Checks.RealizableChains.isotopic_iff_realizableEquiv`: knots.
* `Checks.RealizableChains.realizableEquiv_iff_virtualEquiv`: arbitrary chains join no more.
-/

open scoped Manifold

-- the charts of `ℝ³` are its identity chart, as in the definitions
attribute [local instance 2000] chartedSpaceSelf

namespace Checks.RealizableChains

variable {n : ℕ} {G G' : GaussDiagramB n}

/-- Two oriented links are equivalent exactly when the Gauss diagrams of two of their plane diagrams
are joined by a chain of Reidemeister moves through realizable Gauss diagrams. -/
theorem equivalent_iff_realizableEquiv
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D D' : Diagram.PlaneDiagram n} (hD : D.IsDiagramOf L) (hD' : D'.IsDiagramOf L')
    (hG : D.HasGaussDiagram G) (hG' : D'.HasGaussDiagram G') :
    L.Equivalent L' ↔ G.RealizableEquiv G' :=
  ⟨fun h => Virtual.realizableEquiv_of_equivalent h hD hD' hG hG', fun h =>
    Virtual.equivalent_of_virtualEquiv hD hD' hG hG' (Virtual.virtualEquiv_of_realizableEquiv h)⟩

/-- Two knots are isotopic exactly when the Gauss diagrams of two of their plane diagrams are joined
by a chain of Reidemeister moves through realizable Gauss diagrams. -/
theorem isotopic_iff_realizableEquiv {G G' : GaussDiagramB 1}
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {D D' : Diagram.PlaneDiagram 1} (hD : D.IsDiagramOf K) (hD' : D'.IsDiagramOf K')
    (hG : D.HasGaussDiagram G) (hG' : D'.HasGaussDiagram G') :
    K.IsotopicB K' ↔ G.RealizableEquiv G' :=
  Knot.Link.equivalent_iff_isotopic.symm.trans (equivalent_iff_realizableEquiv hD hD' hG hG')

/-- Realizable Gauss diagrams that are joined by a chain of moves are joined by a chain through
realizable diagrams. -/
theorem realizableEquiv_iff_virtualEquiv (hG : G.IsRealizable) (hG' : G'.IsRealizable) :
    G.RealizableEquiv G' ↔ G.VirtualEquiv G' := by
  refine ⟨Virtual.virtualEquiv_of_realizableEquiv, fun h => ?_⟩
  obtain ⟨D, hD⟩ := hG
  obtain ⟨D', hD'⟩ := hG'
  obtain ⟨L, hL⟩ := D.exists_isDiagramOf
  obtain ⟨L', hL'⟩ := D'.exists_isDiagramOf
  exact (equivalent_iff_realizableEquiv hL hL' hD hD').1
    (Virtual.equivalent_of_virtualEquiv hL hL' hD hD' h)

end Checks.RealizableChains
