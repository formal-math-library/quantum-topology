import Canon.Bridge.Proofs.Export.CGP.ComputablePresentation
import Canon.Export.CGP.ExistsSurgeryPresentation.Statements

/-!
# Surgery presentations of connected compatible triples
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology QuantumGroup UnrolledSl2

namespace Export

/-- Every compatible triple on a connected closed oriented manifold has a surgery presentation
with its induced colouring.

Route: a connected manifold is surgery on a framed link, by the surgery theorem of the other
part of the library (`exists_isSurgeryEquivalent_orientedSphereThree`, through
`CGP.exists_surgeryGluing_curves`); an isotopy moves the graph off the cores and it is drawn in
space (`CGP.exists_isSurgeryPresentation`), as in `Canon.ColouredTriple.exists_surgery_isReadBy`;
the class induces the colouring (`CGP.IsSurgeryPresentation.exists_colouring`). Departure: the
presentation is built over the library's diagrams, and compatibility is not needed for it. -/
theorem exists_isPresentationColouring_proved (r : ℕ) [NeZero r] (hr : 2 ≤ r) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hc : CGP.IsCompatible r T w) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
      (κ : Fin n → Fin Λ.graph.ribbons)
      (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      CGP.IsPresentationColouring Tb φ Λ κ T w g :=
  haveI : r.AtLeastTwo := ⟨hr⟩
  exists_presentationColouring w

end Export
