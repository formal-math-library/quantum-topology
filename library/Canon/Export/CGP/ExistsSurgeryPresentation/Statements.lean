import Canon.CGP.SurgeryPresentation
import Canon.CGP.CompatibleTriple
import Canon.RibbonGraph.EmptyBoundary

/-!
# Surgery presentations of connected compatible triples

Statement that every compatible triple on a connected closed oriented 3-manifold is presented by
surgery on a framed link of the 3-sphere.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology QuantumGroup UnrolledSl2

namespace Export

/-- **Surgery presentation of a connected triple.** Let `r ≥ 2` and let `(M, T, ω)` be a
compatible triple with `M` a connected closed oriented 3-manifold, `T` a ribbon graph in it
coloured by weight modules at level `r` and `ω` a class of `H¹(M ∖ T; ℂ/2ℤ)`.  Then there are a
framed link `L` of the 3-sphere, given with a tube `Tb` whose parallels are the framing, a
coloured ribbon graph `G` in the complement of `L` and a colouring `g` with values in `ℂ/2ℤ` such
that integral surgery along `L` gives `M` with its orientation by the map `φ`, which carries `G`
onto `T`, and `g` lists the values of `ω` on the meridians of the components of `L` and of the
ribbons of `G`.  Here the closed ribbon diagram `Λ` is `L ∪ G` read in `ℝ³`, with the annuli
`κ i` over the components of `L` (`CGP.IsPresentationColouring`).

Catalogue: qt-thm-w-export-colouredtriple-exists-surgery-isreadby -/
theorem exists_isPresentationColouring (r : ℕ) [NeZero r] (hr : 2 ≤ r) {M : Type u}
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
      CGP.IsPresentationColouring Tb φ Λ κ T w g := sorry

end Export
