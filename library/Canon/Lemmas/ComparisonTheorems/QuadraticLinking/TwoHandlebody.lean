/-
The handlebody of a surgery presentation as a filling.
-/
import Canon.Lemmas.Kirby.TraceManifold
import Canon.FurtherNotions.QuadraticCorrection

/-!
# The filling of a surgery presentation

The ball with 2-handles attached along a framed link is a compact 4-manifold whose boundary is the
result of the surgery on the link.  So the products on it are among those that define the quadratic
linking function.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_filling_of_hasSurgeryProducts`: the 4-manifold.
-/

open scoped Manifold ContDiff
open AlgebraicTopology FurtherNotions

namespace ComparisonTheorems.QuadraticLinking

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {τ : SmoothEulerStructure (𝓡 3) M}

/-- The products of a surgery presentation are those on a compact 4-manifold with the given
boundary. -/
theorem exists_filling_of_hasSurgeryProducts
    {a : ℂ} {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1} {p r : ℂ}
    (h : HasSurgeryProducts o τ u p r) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ 4) W) (z : singularChain W (2 + 2)) (j : C(M, W))
      (S : FloerAnalysis.AlmostComplexPair oW) (c : relativeCocycles ℤ W ℤ (∅ : Set W) 2)
      (y : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2),
      Manifold.IsFundamentalCycle oW z ∧ o.IsBoundary j oW ∧
        FloerAnalysis.RestrictsTo (-o) j S.spinC τ ∧ S.IsChernClass (Submodule.Quotient.mk c) ∧
        IsConnectingLift j u y ∧ p = intersection z y.1 y.1 ∧
        r = intersection z y.1 fun s => ((c.1 s : ℤ) : ℂ) := by
  obtain ⟨n, L, W, _, _, _, oW, j, S, c, y, z, ⟨-, T, -, φ, -⟩, hj, hS, hc, hy, hz, hp, hr⟩ := h
  have := Kirby.Trace.t2Space (Kirby.attachingMap T) (Kirby.continuous_attachingMap T)
  exact ⟨W, _, φ.t2Space, φ.compactSpace, _, _, oW, z, j, S, c, y, hz, hj, hS, hc, hy, hp, hr⟩

end ComparisonTheorems.QuadraticLinking
