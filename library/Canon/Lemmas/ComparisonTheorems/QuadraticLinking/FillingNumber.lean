/-
The number of a 4-manifold with given boundary does not depend on the 4-manifold.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.ChernClass
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Gluing
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.ReversedPair
import Canon.Lemmas.HeegaardFloer.Reversal.Restriction
import Canon.Lemmas.Manifold.OrientedBoundaryReverse

/-!
# The number of a filling

Let a framed closed connected oriented 3-manifold bound two 4-manifolds with complex spin structures
that have one restriction, and let `y` and `y'` lift the coboundary of one class of `H¹(M; ℂ/ℤ)`.
The first 4-manifold and the reversed second one make a closed 4-manifold with a complex spin
structure, whose first Chern class is characteristic.  So the numbers `y · y - y · c` of the two
4-manifolds differ by an even integer.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_products_sub_eq_two_mul`.
-/

open AlgebraicTopology FurtherNotions
open scoped Manifold ContDiff

namespace ComparisonTheorems.QuadraticLinking

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {j : C(M, W)}
  {W' : Type} [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
  [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
  {oW' : Manifold.Orientation (𝓡∂ 4) W'} {j' : C(M, W')}

/-- **The number `y · y - y · c` of a filling** of a framed closed connected oriented 3-manifold is
determined modulo two by the restriction of the complex spin structure and by the class of
`H¹(M; ℂ/ℤ)` whose coboundary `y` lifts. -/
theorem exists_products_sub_eq_two_mul
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : FloerAnalysis.IsPositiveFrame o e) {τ : SmoothEulerStructure (𝓡 3) M}
    {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1}
    (hj : o.IsBoundary j oW) {z : singularChain W (2 + 2)} (hz : Manifold.IsFundamentalCycle oW z)
    {S : FloerAnalysis.AlmostComplexPair oW} (hS : FloerAnalysis.RestrictsTo (-o) j S.spinC τ)
    {c : relativeCocycles ℤ W ℤ (∅ : Set W) 2} (hc : S.IsChernClass (Submodule.Quotient.mk c))
    {y : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2} (hy : IsConnectingLift j u y)
    (hj' : o.IsBoundary j' oW') {z' : singularChain W' (2 + 2)}
    (hz' : Manifold.IsFundamentalCycle oW' z') {S' : FloerAnalysis.AlmostComplexPair oW'}
    (hS' : FloerAnalysis.RestrictsTo (-o) j' S'.spinC τ)
    {c' : relativeCocycles ℤ W' ℤ (∅ : Set W') 2} (hc' : S'.IsChernClass (Submodule.Quotient.mk c'))
    {y' : relativeCocycles ℂ W' ℂ ((𝓡∂ 4).boundary W') 2} (hy' : IsConnectingLift j' u y') :
    ∃ m : ℤ,
      (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 y.1) z -
          Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 fun s => ((c.1 s : ℤ) : ℂ)) z) -
        (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y'.1 y'.1) z' -
          Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y'.1 fun s => ((c'.1 s : ℤ) : ℂ)) z') = 2 * m := by
  have := Manifold.metrizableSpace (𝓡 3) M
  have h1 := hS.neg
  have h2 := hS'.neg
  rw [Manifold.Orientation.neg_neg] at h1 h2
  obtain ⟨T, hT, hTc⟩ := exists_reversed_pair hj' S' h2
  obtain ⟨X, R, d, n, w, hR, hw, h⟩ := exists_closed_products_of_isPositiveFrame he hj
    (k := j') (oV := -oW') hj'.reverse h1 hT hc (hTc _ hc') hy hy' hz hz'.neg
  obtain ⟨m, hm⟩ := even_self_sub_chernClass X R hR n hw
  refine ⟨m, ?_⟩
  rw [hm, map_neg, map_neg] at h
  push_cast at h
  linear_combination -h

end ComparisonTheorems.QuadraticLinking
