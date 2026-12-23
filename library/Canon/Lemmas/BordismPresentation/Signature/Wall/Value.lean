/-
Values of supported cocycles on fundamental chains.
-/
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.Manifold.LocalCycle
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SupportedCocycle

/-!
# Values of supported cocycles

The values of real cocycles with compact support in the interior of an oriented manifold.

## Main result

* `BordismPresentation.SignatureLayer.linearCombination_eq_of_forall_isLocalCycleAt`.
-/

open Module AlgebraicTopology
open scoped Manifold

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A cocycle supported in a compact set `K` of interior points has the same value on all chains
with boundary off `K` which represent the orientation at the points of `K`. -/
theorem linearCombination_eq_of_forall_isLocalCycleAt {o : Manifold.Orientation I M} {n : ℕ}
    (hn : finrank ℝ E = n) {K : Set M} (hK : IsCompact K) (hKi : ∀ x ∈ K, I.IsInteriorPoint x)
    {z z' : singularChain M n}
    (hz : singularChainBoundary M n z ∈ singularChainsIn M Kᶜ (n - 1))
    (hz' : singularChainBoundary M n z' ∈ singularChainsIn M Kᶜ (n - 1))
    (h : ∀ x ∈ K, Manifold.IsLocalCycleAt o z x) (h' : ∀ x ∈ K, Manifold.IsLocalCycleAt o z' x)
    {Φ : singularCochain M ℝ n} (hΦ : singularCoboundary ℝ M ℝ n Φ = 0)
    (hΦK : IsVanishingOn Φ Kᶜ) :
    Finsupp.linearCombination ℤ Φ z = Finsupp.linearCombination ℤ Φ z' :=
  Manifold.linearCombination_eq_of_forall_isLocalCycleAt hn hK hKi hz hz' h h' hΦ hΦK

end BordismPresentation.SignatureLayer
