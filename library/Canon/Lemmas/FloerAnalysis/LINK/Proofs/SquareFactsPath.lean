/-
The facts about a square with extra exponents hold at a regular path.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.MinusSquare
import Canon.Lemmas.FloerAnalysis.LINK.SquareSplitting

/-!
# The square with extra exponents at a regular path

At a regular path of an admissible diagram with a function `M` of the generators whose differences
are `μ - 2 ∑ n_w` the discs of index one are finitely many and non-negative at every point off the
circles, and their pairs between different generators are even.

## Main results

* `FloerAnalysis.Link.squareFacts_of_isMinusRegular`: the three facts.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

variable {D : PointedDiagram}

/-- **The facts at a regular path.** -/
theorem squareFacts_of_isMinusRegular (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hadm : D.IsAdmissible) {J : A.PathsOf} (hreg : D.IsMinusRegular p J.1)
    {M : D.Generator → ℤ}
    (hM : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
      (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) →
          M x - M y = maslovDifference μ nw) :
    SquareFacts D J.1 where
  finite := A.finite_indexOneDiscs_of_sum hp hp' J.2 hreg hadm hM
  nonneg a b φ hne q hq n hn := by
    obtain ⟨-, u, hu, rfl⟩ := hne
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData J.2 hu hq hn
  even x z hxz φ h2 := natCard_brokenPair_eq_zero_of_ne A hp hp' hadm hreg hM hxz h2

end FloerAnalysis.Link
