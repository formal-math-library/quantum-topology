/-
There are clocks that show all first order changes of a regular disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.ClockFunction
import Canon.Lemmas.FloerAnalysis.GenericCurves.KernelClocks
import Canon.Lemmas.FloerAnalysis.GenericCurves.RegularDisc

/-!
# The clocks of a regular disc

## Main result

* `FloerAnalysis.GenericCurves.RegularDisc.exists_areClocks`
-/

open Complex FloerAnalysis.TR HeegaardFloer Manifold Metric Set SymmetricProductSpace
open scoped ENNReal

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : Fin g → Circle → S} {z : S}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {n : ℕ}

/-- **The clocks of a regular disc**: there are `n` clocks that show all first order changes of the
disc, where `n` is the dimension of the kernel of the linearised equation. -/
theorem RegularDisc.exists_areClocks (D : RegularDisc p a b z x y u n) {K : Set S}
    (hK : IsClosed K) (hx : (points x).Nodup) (hxK : ∀ s ∈ points x, s ∉ K) :
    ∃ C : Fin n → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K, D.AreClocks C := by
  have := D.finiteDimensional
  obtain ⟨φ, c, r, α, β, e, h, h1⟩ := exists_clocks D.two_lt D.ne_top D.isWhitneyDisk D.isDiscChart
    D.isStripCoeff D.isSmoothUpToBoundary D.hasExponentialEnds D.isSectionOf hx hK hxK D.finrank_eq
  choose k hk using fun i => (h i).exists_weight (fun ζ hζ => (contMDiffAt_stripForm
    D.isHolomorphicDisk ((h i).tsupport_subset hζ.1)).continuousAt.continuousWithinAt) (e i)
  exact ⟨fun i => ⟨φ i, c i, r i, α i, β i, e i, k i, h i, (hk i).1, (hk i).2.1, (hk i).2.2,
    exists_clock_ne_zero D.isDiscChart D.isSectionOf D.finrank_eq h h1 i⟩, h1⟩

end FloerAnalysis.GenericCurves
