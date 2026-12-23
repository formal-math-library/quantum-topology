/-
Sums of multiplicities over the four quarters at a crossing of a bordered diagram.
-/
import Canon.BorderedFloer.HolomorphicCurves

/-!
# Quadrant sums

For multiplicities that are constant on regions, the sum over the quarters at a crossing, read in
any crossing chart, is four times the point measure there.
-/

open Set HeegaardFloer

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The four regions at the crossing `a` have multiplicities with sum `m`, so `m` is four times
the average multiplicity at `a`. -/
def HasQuadrantSum (n : H.Surface → ℤ) (a : H.Surface) (m : ℤ) : Prop :=
  ∃ c, Manifold3.IsCrossingChart univ H.alphaSet H.betaSet a c ∧
    ∃ q : ZMod 4 → H.Surface, (∀ j, q j ∈ cornerSet c j) ∧ ∑ j, n (q j) = m

end BorderedFloer.AnalyticBorderedDiagram
