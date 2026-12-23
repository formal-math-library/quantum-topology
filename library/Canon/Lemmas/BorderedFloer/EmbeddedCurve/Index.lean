/-
The index of an embedded curve.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link

/-!
# The index of an embedded curve

The embedded index is a number of a domain and a sequence of sets of chords. When an embedded curve
has this domain and these chords, it is the index that belongs to the source of the curve.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve.embeddedIndex_eq`
-/

open HeegaardFloer
open scoped Manifold

namespace BorderedFloer.AnalyticBorderedDiagram

/-- `BorderedFloer.AnalyticBorderedDiagram.embeddedIndex` of the domain `B` and the chords of an
embedded curve with source `S` is the expected dimension `g - χ(S) + 2 e(B) + |ρs|` of the curves
with this source. -/
theorem IsEmbeddedCurve.embeddedIndex_eq {k : ℕ} {Z : PointedMatchedCircle k}
    {H : AnalyticBorderedDiagram Z} {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set S} {u : S → H.Surface}
    {v : S → ℂ} {n : H.Surface → ℤ} {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hJ : J ∈ H.admissibleStructures)
    (hn : H.IsDomain u n) :
    H.embeddedIndex x y n ρs =
      H.genus - AlgebraicTopology.eulerCharacteristic S + 2 * H.eulerMeasure n + ρs.length := by
  rw [((isEmbeddedCurve_iff hJ hn).1 h).2.2, embeddedCharacteristic, embeddedIndex]
  ring

end BorderedFloer.AnalyticBorderedDiagram
