/-
Ribbon concordances of knots with a given number of saddles, and Sarkar's ribbon distance.
-/
import Canon.Knot.Concordance
import Canon.Lemmas.Knot.Concordance.MorseHeight
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# The ribbon distance

A ribbon concordance is a concordance on which the height is a Morse function without local
maxima.  Sarkar's ribbon distance of two knots is the least `k` for which the knots are joined by
a chain of ribbon concordances, each in either direction and each with at most `k` saddles.

Concordances are maps of the plane, periodic in the first variable, as for `Knot.Concordant`; a
critical point is counted once in each period.

## Main definitions

* `Knot.IsRibbonConcordanceWith K₀ K₁ F k`: `F` is a ribbon concordance from `K₀` to `K₁` with
  exactly `k` saddles.
* `Knot.ribbonDistance K K'`: the ribbon distance.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `F` is a ribbon concordance from the knot `K₀` to the knot `K₁` with exactly `k`
saddles: it is a concordance, every critical point of its height is non-degenerate and none is a
maximum, and exactly `k` of the critical points with first parameter in `[0, 2π)` are saddles.

See more: jmz-knot-cobordisms-bridge p.5
See more: jmz-knot-cobordisms-bridge p.18
Convention: the annulus is parametrized, a product near its ends, as for `Knot.Concordant`; the direction matters, births and saddles only on the way from `K₀`; critical values may coincide; the ambient manifold is arbitrary, the source's being the 3-sphere. -/
def IsRibbonConcordanceWith (K₀ K₁ : Link I M 1) (F : ℝ × ℝ → M × ℝ) (k : ℕ) : Prop :=
  IsConcordance K₀ K₁ F ∧
    (∀ r, fderiv ℝ (fun q => (F q).2) r = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2) r) ∧
        ¬ IsMaxAt (fun q => (F q).2) r) ∧
    {r : ℝ × ℝ | r.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ IsSaddleAt (fun q => (F q).2) r}.encard = k

/-- Sarkar's ribbon distance `d_r(K, K')`: the least `k` for which there is a finite sequence of
knots from `K` to `K'` such that each two consecutive ones are joined by a ribbon concordance, in
either direction, with at most `k` saddles; it is `⊤` when there is no such sequence for any `k`.

See more: jmz-knot-cobordisms-bridge p.18
Convention: the sequence may consist of the single knot `K = K'`; parametrized knots, so isotopic knots are at distance `0` through a ribbon concordance without critical points; `⊤` for knots that are not concordant. -/
noncomputable def ribbonDistance (K K' : Link I M 1) : ℕ∞ :=
  sInf (((↑) : ℕ → ℕ∞) '' {k : ℕ | Relation.ReflTransGen
    (fun L L' => ∃ F, ∃ b ∈ Set.Iic k,
      IsRibbonConcordanceWith L L' F b ∨ IsRibbonConcordanceWith L' L F b) K K'})

end Knot
