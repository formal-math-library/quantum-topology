/-
The ends of one-dimensional spaces of embedded curves, known from their images.
-/
import Canon.BorderedFloer.CurveEnds
import Canon.Lemmas.BorderedFloer.EmbeddedCurve

/-!
# Ends of spaces of images of curves

The four kinds of ends of a one-dimensional space of embedded curves, with the curves given by
their images up to translation.

## Main definitions

* `BorderedFloer.AnalyticBorderedDiagram.imageStoryEnds`,
  `BorderedFloer.AnalyticBorderedDiagram.imageJoinEnds`,
  `BorderedFloer.AnalyticBorderedDiagram.imageShuffleEnds`,
  `BorderedFloer.AnalyticBorderedDiagram.imageCollisionEnds`: the ends.
-/

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
  (J : H.StructureFamily) (x y : H.Generator) (n : H.Surface → ℤ)
  (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))

/-- The two-story ends: a generator `w`, a cut of `ρs` after `l` sets, and the images of a curve of
index one from `x` to `w` with the first `l` sets and of one from `w` to `y` with the others, their
classes adding up to that of the space. -/
def imageStoryEnds : Set ({w : Set H.Surface // H.IsGenerator w} × ℕ ×
    Set (Set (H.Surface × ℂ)) × Set (Set (H.Surface × ℂ))) :=
  {e | e.2.1 ≤ ρs.length ∧ ∃ n₁ n₂ : H.Surface → ℤ,
    (∀ a ∉ H.alphaSet ∪ H.betaSet, n₁ a + n₂ a = n a) ∧
      H.embeddedIndex x e.1 n₁ (ρs.take e.2.1) = 1 ∧
      H.embeddedIndex e.1 y n₂ (ρs.drop e.2.1) = 1 ∧
      e.2.2.1 ∈ H.imageModuliSpace J x e.1 n₁ (ρs.take e.2.1) ∧
      e.2.2.2 ∈ H.imageModuliSpace J e.1 y n₂ (ρs.drop e.2.1)}

/-- The join curve ends: a level, a weak splitting of its set of chords, and the image of a curve
of index one with the chords so changed. -/
def imageJoinEnds : Set (ℕ × Finset (Fin (4 * k) × Fin (4 * k)) × Set (Set (H.Surface × ℂ))) :=
  {e | ∃ h : e.1 < ρs.length, IsWeakSplitting ρs[e.1] e.2.1 ∧
    H.embeddedIndex x y n (ρs.set e.1 e.2.1) = 1 ∧
      e.2.2 ∈ H.imageModuliSpace J x y n (ρs.set e.1 e.2.1)}

/-- The odd shuffle curve ends: a level, a weak shuffle of its set of chords, and the image of a
curve of index one with the chords so changed. -/
def imageShuffleEnds : Set (ℕ × Finset (Fin (4 * k) × Fin (4 * k)) × Set (Set (H.Surface × ℂ))) :=
  {e | ∃ h : e.1 < ρs.length, IsWeakShuffle ρs[e.1] e.2.1 ∧
    H.embeddedIndex x y n (ρs.set e.1 e.2.1) = 1 ∧
      e.2.2 ∈ H.imageModuliSpace J x y n (ρs.set e.1 e.2.1)}

/-- The collisions of neighbouring levels: the images of the curves of index one with the two sets
of chords replaced by their join. -/
def imageCollisionEnds : Set (ℕ × Set (Set (H.Surface × ℂ))) :=
  {e | ∃ h : e.1 + 1 < ρs.length,
    let ρ := ρs[e.1]
    let σ := ρs[e.1 + 1]
    let ρs' := ρs.take e.1 ++ joinChordSets ρ σ :: ρs.drop (e.1 + 2)
    (joinChordSets ρ σ).card + (composablePairs ρ σ).card = ρ.card + σ.card ∧
      H.embeddedIndex x y n ρs' = 1 ∧ e.2 ∈ H.imageModuliSpace J x y n ρs'}

end BorderedFloer.AnalyticBorderedDiagram
