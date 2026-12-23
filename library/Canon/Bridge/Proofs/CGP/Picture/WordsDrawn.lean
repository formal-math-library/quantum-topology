import Canon.Bridge.Proofs.CGP.Picture.Drawn
import Canon.Bridge.Proofs.CGP.Picture.Slices

/-!
# Words are drawn

The graph of the drawing of the expression of a word is isotopic to a graph drawn by the word.

## Main results

* `CGP.wordsAreDrawn`
-/

open scoped Manifold ContDiff

noncomputable section

namespace CGP

open RibbonSkein.OtherBridge

attribute [local instance] Bridge.weightRibbon

/-- **Words are drawn.** -/
theorem wordsAreDrawn (r : ℕ) [NeZero r] [r.AtLeastTwo] : WordsAreDrawn r :=
  wordsAreDrawn_of_slices fun x =>
    exists_showsFigure_bracketedSlice isPositiveEmbedding_id_euclidean x

end CGP

end
