import Canon.Bridge.Proofs.BarNatan.SaddleReading
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepMovie

/-!
# Saddles have their values

Up to an isotopy relative to the ends the cobordism of a saddle step has a movie of a relabelling,
a saddle and a relabelling with the relations of the step, so the map of every reading of the step
is its value.

## Main results

* `Knot.IsSaddleStep.isStepValue`.
-/

noncomputable section

open Canon.LinkHomology (DressedStep)
open scoped Manifold

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The map of every reading of a saddle is the value of its cobordism. -/
theorem IsSaddleStep.isStepValue (hk : s.kind = .saddle) (hs : IsSaddleStep F G E s)
    {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)} (hμ : μ.Underlies s) :
    MovieStep.IsStepValue μ F G E := by
  obtain ⟨T, a, c, C, band, L, L', V, V', pre, post, hT, ha, hac, hc, hL, hL', hw₁, hw₂, hw₃,
    hν⟩ := hs.exists_underlies hk
  exact MovieStep.isStepValue_of_saddle_movie hk hT band pre post V V' ha hac hc hL hL' hw₁ hw₂
    hw₃ hν hμ

end Knot

end
