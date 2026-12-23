import Canon.Bridge.Proofs.BarNatan.CircleReading
import Canon.Bridge.Proofs.BarNatan.DressedMovie
import Canon.Bridge.Proofs.BarNatan.SaddlePieces

/-!
# Every reading of a saddle has the value

A movie of a relabelling, a saddle and a relabelling for one reading of a saddle between codes is
one for every other reading, after pulling the drawings back along the correspondence of the
readings.  So the map of every reading is the value.

## Main results

* `Knot.MovieStep.isStepValue_of_saddle_movie`.
-/

noncomputable section

open Canon Canon.BarNatan Canon.LinkHomology
open scoped Manifold

namespace Knot.MovieStep

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {s : MovieStep X Y}
  {E : LinkCobordism F.link G.link}
  {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}

/-- The map of every reading of a saddle is the value of a cobordism with the movie of one
reading. -/
theorem isStepValue_of_saddle_movie (hk : s.kind = .saddle)
    (hT : E.toSlab.IsIsotopicRelBoundary T) {D : Canon.LinkDiagram} (b : D.SaddleBand)
    (pre : (X.1.toLinkDiagram X.2).Relabelling D)
    (post : (D.saddle b).Relabelling (Y.1.toLinkDiagram Y.2)) {a c : ℝ} {L L' : Canon.Link}
    (V : D.Drawing L) (V' : (D.saddle b).Drawing L') (ha : 0 < a) (hac : a < c) (hc : c < 1)
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt c L')
    (hw₁ : (Canon.LinkHomology.MovieStep.relabel pre).IsSweptOut T 0 a F.toDrawing V)
    (hw₂ : (Canon.LinkHomology.MovieStep.saddle D b).IsSweptOut T a c V V')
    (hw₃ : (Canon.LinkHomology.MovieStep.relabel post).IsSweptOut T c 1 V' G.toDrawing)
    (hν : DressedStep.Underlies ⟨D, D.saddle b, pre, .saddle D b, post⟩ s)
    {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)} (hμ : μ.Underlies s) :
    IsStepValue μ F G E := by
  obtain ⟨E₀, E₁, pre', step, post'⟩ := μ
  cases step with
  | saddle _ b' =>
    obtain ⟨hcr, hend, hside, hkeep⟩ := DressedStep.band_reading (hν.stepRel_eq hμ)
    set R := LinkDiagram.Relabelling.between pre pre'
    set R' := LinkDiagram.Relabelling.betweenSources post post'
    have hw₂' : (Canon.LinkHomology.MovieStep.saddle E₀ b').IsSweptOut T a c (V.pullback R)
        (V'.pullback R') :=
      Canon.LinkCobordism.IsSaddlePiece.pullback hw₂ R R' hcr hend hside hkeep
    have hw₁' : (Canon.LinkHomology.MovieStep.relabel pre').IsSweptOut T 0 a F.toDrawing
        (V.pullback R) :=
      hw₁.pullback_target R pre' (fun x => LinkDiagram.Relabelling.crossing_between pre pre' x)
        (fun k => LinkDiagram.Relabelling.circle_between pre pre' k)
    have hw₃' : (Canon.LinkHomology.MovieStep.relabel post').IsSweptOut T c 1 (V'.pullback R')
        G.toDrawing :=
      hw₃.pullback_source R' post'
        (fun x => (LinkDiagram.Relabelling.crossing_betweenSources post post' x).symm)
        (fun k => (LinkDiagram.Relabelling.circle_betweenSources post post' k).symm)
    exact isStepValue_of_movie hT ⟨E₀, E₀.saddle b', pre', .saddle E₀ b', post'⟩ (V.pullback R)
      (V'.pullback R') ha hac hc hL hL' hw₁' hw₂' hw₃'
  | _ => exact absurd (hμ.1.trans hk) (by simp [Canon.LinkHomology.MovieStep.codeKind])

end Knot.MovieStep

end
