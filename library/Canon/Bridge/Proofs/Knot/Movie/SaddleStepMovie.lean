import Canon.Bridge.Proofs.Knot.Movie.SaddleFrames
import Canon.Bridge.Proofs.Knot.Movie.SaddleMovie
import Canon.Bridge.Proofs.Knot.Movie.SaddleMovieData
import Canon.Bridge.Proofs.Knot.Movie.SaddleRegular

/-!
# The dressed step of a saddle

A saddle between frames is, up to isotopy relative to the ends, swept out by a relabelling, a
saddle of codes and a relabelling, and these underlie the step.

## Main results

* `Knot.IsSaddleStep.exists_underlies`.
-/

noncomputable section

open Canon.LinkHomology
open scoped Manifold

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- A saddle has the movie of a relabelling, a saddle of codes and a relabelling that underlie
it. -/
theorem IsSaddleStep.exists_underlies (hk : s.kind = .saddle) (hs : IsSaddleStep F G E s) :
    ∃ (T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne) (a c : ℝ)
      (C : Canon.LinkDiagram) (band : C.SaddleBand) (L L' : Canon.Link) (V : C.Drawing L)
      (V' : (C.saddle band).Drawing L') (pre : (X.1.toLinkDiagram X.2).Relabelling C)
      (post : (C.saddle band).Relabelling (Y.1.toLinkDiagram Y.2)),
      E.toSlab.IsIsotopicRelBoundary T ∧ 0 < a ∧ a < c ∧ c < 1 ∧
      T.IsSliceAt a L ∧ T.IsSliceAt c L' ∧
      (Canon.LinkHomology.MovieStep.relabel pre).IsSweptOut T 0 a F.toDrawing V ∧
      (Canon.LinkHomology.MovieStep.saddle C band).IsSweptOut T a c V V' ∧
      (Canon.LinkHomology.MovieStep.relabel post).IsSweptOut T c 1 V' G.toDrawing ∧
      DressedStep.Underlies ⟨C, C.saddle band, pre, .saddle C band, post⟩ s := by
  obtain ⟨e, h, τ, σ, γ, hS, hup, hFout, hGout, hF₂, hG₂⟩ := hs.exists_saddleShape
  obtain ⟨T, M, hiso, hflat⟩ := hS.exists_regular hup
  obtain ⟨T₂, P, Φ, σ', a, c, C, band, L, L', V, V', pre, post, centre, radius, hiso₂, ha, hac, hc,
    hL, hL', hw₁, hw₂, hw₃, hΦ, hΦ', hσ, h0, h1, hσac, hrest, hover, hsub, hpre, hpost, hoff⟩ :=
    hflat.exists_movie F.toDrawing G.toDrawing
  exact ⟨T₂, a, c, C, band, L, L', V, V', pre, post, hiso.trans hiso₂, ha, hac, hc, hL, hL', hw₁,
    hw₂, hw₃, hs.underlies_of_movie hk ha hac hc hL hL' hw₁ hw₃ hΦ hΦ' hσ h0 h1 hσac
      hflat.isClosed hrest hover hsub hpre hpost hoff hF₂ hG₂ (fun k => hFout _) fun l => hGout _⟩

end Knot

end
