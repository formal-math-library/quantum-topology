import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Bridge.Proofs.Knot.Movie.CircleTracks
import Canon.Lemmas.Knot.Cobordism.StepReverse

/-!
# The dressed steps of births and deaths

A birth between frames is, up to isotopy relative to the ends, swept out by a birth of a free
circle and a relabelling, and these underlie the step; a death likewise by a relabelling and a
death.

## Main results

* `Knot.IsBirthStep.exists_underlies`, `Knot.IsDeathStep.exists_underlies`.
-/

noncomputable section

open Canon.LinkHomology
open scoped Manifold

namespace Knot

open Knot.MovieStep

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- A birth has the movie of a birth of a free circle and a relabelling that underlie it. -/
theorem IsBirthStep.exists_underlies (hk : s.kind = .birth) (h : IsBirthStep F G E s) :
    ∃ (T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne) (b : ℝ) (L : Canon.Link)
      (W : (X.1.toLinkDiagram X.2).addCircle.Drawing L)
      (M : (X.1.toLinkDiagram X.2).addCircle.Relabelling (Y.1.toLinkDiagram Y.2)),
      E.toSlab.IsIsotopicRelBoundary T ∧ 0 < b ∧ b < 1 ∧ T.IsSliceAt b L ∧
      (Canon.LinkHomology.MovieStep.birth _).IsSweptOut T 0 b F.toDrawing W ∧
      (Canon.LinkHomology.MovieStep.relabel M).IsSweptOut T b 1 W G.toDrawing ∧
      DressedStep.Underlies ⟨_, _, identityRelabelling _, .birth _, M⟩ s := by
  obtain ⟨T, b, L, W, M, hT, hb0, hb1, hL, hw₁, hw₂, hc, hl⟩ := h.exists_movie
  obtain ⟨hdart, hloop, hld, hdl⟩ := h.relations (fun k => M.crossing k) hc
    (fun k => M.circle (k.castSucc : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1))) hl
  refine ⟨T, b, L, W, M, hT, hb0, hb1, hL, hw₁, hw₂, hk.symm, fun x y => ?_, fun k l => ?_,
    fun k y => iff_of_false (hld _ _) ?_, fun x l => iff_of_false (hdl _ _) ?_⟩
  · refine (hdart x y).trans (and_congr_left' ⟨fun e => ⟨x.1, ⟨x.1, rfl, rfl⟩, e⟩, ?_⟩)
    rintro ⟨d, ⟨d₀, rfl : d₀ = x.1, rfl : d = x.1⟩, e⟩
    exact e
  · refine (hloop k l).trans ⟨fun e => ⟨_, ⟨k, rfl, rfl⟩, e⟩, ?_⟩
    rintro ⟨d, ⟨d₀, rfl : d₀ = k, rfl : d = Fin.castSucc _⟩, e⟩
    exact e
  · rintro (⟨_, -, h'⟩ | ⟨_, ⟨_, -, h'⟩ | ⟨_, h', -⟩, -⟩) <;> exact h'
  · rintro (⟨_, ⟨_, h', -⟩ | ⟨_, -, h'⟩, -⟩ | ⟨_, -, h'⟩) <;> exact h'

/-- A death has the movie of a relabelling and a death of a free circle that underlie it. -/
theorem IsDeathStep.exists_underlies (hk : s.kind = .death) (h : IsDeathStep F G E s) :
    ∃ (T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne) (a : ℝ) (L : Canon.Link)
      (W : (Y.1.toLinkDiagram Y.2).addCircle.Drawing L)
      (M : (X.1.toLinkDiagram X.2).Relabelling (Y.1.toLinkDiagram Y.2).addCircle),
      E.toSlab.IsIsotopicRelBoundary T ∧ 0 < a ∧ a < 1 ∧ T.IsSliceAt a L ∧
      (Canon.LinkHomology.MovieStep.relabel M).IsSweptOut T 0 a F.toDrawing W ∧
      (Canon.LinkHomology.MovieStep.death _).IsSweptOut T a 1 W G.toDrawing ∧
      DressedStep.Underlies ⟨_, _, M, .death _, identityRelabelling _⟩ s := by
  obtain ⟨T, a, L, W, M, hT, ha0, ha1, hL, hw₁, hw₂, hc, hl⟩ := h.exists_movie
  obtain ⟨hdart, hloop, hld, hdl⟩ := h.reverse.relations (fun k => M.crossing.symm k)
    (fun k => by
      have := hc (M.crossing.symm k)
      exact this.symm.trans
        (congrArg G.toDrawing.crossingPoint (M.crossing.apply_symm_apply k)))
    (fun k => M.circle.symm (k.castSucc : Fin ((Y.1.toLinkDiagram Y.2).numFreeCircles + 1))) hl
  refine ⟨T, a, L, W, M, hT, ha0, ha1, hL, hw₁, hw₂, hk.symm, fun x y => ?_, fun k l => ?_,
    fun k y => iff_of_false (hdl _ _) ?_, fun x l => iff_of_false (hld _ _) ?_⟩
  · refine (hdart y x).trans ⟨fun ⟨e, e'⟩ => ⟨⟨y.1, ⟨M.crossing x.1, rfl, ?_⟩, rfl⟩, e'.symm⟩, ?_⟩
    · exact (Equiv.eq_symm_apply _).1 e |>.symm
    · rintro ⟨⟨d, ⟨d₀, rfl : d₀ = M.crossing x.1, rfl : d = M.crossing x.1⟩,
        e : y.1 = M.crossing x.1⟩, e'⟩
      exact ⟨(Equiv.eq_symm_apply _).2 e.symm, e'.symm⟩
  · refine (hloop l k).trans ⟨fun e => ⟨l, ⟨M.circle k, rfl, (Equiv.eq_symm_apply _).1 e⟩, rfl⟩, ?_⟩
    rintro ⟨d, ⟨d₀, rfl : d₀ = M.circle k, e⟩, rfl : l = d⟩
    exact (Equiv.eq_symm_apply _).2 e
  · rintro (⟨_, -, h'⟩ | ⟨_, ⟨_, -, h'⟩ | ⟨_, h', -⟩, -⟩) <;> exact h'
  · rintro (⟨_, ⟨_, h', -⟩ | ⟨_, -, h'⟩, -⟩ | ⟨_, -, h'⟩) <;> exact h'

end Knot

end
