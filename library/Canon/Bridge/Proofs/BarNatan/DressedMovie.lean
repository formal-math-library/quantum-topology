import Canon.BarNatan.MovieMap.Proofs.Euler
import Canon.Bridge.Proofs.BarNatan.ShownStep

/-!
# The value of a relabelling, a step and a relabelling

A cobordism between frames that is, up to isotopy, a movie of a relabelling, a step and a
relabelling has the value of that dressed step.

## Main results

* `Knot.MovieStep.isStepValue_of_movie`.
-/

noncomputable section

open CategoryTheory Canon Canon.BarNatan Canon.LinkHomology
open scoped Manifold

namespace Knot.MovieStep

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {s : MovieStep X Y}
  {E : LinkCobordism F.link G.link}
  {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
  (hT : E.toSlab.IsIsotopicRelBoundary T)
  (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)) {a b : ℝ}
  {L L' : Canon.Link} (V : μ.source.Drawing L) (V' : μ.target.Drawing L') (ha : 0 < a) (hab : a < b)
  (hb : b < 1) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
  (hw₁ : (Canon.LinkHomology.MovieStep.relabel μ.pre).IsSweptOut T 0 a F.toDrawing V)
  (hw₂ : μ.step.IsSweptOut T a b V V')
  (hw₃ : (Canon.LinkHomology.MovieStep.relabel μ.post).IsSweptOut T b 1 V' G.toDrawing)

include hT ha hab hb hL hL' hw₁ hw₂ hw₃

/-- The movie of a dressed step gives its map as the value. -/
theorem isStepValue_of_movie : IsStepValue μ F G E := by
  obtain ⟨φ, hφ⟩ := (Canon.LinkHomology.MovieStep.relabel μ.pre).exists_isFormalStepMap ℤ
    F.toDrawing.isPlanar_ofLinkDiagram V.isPlanar_ofLinkDiagram
  obtain ⟨χ, hχ⟩ :=
    μ.step.exists_isFormalStepMap ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram
  obtain ⟨ψ, hψ⟩ := (Canon.LinkHomology.MovieStep.relabel μ.post).exists_isFormalStepMap ℤ
    V'.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram
  refine ⟨(toKobUpToSign ℤ).map (φ ≫ χ ≫ ψ),
    ⟨windingColour ⟨L, _, V⟩, windingColour ⟨L', _, V'⟩,
      hw₁.compat_windingColour ha (Set.Icc_subset_Icc_right (hab.trans hb).le) T.slice_zero hL,
      hw₂.compat_windingColour hab (Set.Icc_subset_Icc ha.le hb.le) hL hL',
      hw₃.compat_windingColour hb (Set.Icc_subset_Icc_left (ha.trans hab).le) hL' T.slice_one⟩,
    ⟨V.isPlanar_ofLinkDiagram, V'.isPlanar_ofLinkDiagram, φ, χ, ψ, hφ, hχ, hψ, rfl⟩, ?_⟩
  refine ⟨T, (((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ ha hL hw₁).cons _ hab hL'
    hw₂).cons _ hb T.slice_one hw₃, φ ≫ χ ≫ ψ, hT, ?_, rfl⟩
  refine (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
    ⟨V'.isPlanar_ofLinkDiagram, φ ≫ χ, ψ, ?_, hψ, (Category.assoc _ _ _).symm⟩
  refine (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
    ⟨V.isPlanar_ofLinkDiagram, φ, χ, ?_, hχ, rfl⟩
  refine (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
    ⟨F.toDrawing.isPlanar_ofLinkDiagram, 𝟙 _, φ, ?_, hφ, (Category.id_comp _).symm⟩
  rw [Movie.IsFormalMovieMap]

end Knot.MovieStep

end
