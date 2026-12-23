/-
A reading of an elementary cobordism with both values.
-/
import Canon.Bridge.Proofs.BarNatan.DressedMovie
import Canon.Bridge.Proofs.BarNatan.RealizedValue
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MovieValue
import Canon.Bridge.Proofs.Knot.Movie.Circle
import Canon.Bridge.Proofs.Knot.Movie.Isotopy
import Canon.Bridge.Proofs.Knot.Movie.ReidemeisterTracks
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepMovie
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MoveExistence

/-!
# A reading with the formal and the disoriented value

An elementary cobordism between frames is, up to isotopy, swept out by a relabelling, a step of
codes and a relabelling.  The formal maps of these give its formal value and the disoriented maps
its disoriented one.

## Main results

* `Knot.MovieStep.HasBothValues`, `Knot.MovieStep.IsRealizedBy.exists_hasBothValues`.
-/

noncomputable section

open CategoryTheory Canon Canon.LinkHomology Canon.ClarkMorrisonWalker
open scoped Manifold

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}
  {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}

namespace MovieStep

/-- A dressed step has its points off the bigon, the formal value of the cobordism as its formal
map, and disoriented maps whose composite is the disoriented value. -/
def HasBothValues (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)) (F : Frame X)
    (G : Frame Y) (E : LinkCobordism F.link G.link) : Prop :=
  μ.HasOuterPoints ∧ IsStepValue μ F G E ∧ ∃ φ χ ψ,
    (Canon.LinkHomology.MovieStep.relabel μ.pre).IsDisorientedStepMap
      (h := isSquareZero GaussianInt gaussianUnitI (X.1.toLinkDiagram X.2))
      (h' := isSquareZero GaussianInt gaussianUnitI μ.source) φ ∧
    μ.step.IsDisorientedStepMap (h := isSquareZero GaussianInt gaussianUnitI μ.source)
      (h' := isSquareZero GaussianInt gaussianUnitI μ.target) χ ∧
    (Canon.LinkHomology.MovieStep.relabel μ.post).IsDisorientedStepMap
      (h := isSquareZero GaussianInt gaussianUnitI μ.target)
      (h' := isSquareZero GaussianInt gaussianUnitI (Y.1.toLinkDiagram Y.2)) ψ ∧
    E.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
      ((HomotopyCategory.quotient _ _).map (φ ≫ χ ≫ ψ))

variable (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
  (hT : E.toSlab.IsIsotopicRelBoundary T)

include hT

/-- A step swept out between drawings matched with those of the frames has both values. -/
theorem hasBothValues_of_sweptOut (V : μ.source.Drawing F.link.toPeriodOne)
    (V' : μ.target.Drawing G.link.toPeriodOne)
    (h₀ : F.toDrawing.IsMatched V μ.pre.crossing μ.pre.circle)
    (h₁ : V'.IsMatched G.toDrawing μ.post.crossing μ.post.circle)
    (hw : μ.step.IsSweptOut T 0 1 V V') : HasBothValues μ F G E := by
  obtain ⟨χ, hχ, -⟩ := exists_isDisorientedStepMap_of_isMovieStep ⟨_, _, V⟩ ⟨_, _, V'⟩
    (isSquareZero GaussianInt gaussianUnitI μ.source)
    (isSquareZero GaussianInt gaussianUnitI μ.target) μ.step
    ⟨_, _, T, 0, 1, zero_lt_one, subset_rfl, T.slice_zero, T.slice_one, hw⟩
  obtain ⟨φ, hφ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel μ.pre
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  obtain ⟨ψ, hψ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel μ.post
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  exact ⟨μ.hasOuterPoints_of_isSweptOut hw, isStepValue_of_sweptOut hT μ V V' h₀ h₁ hw,
    φ, χ, ψ, hφ, hχ, hψ, isDisorientedValue_of_sweptOut μ hφ hχ hψ hT V V' h₀ h₁ hw⟩

/-- A movie of a relabelling, a step and a relabelling has both values. -/
theorem hasBothValues_of_movie {a b : ℝ} {L L' : Canon.Link} (V : μ.source.Drawing L)
    (V' : μ.target.Drawing L') (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    (hw₁ : (Canon.LinkHomology.MovieStep.relabel μ.pre).IsSweptOut T 0 a F.toDrawing V)
    (hw₂ : μ.step.IsSweptOut T a b V V')
    (hw₃ : (Canon.LinkHomology.MovieStep.relabel μ.post).IsSweptOut T b 1 V' G.toDrawing) :
    HasBothValues μ F G E := by
  obtain ⟨χ, hχ, -⟩ := exists_isDisorientedStepMap_of_isMovieStep ⟨_, _, V⟩ ⟨_, _, V'⟩
    (isSquareZero GaussianInt gaussianUnitI μ.source)
    (isSquareZero GaussianInt gaussianUnitI μ.target) μ.step
    ⟨_, _, T, a, b, hab, Set.Icc_subset_Icc ha.le hb.le, hL, hL', hw₂⟩
  obtain ⟨φ, hφ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel μ.pre
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  obtain ⟨ψ, hψ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel μ.post
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  exact ⟨μ.hasOuterPoints_of_isSweptOut hw₂,
    isStepValue_of_movie hT μ V V' ha hab hb hL hL' hw₁ hw₂ hw₃, φ, χ, ψ, hφ, hχ, hψ,
    isDisorientedValue_of_movie μ hφ hχ hψ hT V V' ha hab hb hL hL' hw₁ hw₂ hw₃⟩

omit μ

/-- A birth or a step followed by a relabelling has both values. -/
theorem hasBothValues_of_step_relabel {D : Canon.LinkDiagram}
    (step : Canon.LinkHomology.MovieStep (X.1.toLinkDiagram X.2) D)
    (M : D.Relabelling (Y.1.toLinkDiagram Y.2)) {b : ℝ} {L : Canon.Link} (W : D.Drawing L)
    (hb0 : 0 < b) (hb1 : b < 1) (hL : T.IsSliceAt b L)
    (hw₁ : step.IsSweptOut T 0 b F.toDrawing W)
    (hw₂ : (Canon.LinkHomology.MovieStep.relabel M).IsSweptOut T b 1 W G.toDrawing) :
    HasBothValues ⟨_, D, identityRelabelling _, step, M⟩ F G E := by
  have h₀ : F.toDrawing.IsMatched F.toDrawing
      (identityRelabelling (X.1.toLinkDiagram X.2)).crossing
      (identityRelabelling (X.1.toLinkDiagram X.2)).circle := ⟨fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨χ, hχ, -⟩ := exists_isDisorientedStepMap_of_isMovieStep
    ⟨_, _, F.toDrawing⟩ ⟨_, _, W⟩
    (isSquareZero GaussianInt gaussianUnitI (X.1.toLinkDiagram X.2))
    (isSquareZero GaussianInt gaussianUnitI D) step
    ⟨_, _, T, 0, b, hb0, Set.Icc_subset_Icc_right hb1.le, T.slice_zero, hL, hw₁⟩
  obtain ⟨φ, hφ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    (identityRelabelling (X.1.toLinkDiagram X.2))
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  obtain ⟨ψ, hψ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel M
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  obtain ⟨φ₀, hφ₀⟩ := exists_isFormalStepMap_relabel ℤ F.toDrawing.isPlanar_ofLinkDiagram
    F.toDrawing.isPlanar_ofLinkDiagram (identityRelabelling (X.1.toLinkDiagram X.2))
  obtain ⟨χ₀, hχ₀⟩ := step.exists_isFormalStepMap ℤ F.toDrawing.isPlanar_ofLinkDiagram
    W.isPlanar_ofLinkDiagram
  obtain ⟨ψ₀, hψ₀⟩ := exists_isFormalStepMap_relabel ℤ W.isPlanar_ofLinkDiagram
    G.toDrawing.isPlanar_ofLinkDiagram M
  refine ⟨DressedStep.hasOuterPoints_of_isSweptOut ⟨_, D, identityRelabelling _, step, M⟩ hw₁,
    ⟨_, ⟨windingColour ⟨_, _, F.toDrawing⟩, windingColour ⟨L, D, W⟩,
        windingColour_of_isMatched _ h₀,
        hw₁.compat_windingColour hb0 (Set.Icc_subset_Icc_right hb1.le) T.slice_zero hL,
        hw₂.compat_windingColour hb1 (Set.Icc_subset_Icc_left hb0.le) hL T.slice_one⟩,
      ⟨_, _, φ₀, χ₀, ψ₀, hφ₀, hχ₀, hψ₀, rfl⟩, ?_⟩, φ, χ, ψ, hφ, hχ, hψ, ?_⟩
  · rw [Canon.LinkHomology.eq_id_of_isFormalStepMap_relabel _ rfl rfl hφ₀, Category.id_comp]
    refine ⟨T, ((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ hb0 hL hw₁).cons
      _ hb1 T.slice_one hw₂, χ₀ ≫ ψ₀, hT, ?_, rfl⟩
    exact (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
      ⟨W.isPlanar_ofLinkDiagram, χ₀, ψ₀, (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
        ⟨F.toDrawing.isPlanar_ofLinkDiagram, 𝟙 _, χ₀, by rw [Movie.IsFormalMovieMap],
          hχ₀, (Category.id_comp χ₀).symm⟩, hψ₀, rfl⟩
  · rw [Canon.LinkHomology.eq_id_of_isDisorientedStepMap_relabel _ rfl rfl hφ, Category.id_comp]
    refine ⟨T, ((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ hb0 hL hw₁).cons
      _ hb1 T.slice_one hw₂, χ ≫ ψ, hT, ?_, rfl⟩
    unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
    refine ⟨_, χ, ψ, ?_, hψ, rfl⟩
    unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
    refine ⟨_, 𝟙 _, χ, ?_, hχ, (Category.id_comp _).symm⟩
    unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
    rfl

/-- A relabelling followed by a step has both values. -/
theorem hasBothValues_of_relabel_step {D : Canon.LinkDiagram}
    (M : (X.1.toLinkDiagram X.2).Relabelling D)
    (step : Canon.LinkHomology.MovieStep D (Y.1.toLinkDiagram Y.2)) {a : ℝ} {L : Canon.Link}
    (W : D.Drawing L) (ha0 : 0 < a) (ha1 : a < 1) (hL : T.IsSliceAt a L)
    (hw₁ : (Canon.LinkHomology.MovieStep.relabel M).IsSweptOut T 0 a F.toDrawing W)
    (hw₂ : step.IsSweptOut T a 1 W G.toDrawing) :
    HasBothValues ⟨D, _, M, step, identityRelabelling _⟩ F G E := by
  have h₁ : G.toDrawing.IsMatched G.toDrawing
      (identityRelabelling (Y.1.toLinkDiagram Y.2)).crossing
      (identityRelabelling (Y.1.toLinkDiagram Y.2)).circle := ⟨fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨χ, hχ, -⟩ := exists_isDisorientedStepMap_of_isMovieStep
    ⟨_, _, W⟩ ⟨_, _, G.toDrawing⟩
    (isSquareZero GaussianInt gaussianUnitI D)
    (isSquareZero GaussianInt gaussianUnitI (Y.1.toLinkDiagram Y.2)) step
    ⟨_, _, T, a, 1, ha1, Set.Icc_subset_Icc_left ha0.le, hL, T.slice_one, hw₂⟩
  obtain ⟨φ, hφ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel M
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  obtain ⟨ψ, hψ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    (identityRelabelling (Y.1.toLinkDiagram Y.2))
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  obtain ⟨φ₀, hφ₀⟩ := exists_isFormalStepMap_relabel ℤ F.toDrawing.isPlanar_ofLinkDiagram
    W.isPlanar_ofLinkDiagram M
  obtain ⟨χ₀, hχ₀⟩ := step.exists_isFormalStepMap ℤ W.isPlanar_ofLinkDiagram
    G.toDrawing.isPlanar_ofLinkDiagram
  obtain ⟨ψ₀, hψ₀⟩ := exists_isFormalStepMap_relabel ℤ G.toDrawing.isPlanar_ofLinkDiagram
    G.toDrawing.isPlanar_ofLinkDiagram (identityRelabelling (Y.1.toLinkDiagram Y.2))
  refine ⟨DressedStep.hasOuterPoints_of_isSweptOut ⟨D, _, M, step, identityRelabelling _⟩ hw₂,
    ⟨_, ⟨windingColour ⟨L, D, W⟩, windingColour ⟨_, _, G.toDrawing⟩,
        hw₁.compat_windingColour ha0 (Set.Icc_subset_Icc_right ha1.le) T.slice_zero hL,
        hw₂.compat_windingColour ha1 (Set.Icc_subset_Icc_left ha0.le) hL T.slice_one,
        windingColour_of_isMatched _ h₁⟩,
      ⟨_, _, φ₀, χ₀, ψ₀, hφ₀, hχ₀, hψ₀, rfl⟩, ?_⟩, φ, χ, ψ, hφ, hχ, hψ, ?_⟩
  · rw [Canon.LinkHomology.eq_id_of_isFormalStepMap_relabel _ rfl rfl hψ₀, Category.comp_id]
    refine ⟨T, ((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ ha0 hL hw₁).cons
      _ ha1 T.slice_one hw₂, φ₀ ≫ χ₀, hT, ?_, rfl⟩
    exact (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
      ⟨W.isPlanar_ofLinkDiagram, φ₀, χ₀, (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
        ⟨F.toDrawing.isPlanar_ofLinkDiagram, 𝟙 _, φ₀, by rw [Movie.IsFormalMovieMap],
          hφ₀, (Category.id_comp φ₀).symm⟩, hχ₀, rfl⟩
  · rw [Canon.LinkHomology.eq_id_of_isDisorientedStepMap_relabel _ rfl rfl hψ, Category.comp_id]
    refine ⟨T, ((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ ha0 hL hw₁).cons
      _ ha1 T.slice_one hw₂, φ ≫ χ, hT, ?_, rfl⟩
    unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
    refine ⟨_, φ, χ, ?_, hχ, rfl⟩
    unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
    refine ⟨_, 𝟙 _, φ, ?_, hφ, (Category.id_comp _).symm⟩
    unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
    rfl

omit hT

/-- **Every elementary cobordism has a reading with both values.** -/
theorem IsRealizedBy.exists_hasBothValues {s : MovieStep X Y} (h : s.IsRealizedBy F G E) :
    ∃ μ, HasBothValues μ F G E := by
  unfold MovieStep.IsRealizedBy at h
  split at h <;> rename_i hk
  · obtain ⟨M, hw, -, -, -, -⟩ := h.exists_relabelling
    exact ⟨_, hasBothValues_of_sweptOut ⟨_, _, identityRelabelling _, .relabel M,
      identityRelabelling _⟩ (.refl _) F.toDrawing G.toDrawing ⟨fun _ _ => rfl, fun _ => rfl⟩
      ⟨fun _ _ => rfl, fun _ => rfl⟩ hw⟩
  · obtain ⟨μ, V, V', h₀, h₁, hw, -⟩ := h.exists_dressedStep hk
    exact ⟨μ, hasBothValues_of_sweptOut μ (.refl _) V V' h₀ h₁ hw⟩
  · obtain ⟨T, b, L, W, M, hT, hb0, hb1, hL, hw₁, hw₂, -, -⟩ := h.exists_movie
    exact ⟨_, hasBothValues_of_step_relabel hT _ M W hb0 hb1 hL hw₁ hw₂⟩
  · obtain ⟨T, a, L, W, M, hT, ha0, ha1, hL, hw₁, hw₂, -, -⟩ := h.exists_movie
    exact ⟨_, hasBothValues_of_relabel_step hT M _ W ha0 ha1 hL hw₁ hw₂⟩
  · obtain ⟨T, a, c, C, band, L, L', V, V', pre, post, hT, ha, hac, hc, hL, hL', hw₁, hw₂, hw₃,
      -⟩ := h.exists_underlies hk
    exact ⟨_, hasBothValues_of_movie ⟨_, _, pre, .saddle C band, post⟩ hT V V' ha hac hc hL hL'
      hw₁ hw₂ hw₃⟩

end MovieStep

end Knot

end
