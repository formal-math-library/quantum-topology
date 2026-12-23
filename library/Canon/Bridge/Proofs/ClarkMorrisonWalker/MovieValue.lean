/-
Disoriented values of cobordisms between frames.
-/
import Canon.Bridge.Proofs.BarNatan.IsotopyValue
import Canon.Bridge.Proofs.BarNatan.ShownStep
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DisorientedValue

/-!
# Disoriented values of cobordisms between frames

The disoriented value of a cobordism between frames is that of its slab between the drawings of
the frames.  It passes to stacks, planar isotopies keep it, and a cobordism swept out by a
relabelling, a step and a relabelling has the composite of their maps.

## Main results

* `Knot.LinkCobordism.isDisorientedValue_stack`,
  `Knot.LinkCobordism.isDisorientedValue_changeDrawings`;
* `Knot.MovieStep.isDisorientedValue_of_sweptOut`, `Knot.MovieStep.isDisorientedValue_of_movie`;
* `Knot.IsPlanarIsotopy.isDisorientedValue`, `Knot.MovieStep.isDisorientedValue_of_planar`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold
open Canon.LinkCobordism (gaussianKh IsDisorientedValue)

namespace Knot.LinkCobordism

open Canon.LinkHomology Canon.ClarkMorrisonWalker

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
  {D₀ D₁ D₂ D₀' D₁' : Canon.LinkDiagram}
  {V₀ : D₀.Drawing L₀.toPeriodOne} {V₁ : D₁.Drawing L₁.toPeriodOne}
  {V₂ : D₂.Drawing L₂.toPeriodOne}

/-- A stack has the composite of the values of its parts. -/
theorem isDisorientedValue_stack {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂} {Φ Φ' : _}
    (h : S.toSlab.IsDisorientedValue V₀ V₁ Φ) (h' : S'.toSlab.IsDisorientedValue V₁ V₂ Φ') :
    (S.stack S').toSlab.IsDisorientedValue V₀ V₂ (Φ ≫ Φ') :=
  h.composite (isComposite_toSlab S S') h'

/-- Exchanging the drawings at the ends for matched ones composes the value with the maps of the
relabellings. -/
theorem isDisorientedValue_changeDrawings {S : LinkCobordism L₀ L₁} {Φ : _}
    (h : S.toSlab.IsDisorientedValue V₀ V₁ Φ)
    {V₀' : D₀'.Drawing L₀.toPeriodOne} {V₁' : D₁'.Drawing L₁.toPeriodOne}
    (M₀ : D₀'.Relabelling D₀) (h₀ : V₀'.IsMatched V₀ M₀.crossing M₀.circle)
    (M₁ : D₁.Relabelling D₁') (h₁ : V₁.IsMatched V₁' M₁.crossing M₁.circle) {φ ψ : _}
    (hφ : (Canon.LinkHomology.MovieStep.relabel M₀).IsDisorientedStepMap
      (h := isSquareZero GaussianInt gaussianUnitI D₀')
      (h' := isSquareZero GaussianInt gaussianUnitI D₀) φ)
    (hψ : (Canon.LinkHomology.MovieStep.relabel M₁).IsDisorientedStepMap
      (h := isSquareZero GaussianInt gaussianUnitI D₁)
      (h' := isSquareZero GaussianInt gaussianUnitI D₁') ψ) :
    S.toSlab.IsDisorientedValue V₀' V₁'
      ((HomotopyCategory.quotient _ _).map φ ≫ Φ ≫ (HomotopyCategory.quotient _ _).map ψ) := by
  have e₁ := isDisorientedValue_stack h
    (IsDisorientedValue.of_cylinder_matched (isCylinder_toSlab L₁) M₁ h₁ hψ)
  have e₀ := isDisorientedValue_stack
    (IsDisorientedValue.of_cylinder_matched (isCylinder_toSlab L₀) M₀ h₀ hφ) e₁
  exact (e₀.of_isotopic (isIsotopicRelBoundary_toSlab
    (isotopic_cylinder_stack (S.stack (cylinder L₁))))).of_isotopic
    (isIsotopicRelBoundary_toSlab (isotopic_stack_cylinder S))

end Knot.LinkCobordism

namespace Knot

open Canon.LinkHomology Canon.ClarkMorrisonWalker

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F F' : Frame X} {G G' : Frame Y}

/-- A planar isotopy has the identity as value. -/
theorem IsPlanarIsotopy.isDisorientedValue {I : LinkCobordism F.link F'.link}
    (h : IsPlanarIsotopy F F' I) :
    I.toSlab.IsDisorientedValue F.toDrawing F'.toDrawing (𝟙 _) := by
  obtain ⟨T, hT, hw⟩ := h.isPlainIsotopy
  let M := identityRelabelling (X.1.toLinkDiagram X.2)
  obtain ⟨χ, hχ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel M
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  have hv := IsDisorientedValue.of_step (V := F.toDrawing) (V' := F'.toDrawing) hT (.relabel M) hw
      hχ
  rwa [eq_id_of_isDisorientedStepMap_relabel M rfl rfl hχ, CategoryTheory.Functor.map_id] at hv

namespace MovieStep

variable {E : LinkCobordism F.link G.link}
  (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
  {φ : disorientedComplex (X.1.toLinkDiagram X.2) (isSquareZero GaussianInt gaussianUnitI _) ⟶
    disorientedComplex μ.source (isSquareZero _ _ _)}
  {χ : disorientedComplex μ.source (isSquareZero GaussianInt gaussianUnitI _) ⟶
    disorientedComplex μ.target (isSquareZero _ _ _)}
  {ψ : disorientedComplex μ.target (isSquareZero GaussianInt gaussianUnitI _) ⟶
    disorientedComplex (Y.1.toLinkDiagram Y.2) (isSquareZero _ _ _)}
  (hφ : (Canon.LinkHomology.MovieStep.relabel μ.pre).IsDisorientedStepMap φ)
  (hχ : μ.step.IsDisorientedStepMap χ)
  (hψ : (Canon.LinkHomology.MovieStep.relabel μ.post).IsDisorientedStepMap ψ)
  {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
  (hT : E.toSlab.IsIsotopicRelBoundary T)

include hφ hχ hψ hT

/-- A step swept out between drawings matched with those of the frames gives, with the two
relabellings, the value. -/
theorem isDisorientedValue_of_sweptOut (V : μ.source.Drawing F.link.toPeriodOne)
    (V' : μ.target.Drawing G.link.toPeriodOne)
    (h₀ : F.toDrawing.IsMatched V μ.pre.crossing μ.pre.circle)
    (h₁ : V'.IsMatched G.toDrawing μ.post.crossing μ.post.circle)
    (hw : μ.step.IsSweptOut T 0 1 V V') :
    E.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
      ((HomotopyCategory.quotient _ _).map (φ ≫ χ ≫ ψ)) := by
  rw [Functor.map_comp, Functor.map_comp]
  exact Knot.LinkCobordism.isDisorientedValue_changeDrawings
    (IsDisorientedValue.of_step hT μ.step hw hχ) μ.pre h₀ μ.post h₁ hφ hψ

/-- A movie of a relabelling, a step and a relabelling gives the composite of their maps as
value. -/
theorem isDisorientedValue_of_movie {a b : ℝ} {L L' : Canon.Link} (V : μ.source.Drawing L)
    (V' : μ.target.Drawing L') (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    (hw₁ : (Canon.LinkHomology.MovieStep.relabel μ.pre).IsSweptOut T 0 a F.toDrawing V)
    (hw₂ : μ.step.IsSweptOut T a b V V')
    (hw₃ : (Canon.LinkHomology.MovieStep.relabel μ.post).IsSweptOut T b 1 V' G.toDrawing) :
    E.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
      ((HomotopyCategory.quotient _ _).map (φ ≫ χ ≫ ψ)) := by
  refine ⟨T, (((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ ha hL hw₁).cons _ hab hL'
    hw₂).cons _ hb T.slice_one hw₃, φ ≫ χ ≫ ψ, hT, ?_, rfl⟩
  unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
  refine ⟨_, φ ≫ χ, ψ, ?_, hψ, (Category.assoc _ _ _).symm⟩
  unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
  refine ⟨_, φ, χ, ?_, hχ, rfl⟩
  unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
  refine ⟨_, 𝟙 _, φ, ?_, hφ, (Category.id_comp _).symm⟩
  unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
  rfl

omit hφ hχ hψ hT

/-- A cobordism that is an elementary one between planar isotopies has its value. -/
theorem isDisorientedValue_of_planar {I : LinkCobordism F.link F'.link}
    {E' : LinkCobordism F'.link G'.link} {I' : LinkCobordism G'.link G.link}
    (hI : IsPlanarIsotopy F F' I) (hI' : IsPlanarIsotopy G' G I')
    (hiso : E.IsotopicB ((I.stack E').stack I')) {Φ : _}
    (h : E'.toSlab.IsDisorientedValue F'.toDrawing G'.toDrawing Φ) :
    E.toSlab.IsDisorientedValue F.toDrawing G.toDrawing Φ := by
  have hv := (Knot.LinkCobordism.isDisorientedValue_stack
    (Knot.LinkCobordism.isDisorientedValue_stack hI.isDisorientedValue h)
    hI'.isDisorientedValue).of_isotopic (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hiso)
  rwa [Category.id_comp, Category.comp_id] at hv

end MovieStep

end Knot

end
