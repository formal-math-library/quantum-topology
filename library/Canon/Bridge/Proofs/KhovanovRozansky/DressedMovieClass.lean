import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Bridge.Proofs.KhovanovRozansky.StepClass

/-!
# The class of a movie of a step between two relabellings

A cobordism between frames that is, up to isotopy relative to the ends, swept out by a relabelling,
a step and a relabelling has the class of this dressed step.

## Main results

* `KhovanovRozansky.isDressedClass_frameClass_of_movie`.
-/

noncomputable section

open CategoryTheory

namespace KhovanovRozansky

open Canon.LinkHomology (identityRelabelling DressedStep)
open Canon.LinkHomology.KhovanovRozansky

variable {n : ℕ} (hn : 0 < n) {X Y : Σ P : Diagram.PD, P.Orientation}
  {F : Knot.Frame X} {G : Knot.Frame Y}

/-- A cobordism between frames with a movie of a relabelling, a step and a relabelling has the
class of the dressed step. -/
theorem isDressedClass_frameClass_of_movie {s : Knot.MovieStep X Y}
    {E : Knot.LinkCobordism F.link G.link}
    (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)) (hμ : μ.Underlies s)
    {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
    (hT : E.toSlab.IsIsotopicRelBoundary T) {a c : ℝ} (ha : 0 < a) (hac : a < c) (hc : c < 1)
    {L L' : Canon.Link} {W : μ.source.Drawing L} {W' : μ.target.Drawing L'}
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt c L')
    (hw₁ : (Canon.LinkHomology.MovieStep.relabel μ.pre).IsSweptOut T 0 a F.toDrawing W)
    (hw₂ : μ.step.IsSweptOut T a c W W')
    (hw₃ : (Canon.LinkHomology.MovieStep.relabel μ.post).IsSweptOut T c 1 W' G.toDrawing) :
    IsDressedClass s (frameClass hn F G E) := by
  refine ⟨μ, hμ, fun ρ₀ χ ρ₁ hρ₀ hχ hρ₁ => ?_⟩
  obtain ⟨ρ, hρ, -⟩ := exists_isStepMap_relabel n (identityRelabelling (X.1.toLinkDiagram X.2))
  obtain ⟨u, hu, rfl⟩ := hρ.exists_eq_smul_id rfl rfl
  obtain ⟨ρ', hρ', -⟩ := exists_isStepMap_relabel n (identityRelabelling (Y.1.toLinkDiagram Y.2))
  obtain ⟨v, hv, rfl⟩ := hρ'.exists_eq_smul_id rfl rfl
  let J : Canon.LinkHomology.Movie T 0 F.toDrawing 1 G.toDrawing :=
    (((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ ha hL hw₁).cons _ hac hL' hw₂).cons _ hc
      T.slice_one hw₃
  have hJ : IsMovieMap n J (GradedMap.comp
      (GradedMap.comp (GradedMap.comp (GradedMap.id n _) ρ₀) χ) ρ₁) := by
    unfold IsMovieMap
    refine ⟨_, _, ?_, hρ₁, rfl⟩
    unfold IsMovieMap
    refine ⟨_, _, ?_, hχ, rfl⟩
    unfold IsMovieMap
    refine ⟨_, _, ?_, hρ₀, rfl⟩
    unfold IsMovieMap
    rfl
  refine (cobordismClass_eq_of_movie hn hT J ⟨fun _ _ => rfl, fun _ => rfl⟩
    ⟨fun _ _ => rfl, fun _ => rfl⟩ hJ hρ hρ').trans ?_
  simp only [GradedMap.toProjHom_comp, GradedMap.toProjHom_smul hu, GradedMap.toProjHom_smul hv,
    GradedMap.toProjHom_id]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]

end KhovanovRozansky

end
