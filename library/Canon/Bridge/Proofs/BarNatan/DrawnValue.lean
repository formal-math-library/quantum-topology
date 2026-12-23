import Canon.Bridge.Proofs.BarNatan.CobordismValue
import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Knot.CobordismCategory

/-!
# Formal values of elementary cobordisms

The value of a cylinder between two drawings of one link is the map of the relabelling that
matches them, so drawings at the ends may be exchanged for matched ones; the value of a cobordism
with a movie of one step is the map of that step.

## Main results

* `Canon.LinkCobordism.IsFormalValue.of_cylinder_matched`, `.of_step`;
* `Knot.LinkCobordism.isFormalValue_stack`, `Knot.LinkCobordism.isFormalValue_changeDrawings`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

namespace Canon.LinkCobordism.IsFormalValue

open BarNatan LinkHomology

variable {L L₀ L₁ : Link} {D D' : LinkDiagram}

/-- Between two matched drawings of its link a cylinder has the map of the relabelling. -/
theorem of_cylinder_matched {S : LinkCobordism L L} (hS : S.IsCylinder) {V : D.Drawing L}
    {V' : D'.Drawing L} (M : D.Relabelling D') (hM : V.IsMatched V' M.crossing M.circle)
    {χ : _} (hχ : (MovieStep.relabel M).IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram χ) :
    S.IsFormalValue V V' ((toKobUpToSign ℤ).map χ) := by
  obtain rfl := hS.eq_product
  let J : Movie (product L) 0 V 1 V' := (Movie.nil V).cons (.relabel M) zero_lt_one
    (isSliceAt_product L ⟨zero_le_one, le_rfl⟩)
    (isPlanarIsotopyPiece_of_forall_isSliceAt zero_le_one
      (fun _ hτ => isSliceAt_product L hτ)
      (fun c => by simp only [LinkDiagram.Drawing.crossingPoint, hM.1 c true]) hM.2)
  refine ⟨_, J, χ, .refl _, ?_, rfl⟩
  exact (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
    ⟨V.isPlanar_ofLinkDiagram, 𝟙 _, χ, by rw [Movie.IsFormalMovieMap],
      hχ, (Category.id_comp χ).symm⟩

/-- A cobordism isotopic to one that is swept out by a single step has the map of that step. -/
theorem of_step {S T : LinkCobordism L₀ L₁} (hT : S.IsIsotopicRelBoundary T)
    {V : D.Drawing L₀} {V' : D'.Drawing L₁} (step : MovieStep D D')
    (hw : step.IsSweptOut T 0 1 V V') {χ : _}
    (hχ : step.IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram χ) :
    S.IsFormalValue V V' ((toKobUpToSign ℤ).map χ) := by
  refine ⟨T, (Movie.nil V).cons step zero_lt_one T.slice_one hw, χ, hT, ?_, rfl⟩
  exact (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
    ⟨V.isPlanar_ofLinkDiagram, 𝟙 _, χ, by rw [Movie.IsFormalMovieMap],
      hχ, (Category.id_comp χ).symm⟩

end Canon.LinkCobordism.IsFormalValue

namespace Knot.LinkCobordism

open Canon Canon.BarNatan Canon.LinkHomology

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
  {D₀ D₁ D₂ D₀' D₁' : Canon.LinkDiagram}
  {V₀ : D₀.Drawing L₀.toPeriodOne} {V₁ : D₁.Drawing L₁.toPeriodOne}
  {V₂ : D₂.Drawing L₂.toPeriodOne}

/-- A stack has the composite of the values of its parts. -/
theorem isFormalValue_stack {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂} {g g' : _}
    (h : S.toSlab.IsFormalValue V₀ V₁ g) (h' : S'.toSlab.IsFormalValue V₁ V₂ g') :
    (S.stack S').toSlab.IsFormalValue V₀ V₂ (g ≫ g') :=
  h.composite (isComposite_toSlab S S') h'

/-- Exchanging the drawings at the ends for matched ones composes the value with the maps of the
relabellings. -/
theorem isFormalValue_changeDrawings {S : LinkCobordism L₀ L₁} {g : _}
    (h : S.toSlab.IsFormalValue V₀ V₁ g)
    {V₀' : D₀'.Drawing L₀.toPeriodOne} {V₁' : D₁'.Drawing L₁.toPeriodOne}
    (M₀ : D₀'.Relabelling D₀) (h₀ : V₀'.IsMatched V₀ M₀.crossing M₀.circle)
    (M₁ : D₁.Relabelling D₁') (h₁ : V₁.IsMatched V₁' M₁.crossing M₁.circle) {φ ψ : _}
    (hφ : (MovieStep.relabel M₀).IsFormalStepMap ℤ V₀'.isPlanar_ofLinkDiagram
      V₀.isPlanar_ofLinkDiagram φ)
    (hψ : (MovieStep.relabel M₁).IsFormalStepMap ℤ V₁.isPlanar_ofLinkDiagram
      V₁'.isPlanar_ofLinkDiagram ψ) :
    S.toSlab.IsFormalValue V₀' V₁'
      ((toKobUpToSign ℤ).map φ ≫ g ≫ (toKobUpToSign ℤ).map ψ) := by
  have e₁ := isFormalValue_stack h
    (Canon.LinkCobordism.IsFormalValue.of_cylinder_matched (isCylinder_toSlab L₁) M₁ h₁ hψ)
  have e₀ := isFormalValue_stack
    (Canon.LinkCobordism.IsFormalValue.of_cylinder_matched (isCylinder_toSlab L₀) M₀ h₀ hφ) e₁
  exact (e₀.of_isotopic (isIsotopicRelBoundary_toSlab
    (isotopic_cylinder_stack (S.stack (cylinder L₁))))).of_isotopic
    (isIsotopicRelBoundary_toSlab (isotopic_stack_cylinder S))

end Knot.LinkCobordism

end
