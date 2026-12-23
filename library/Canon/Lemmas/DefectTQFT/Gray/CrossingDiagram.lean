/-
The tensorator as the evaluation of a 3d diagram.
-/
import Canon.Lemmas.DefectTQFT.Gray.CompositeDiagrams

/-!
# The tensorator as the evaluation of a 3d diagram

Two sequences of lines on neighbouring factors cross in a 3d diagram without vertices. It evaluates
to the tensorator of the Gray category of the defect theory.

## Main results

* `Supplements.GrayDiagrams.exists_eval_eq_tensorator`,
  `Supplements.GrayDiagrams.eval_eq_tensorator`.
-/

noncomputable section

open CategoryTheory DefectTQFT

namespace Supplements.GrayDiagrams

universe v u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c} {k : Type v} [Field k]
  {Z : DefectObj D ⥤ ModuleCat.{v} k} [Z.Braided]

/-- Every 3d diagram without vertices that shows the crossing of `X` and `Y` evaluates to the
tensorator. -/
theorem eval_eq_tensorator {X : StepSequence LineLabel f f'} {Y : StepSequence LineLabel g g'}
    {Γ : Diagram3d Z
      ((X.box (.nil : StepSequence _ g g)).comp (.box (.nil : StepSequence _ f' f') Y))
      ((StepSequence.box (.nil : StepSequence _ f f) Y).comp (X.box (.nil : StepSequence _ g' g')))}
    (h₀ : Γ.order = 0) (hs : Γ.size = ![2, 2, 1])
    (hm : Γ.mark = crossingMark LineLabel.glyph X Y) : Γ.eval = tensorator Z X Y := by
  obtain ⟨order, front, back, start, finish, bottom, top, size, h₁, corner, h₃, h₄, mark, h₅, h₆,
    h₇, h₈, h₉, sphere, outer, cut, chart, ho, hh, deco⟩ := Γ
  obtain rfl : order = 0 := h₀
  obtain rfl : size = ![2, 2, 1] := hs
  obtain rfl : mark = crossingMark LineLabel.glyph X Y := hm
  have h := (existsUnique_crossing LineLabel.isLineOrFold_glyph Z X Y).choose_spec.1 outer cut
    ⟨chart, ho⟩
  refine eq_of_apply_eq (r := outer) (Eq.trans ?_ h.symm)
  change Z.map (outer.transition outer) _ = _
  rw [← outer.isTransition_id.eq_transition, CategoryTheory.Functor.map_id]
  rfl

/-- **The tensorator is the value of the crossing.** There is a 3d diagram without vertices that
shows the crossing of `X` and `Y`, and it evaluates to the tensorator. -/
theorem exists_eval_eq_tensorator (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]
    (X : StepSequence LineLabel f f') (Y : StepSequence LineLabel g g') :
    ∃ Γ : Diagram3d Z
        ((X.box (.nil : StepSequence _ g g)).comp (.box (.nil : StepSequence _ f' f') Y))
        ((StepSequence.box (.nil : StepSequence _ f f) Y).comp
          (X.box (.nil : StepSequence _ g' g'))),
      Γ.order = 0 ∧ Γ.size = ![2, 2, 1] ∧ Γ.mark = crossingMark LineLabel.glyph X Y ∧
        Γ.eval = tensorator Z X Y := by
  obtain ⟨P⟩ := nonempty_presentation (A := A) LineLabel.isLineOrFold_glyph
  obtain ⟨φ, ho⟩ := P.crossing_isBall X Y
  have hμ := isRegularPicture_crossingMark LineLabel.glyph
    LineLabel.isLineOrFold_glyph.isLineOrTurn X Y (boxWithHoles ![2, 2, 1] [])
  have hc : ∀ q y, crossingMark LineLabel.glyph X Y q ≠ .crease y := fun q y => by
    unfold crossingMark
    split_ifs <;> exact drawingAt_ne_crease _ _ _ _
  exact ⟨{
    order := 0
    front := fun ν => ν.elim0
    back := fun ν => ν.elim0
    start := fun ν => ν.elim0
    finish := fun ν => ν.elim0
    bottom := fun ν => ν.elim0
    top := fun ν => ν.elim0
    size := ![2, 2, 1]
    size_pos := fun i => by fin_cases i <;> norm_num
    corner := fun ν => ν.elim0
    corner_mem := fun ν => ν.elim0
    pairwise_corner := fun ν => ν.elim0
    mark := crossingMark LineLabel.glyph X Y
    no_crease := fun _ _ => hc _
    no_point := fun x hx P σ e => hμ.ne_point x hx (by rw [e]; rfl)
    steady := fun x hx => hμ.steady x hx (hc x)
    finite_surface := hμ.finite_surface
    finite_line := hμ.finite_line
    sphere := fun ν => ν.elim0
    outer := P.sphereDiagram _ _
    cut := P.crossing X Y
    chart := φ
    isOuterBoundary := ho
    isHoleBoundary := fun ν => ν.elim0
    deco := fun ν => ν.elim0 }, rfl, rfl, rfl, eval_eq_tensorator rfl rfl rfl⟩

end Supplements.GrayDiagrams
