import Canon.Bridge.Proofs.CGP.SlicedWord

/-!
# Pictures that show expressions

A picture in the cube shows an expression when it is the figure of a diagram with the class of the
diagrams that draw the expression.  Stacks and juxtapositions of pictures show composites and
juxtapositions of expressions.

## Main definitions and results

* `RibbonDiagramB.OtherBridge.Draws`: the relation.
* `RibbonDiagramB.OtherBridge.Draws.stack`, `RibbonDiagramB.OtherBridge.Draws.beside`: composites
  and juxtapositions.
* `RibbonDiagramB.OtherBridge.Draws.isomorphic`: it passes to all diagrams with these figures.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace RibbonDiagramB.OtherBridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y Z X' Y' : FreeMonoidalCategory (C × Bool)}

/-- The picture is the figure of a diagram with the class of the drawings of the expression. -/
def Draws (F : Figure C) (T : RibbonDiagramB C X Y) : Prop :=
  ∃ D D' : Diagram (boundary X) (boundary Y),
    D.figure = F ∧ D'.figure = T.figure ∧ D.toHom ℤ = D'.toHom ℤ

/-- Every expression is shown by its own figure. -/
theorem Draws.refl (T : RibbonDiagramB C X Y) : Draws T.figure T := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn T
  exact ⟨D, D, hD, hD, rfl⟩

/-- A stack shows the composite. -/
theorem Draws.stack {F G : Figure C} {S : RibbonDiagramB C X Y} {T : RibbonDiagramB C Y Z}
    (hF : Draws F S) (hG : Draws G T) : Draws (stackFigure F G) (S.comp T) := by
  obtain ⟨D, D', hD, hD', e⟩ := hF
  obtain ⟨E, E', hE, hE', e'⟩ := hG
  obtain ⟨H, h₁, h₂⟩ := D.exists_isStack E
  obtain ⟨H', h₁', h₂'⟩ := D'.exists_isStack E'
  refine ⟨H, H', ?_, ?_, ?_⟩
  · subst hD hE
    exact Prod.ext h₁ h₂
  · rw [hD', hE'] at h₁' h₂'
    exact Prod.ext h₁' h₂'
  · rw [← RibbonCat.stackHom_toHom ℤ ⟨h₁, h₂⟩, ← RibbonCat.stackHom_toHom ℤ ⟨h₁', h₂'⟩, e, e']

/-- A juxtaposition shows the juxtaposition. -/
theorem Draws.beside {F G : Figure C} {S : RibbonDiagramB C X Y} {T : RibbonDiagramB C X' Y'}
    (hF : Draws F S) (hG : Draws G T) : Draws (besideFigure F G) (S.tensor T) := by
  obtain ⟨D, D', hD, hD', e⟩ := hF
  obtain ⟨E, E', hE, hE', e'⟩ := hG
  obtain ⟨H, h⟩ := D.exists_isTensor E
  obtain ⟨H', h'⟩ := D'.exists_isTensor E'
  refine ⟨H, H', ?_, ?_, ?_⟩
  · subst hD hE
    exact h
  · refine (show H'.figure = _ from h').trans ?_
    rw [hD', hE']
    rfl
  · exact (RibbonCat.tensorHom_toHom ℤ h).symm.trans
      ((congrArg₂ (fun a b => RibbonCat.tensorHom ℤ a b) e e').trans
        (RibbonCat.tensorHom_toHom ℤ h'))

/-- Diagrams with these figures are isomorphic. -/
theorem Draws.isomorphic {F : Figure C} {T : RibbonDiagramB C X Y} (h : Draws F T)
    {D D' : Diagram (boundary X) (boundary Y)} (hD : D.figure = F) (hD' : D'.figure = T.figure) :
    D.Isomorphic D' := by
  obtain ⟨E, E', hE, hE', e⟩ := h
  refine RibbonCat.isomorphic_of_toHom_eq ?_
  rw [Diagram.toHom_eq_of_figure_eq ℤ (hE.trans hD.symm), e,
    Diagram.toHom_eq_of_figure_eq ℤ (hD'.trans hE'.symm)]

end RibbonDiagramB.OtherBridge

end
