import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.HomotopyTwoCell
import Canon.Models.ConstantLineTwoCells

open CategoryTheory Opposite Simplicial

namespace HomotopyTwoCellSanity

open CategoryTheory.NFoldSimplicialObject ConstantLineTwoCells

/-- In the terminal (∞,2)-category every 2-cell `f ⇒ f` of `h₂` is the identity 2-cell
(degenerate: the space of 2-morphisms is a point).
See more: Lurie, On the classification of topological field theories, Definition 2.3.13. -/
theorem pt₂_twoCell_eq_id (x y : pt₂.obj fun _ => op ⦋0⦌)
    (f : (homObject pt₂ x y).obj fun _ => op ⦋0⦌) (α : homotopyTwoCell pt₂ f f) :
    α = homotopyTwoCell.id pt₂ f := by
  induction α using Quotient.inductionOn with
  | h a => exact congrArg ZerothHomotopy.mk (pt₂_twoMorphism_eq _ _ f f a _)

/-- In the constant (∞,2)-category at the line, the 2-morphism `twoMor 1 : 1_o ⇒ 1_o` is a
different point from the identity 2-morphism, yet its 2-cell in `h₂` is the identity 2-cell:
isomorphic (here: joined) 2-morphisms give one 2-cell.
See more: Lurie, On the classification of topological field theories, Definition 2.3.13. -/
theorem line_twoMor_ne_and_twoCell_eq_id :
    twoMor 1 ≠ idLoop W ConstantLineTwoCells.f ∧
      (ZerothHomotopy.mk (twoMor 1) : homotopyTwoCell XR ConstantLineTwoCells.f
        ConstantLineTwoCells.f) = homotopyTwoCell.id XR ConstantLineTwoCells.f :=
  ⟨twoMor_one_ne, Quotient.sound joined_idLoop_twoMor_one.symm⟩

end HomotopyTwoCellSanity
