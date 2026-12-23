import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Kinds
import Canon.Lemmas.DGGPR.CubeFamily

/-!
# One red cycle of a bichrome cobordism turns blue

## Main definitions

* `DGGPR.BichromeCobordism.IsTurn`: the turning of one red cycle.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {S S' : DecoratedSurface C}
  {X Y : FreeMonoidalCategory (LabelColour (Fin 2) C × Bool)}

/-- The bichrome cobordism `M₁` arises from `M₀` when one red cycle turns blue with the label `P`
and the expression `E 1` takes the place of `E 0` in a cube. -/
def BichromeCobordism.IsTurn (P : C) (E : Fin 2 → RibbonDiagramB (LabelColour (Fin 2) C) X Y)
    (M₀ M₁ : BichromeCobordism i S S') : Prop :=
  ∃ U : Fin 2 → DecoratedCobordism (S.labelled (Fin 2 → C)) (S'.labelled (Fin 2 → C)),
    Spanning.IsCubeFamily U E ∧
    (∀ a, ∀ z ∈ (U a).graph.figure.1,
      (∃ j, z.2.2.2 = LabelColour.red C j) ∨ ∃ V, z.2.2.2 = LabelColour.blue V) ∧
    _root_.IsPreconnected (BordismFigure.colourPart (U 0).graph.figure (LabelColour.red C 0)) ∧
    ((U 0).read fun X _ => X).IsDiffeomorphic M₀.toDecorated ∧
    ((U 1).read fun X => ![P, X]).IsDiffeomorphic M₁.toDecorated

end DGGPR

end
