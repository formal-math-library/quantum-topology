import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits
import Canon.AlgebraicTopology.Quasicategory.Cosmos.HomotopyTwoCategory


universe v u

open CategoryTheory Limits Simplicial SimplicialCategory Bicategory

namespace CategoryTheory.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- `t` is the **cotensor** `x^K` of the element `x` of `A` by `K`: a limit of the constant diagram
of shape `K` at `x`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.3.6.
See more: Lurie, Kerodon, Definition 7.6.2.1, Remark 7.6.2.6 (tag 03F3); Riehl, Verity, ∞-Cosmoi for
Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and colimits and enriched homotopy
theory, arXiv:math/0610194. -/
def IsElementCotensor {one A : C} (_ : IsTerminal one) {K : SSet.{v}} (AK : Cotensor K A)
    (δ : A ⟶ AK.obj) (x : one ⟶ A) (t : RightLift (B := HomotopyTwoCategory C) δ (x ≫ δ)) :
    Prop :=
  IsConstantDiagram AK δ ∧ Bicategory.IsCotensorOfElement (B := HomotopyTwoCategory C) δ x t

/-- `t` is the **tensor** `K ⊗ x` of the element `x` of `A` by `K`: a colimit of the constant
diagram of shape `K` at `x`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.3.6.
See more: Lurie, Kerodon, Definition 7.6.2.1, Remark 7.6.2.6 (tag 03F3); Riehl, Verity, ∞-Cosmoi for
Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and colimits and enriched homotopy
theory, arXiv:math/0610194. -/
def IsElementTensor {one A : C} (_ : IsTerminal one) {K : SSet.{v}} (AK : Cotensor K A)
    (δ : A ⟶ AK.obj) (x : one ⟶ A) (t : LeftLift (B := HomotopyTwoCategory C) δ (x ≫ δ)) :
    Prop :=
  IsConstantDiagram AK δ ∧ Bicategory.IsTensorOfElement (B := HomotopyTwoCategory C) δ x t

/-- `t` is a **pullback** of the family `d` of cospans of `A`: an absolute right lifting of it
through the functor `δ` of constant diagrams of the shape `Λ[2, 2]` of a cospan.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.3.8.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definitions
5.2.23 and 5.2.9; Riehl, Verity, Infinity category theory from scratch (Higher Structures 4(1),
2020). -/
def IsPullbackOfCospan {X A : C} (AK : Cotensor (Λ[2, 2] : SSet.{v}) A) (δ : A ⟶ AK.obj)
    {d : X ⟶ AK.obj} (t : RightLift (B := HomotopyTwoCategory C) δ d) : Prop :=
  IsConstantDiagram AK δ ∧ Nonempty t.IsAbsKan

/-- `t` is a **pushout** of the family `d` of spans of `A`: an absolute left lifting of it through
the functor `δ` of constant diagrams of the shape `Λ[2, 0]` of a span.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.3.8.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definitions
5.2.23 and 5.2.9; Riehl, Verity, Infinity category theory from scratch (Higher Structures 4(1),
2020). -/
def IsPushoutOfSpan {X A : C} (AK : Cotensor (Λ[2, 0] : SSet.{v}) A) (δ : A ⟶ AK.obj)
    {d : X ⟶ AK.obj} (t : LeftLift (B := HomotopyTwoCategory C) δ d) : Prop :=
  IsConstantDiagram AK δ ∧ Nonempty t.IsAbsKan

end CategoryTheory.InfinityCosmos
