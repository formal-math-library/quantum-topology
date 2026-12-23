import Canon.AlgebraicTopology.Quasicategory.Cosmos.Representation
import Mathlib.CategoryTheory.Bicategory.Kan.IsKan

/-!
# Cones and cotensors in an ∞-cosmos

Diagrams of shape `J` in an ∞-category `A` are elements of the cotensor `A^J`, and a limit of a
family of them is an absolute right lifting through the functor `A ⟶ A^J` of constant diagrams.

## Main definitions

* `CategoryTheory.InfinityCosmos.IsConstantDiagram`, `IsConeCategory`, `IsCoconeCategory`
* `SSet.fatJoin`, `SSet.squareShape`
* `CategoryTheory.Bicategory.IsCotensorOfElement`, `IsTensorOfElement`
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SimplicialCategory Opposite Bicategory

namespace CategoryTheory.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- `δ : A ⟶ A^J` is the **constant diagram functor**: it corresponds to the map `J ⟶ Fun(A, A)`
that is constant at the identity. -/
def IsConstantDiagram {J : SSet.{v}} {A : C} (AJ : Cotensor J A) (δ : A ⟶ AJ.obj) : Prop :=
  AJ.counit ≫ eHomWhiskerRight SSet δ A = SSet.const (homEquiv' A A (𝟙 A))

/-- `E` is the ∞-category of **cones** over the family `d` of diagrams: the comma ∞-category of the
constant diagram functor `δ` and `d`.  `s` gives the summit of a cone and `i` its diagram.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.2.1.
See more: Riehl, Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent
nerves, arXiv:1808.09834, Definition 3.2.4; Riehl, Verity, On the construction of limits and
colimits in ∞-categories, arXiv:1808.09835, Definition 5.2.5; Riehl, Verity, Infinity category
theory from scratch (Higher Structures 4(1), 2020), Definition 3.5.2. -/
def IsConeCategory {J : SSet.{v}} {A D E : C} {AJ : Cotensor J A} (P : ArrowObject AJ.obj)
    (δ : A ⟶ AJ.obj) (d : D ⟶ AJ.obj) (φ : E ⟶ P.obj) (s : E ⟶ A) (i : E ⟶ D) : Prop :=
  IsConstantDiagram AJ δ ∧ IsComma P δ d φ i s

/-- `E` is the ∞-category of **cones under** the family `d` of diagrams: the comma ∞-category of `d`
and the constant diagram functor `δ`.  `s` gives the nadir of a cone and `i` its diagram.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.2.1.
See more: Riehl, Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent
nerves, arXiv:1808.09834, Definition 3.2.4; Riehl, Verity, On the construction of limits and
colimits in ∞-categories, arXiv:1808.09835, Definition 5.2.5; Riehl, Verity, Infinity category
theory from scratch (Higher Structures 4(1), 2020), Definition 3.5.2. -/
def IsCoconeCategory {J : SSet.{v}} {A D E : C} {AJ : Cotensor J A} (P : ArrowObject AJ.obj)
    (δ : A ⟶ AJ.obj) (d : D ⟶ AJ.obj) (φ : E ⟶ P.obj) (s : E ⟶ A) (i : E ⟶ D) : Prop :=
  IsConstantDiagram AJ δ ∧ IsComma P d δ φ s i

end CategoryTheory.InfinityCosmos

namespace SSet

/-- The **fat join** `I ⋄ J`: the cylinder `I × 𝟚 × J` with its end over `0` projected to `I` and
its end over `1` to `J`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.2.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 4.2.1.1; Riehl, Verity, The
2-category theory of quasi-categories, arXiv:1306.5144, Definition 2.4.4. -/
noncomputable def fatJoin (I J : SSet.{u}) : SSet.{u} :=
  pushout
    (coprod.desc
      (lift (fst I J) (lift (const ((stdSimplex.obj₀Equiv (n := 1)).symm 0)) (snd I J)))
      (lift (fst I J) (lift (const ((stdSimplex.obj₀Equiv (n := 1)).symm 1)) (snd I J))))
    (coprod.map (fst I J) (snd I J))

/-- The shape `⊡ = 𝟚 × 𝟚` of a commutative square.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.3.8.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Notation
5.2.22. -/
abbrev squareShape : SSet.{u} := Δ[1] ⊗ Δ[1]

end SSet

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- `t` is an absolute right lifting of the diagram `x ≫ δ` through `δ`.  If `δ` is the functor of
constant diagrams of shape `K`, then `t` is the **cotensor** of the element `x` by `K`; that `δ` is
this functor is asked in `InfinityCosmos.IsElementCotensor`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.3.6.
See more: Lurie, Kerodon, Definition 7.6.2.1, Remark 7.6.2.6 (tag 03F3); Riehl, Verity, Infinity
category theory from scratch (Higher Structures 4(1), 2020). -/
def IsCotensorOfElement {one a aK : B} (δ : a ⟶ aK) (x : one ⟶ a) (t : RightLift δ (x ≫ δ)) :
    Prop :=
  Nonempty t.IsAbsKan

/-- `t` is an absolute left lifting of the diagram `x ≫ δ` through `δ`.  If `δ` is the functor of
constant diagrams of shape `K`, then `t` is the **tensor** of the element `x` by `K`; that `δ` is
this functor is asked in `InfinityCosmos.IsElementTensor`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.3.6.
See more: Lurie, Kerodon, Definition 7.6.2.1, Remark 7.6.2.6 (tag 03F3); Riehl, Verity, Infinity
category theory from scratch (Higher Structures 4(1), 2020). -/
def IsTensorOfElement {one a aK : B} (δ : a ⟶ aK) (x : one ⟶ a) (t : LeftLift δ (x ≫ δ)) :
    Prop :=
  Nonempty t.IsAbsKan

end CategoryTheory.Bicategory
