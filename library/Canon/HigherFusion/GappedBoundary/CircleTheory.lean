/-
Values of Reshetikhin–Turaev theories at the bounding circle.
-/
import Canon.HigherCat.InvertibleTheories
import Canon.HigherFusion.GappedBoundary.CatCPresentation
import Canon.HigherFusion.GappedBoundary.DiscLoop

/-!
# The pointed value at the bounding circle

A theory on the bordisms of dimensions one to three with values in `Cat_ℂ` gives the bounding
circle a linear category, and the disc, a bordism from the empty manifold to the circle, a functor
from vector spaces into it, that is a distinguished object.  For a Reshetikhin–Turaev theory this
is the category under the modular fusion category of the theory, and the object is its unit.

## Main definitions

* `HigherFusion.CatCPresentation.IsPointedCircleValue P F B b`: the linear category `B` with the
  object `b` is the value of `F` at the bounding circle with the object that the disc gives.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.CatCPresentation

/-- The category `B` with the object `b` is read off the disc of `F` in a `2`-category `K` whose
objects and 1-morphisms are labelled by categories and functors through `obj` and `one`: a functor
from vector spaces to some category `A` linearly equivalent to `B`, carrying the line to an object
over `b`, labels the value of `F` at the disc. -/
def IsDiscModel (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2)
    (obj : CatCObj → (K.obj (1 : ℕ)).Obj)
    (one : ∀ {A A' : CatCObj}, (A ⟶ A') →
      ((K.obj (1 : ℕ)).homSpace (obj A) (obj A')).Obj)
    (F : (symmMonoidalFun framedBordLoop.{1} K).Obj) (B : Type 1) [Category.{0} B]
    [Preadditive B] [Linear ℂ B] (b : B) : Prop :=
  ∃ (A : CatCObj) (pt : catCVect ⟶ A) (e : A ⥤ B),
    e.IsEquivalence ∧ (∃ _ : e.Additive, e.Linear ℂ) ∧
    Nonempty (e.obj (pt.functor.obj (FGModuleCat.of ℂ ℂ)) ≅ b) ∧
      IsEquivalentObj ((K.obj (1 : ℕ)).curry _⦋1⦌)
        (objMap (homSpaceArrow _ (obj catCVect) (obj A)) (one pt))
        ((symmMonoidalFun.evalAt K (op _) boundingDiscLoop.{1}).app (op ⦋0⦌) F)

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}

/-- The complex linear category `B` with the object `b` is the value at the bounding circle of a
symmetric monoidal functor `F` from the bordisms of dimensions one to three to a presented
`Cat_ℂ`, with the object that the disc gives: there is a category `A` with a linear equivalence
to `B` and a right exact linear functor from vector spaces to `A`, carrying the line to an object
over `b`, that labels the value of `F` at the disc from the empty 1-manifold to the circle.

Convention: what is defined is the pair of the linear category F(S¹_b) and the value of the disc at ℂ, its unit object: read as the target of the disc's value, ends up to paths, so up to linear equivalence and b up to isomorphism; the tensor product on it is no part of the pair.

See more: freed-teleman-gapped-boundary-3d p.3
See more: dsps-dualizable-tensor-categories p.73 -/
def IsPointedCircleValue (P : CatCPresentation K)
    (F : (symmMonoidalFun framedBordLoop.{1} K).Obj) (B : Type 1) [Category.{0} B]
    [Preadditive B] [Linear ℂ B] (b : B) : Prop :=
  IsDiscModel K P.obj P.one F B b

end HigherFusion.CatCPresentation

end
