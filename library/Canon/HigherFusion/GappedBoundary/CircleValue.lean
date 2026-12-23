/-
The circle with its bounding framing and the braided category that a framed field theory assigns
to it.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Discs
import Canon.HigherFusion.GappedBoundary.CircleValue.StrictModel
import Canon.HigherFusion.GappedBoundary.NonBoundingValue
import Canon.HigherFusion.GappedBoundary.Scalars

/-!
# The value at the bounding circle

The circle `S¹_b` carries the framing that extends over the disc. For a fully extended framed
theory `F` into a symmetric monoidal 3-category whose fully dualizable part contains `Fus`, its
value is a complex linear braided category. The objects are the states on the circle, the morphisms
from the unit into the value of `F` at the circle. They are multiplied by the disc with two holes,
and the braiding moves the holes round each other.

## Main definitions

* `HigherFusion.FusEmbedding.IsCircleValue E F B`: the braided category `B` is the value of `F`
  at the bounding circle.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord TensorCat

noncomputable section

namespace HigherFusion

universe v w

/-- The category of 2-morphisms between two 1-morphisms `f` and `f'`, with the 3-morphisms between
them. From the identity of a unit to a 1-morphism `w` they form the category that underlies `w`. -/
abbrev FusEmbedding.IsCircleValue.TwoMorphisms {X : NUpleSimplicialSpace.{0} 3} {x y : X.Obj}
    (f f' : (X.homSpace x y).Obj) : Type :=
  hoCat ((X.homSpace x y).homSpace f f')

/-- `B` is a model of the value at the bounding circle of the framed theory `F`, read in `D` along
`ι` for a notion of linear functor: a strict field theory with values in a diagram equivalent to `D`
is a model of `F`, and comparisons exhibit `B` as the braided category of its states on the circle,
linearly. -/
def IsCircleModel {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ C) (B : Type w)
    [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
    (Linear : ∀ {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (_ : D ⟶ R)
      {x y : (R.obj (1 : ℕ)).Obj} {f f' : ((R.obj (1 : ℕ)).homSpace x y).Obj},
        (FusEmbedding.IsCircleValue.TwoMorphisms f f' ⥤ B) → Prop)
    (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) : Prop :=
  ∃ (T : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj)
    (R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (j : D ⟶ R) (f : PBordFrGamma 3 3 ⟶ R)
    (c : AdditionalLemmas.Discs.Comparisons f B),
      imageTheory ι T = F ∧ AdditionalLemmas.CircleCore.IsStrictModel T j f ∧ Linear j c.functor

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A functor on 2-morphisms of `R` is linear, where `R` has its numbers from the fully dualizable
part along `j`: it carries the multiple of a 3-morphism by a number to the multiple by this number.
-/
def IsCircleValue.IsLinear {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (j : E.part ⟶ R)
    {x y : (R.obj (1 : ℕ)).Obj} {f f' : ((R.obj (1 : ℕ)).homSpace x y).Obj} {B : Type w}
    [Category.{v} B] [Preadditive B] [Linear ℂ B] (V : TwoMorphisms f f' ⥤ B) : Prop :=
  ∀ (z : ℂ) {a : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)
    {g h : TwoMorphisms f f'} (η θ : g ⟶ h), E.IsUnitScalar z φ →
      IsUnitMultiple ((hoCat.map (closedTwoMap (j.app (0 : ℕ)) (j.app (1 : ℕ))
        (j.naturality _))).map φ) η θ → V.map θ = z • V.map η

/-- The complex linear braided category `B` is the value of the framed theory `F` at the bounding
circle. Its objects are the states on the circle, the morphisms from the unit into the value of `F`
there. The tensor product is given by the disc with two holes, and the braiding moves the holes
round each other. Such a category is finite and semisimple. It is that of vector spaces for the unit
theory, and the Drinfeld centre of `Φ` for a Turaev–Viro theory with the fusion category `Φ` at the
point, as for every theory with `Φ` at the point in a target with duals.

Convention: states are taken in the fully dualizable part, for a strict functor equivalent to `F`. If the value at the point is a fusion category `Φ`, the circle values are the braided categories equivalent to the Drinfeld centre of `Φ` (`HigherFusion.CircleValueTests.isCircleValue_iff_isCentreOf`).

See more: freed-teleman-gapped-boundary-3d p.7
See more: freed-teleman-gapped-boundary-3d p.8
See more: freed-teleman-gapped-boundary-3d p.23
See more: freed-teleman-gapped-boundary-3d p.24 -/
def IsCircleValue (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) (B : Type w) [Category.{v} B]
    [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] : Prop :=
  IsCircleModel E.partι B (fun {_} j {_ _ _ _} V => IsCircleValue.IsLinear E j V) F

end FusEmbedding

end HigherFusion
