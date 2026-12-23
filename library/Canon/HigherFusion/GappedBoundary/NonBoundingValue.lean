/-
Theories with values in the fusion categories and their values at the non-bounding circle.
-/
import Canon.HigherCat.InvertibleTheories
import Canon.HigherFusion.GappedBoundary.FramedCircle
import Canon.HigherFusion.GappedBoundary.LoopValues

/-!
# The value at the non-bounding circle

A Turaev–Viro theory takes values in `Fus`; in a 3-category `C` whose fully dualizable part
contains `Fus` it is a framed theory with values in `C`. The circle `S¹_n` carries the framing
that does not extend over the disc, and the value there is a complex linear category.

## Main definitions

* `HigherFusion.FusEmbedding.theoryIn E T`: a theory in the model of `Fus`, as one in `C`.
* `HigherFusion.FusEmbedding.IsNonBoundingCircleValue E F A`: the category `A` is the value of
  `F` at the non-bounding circle.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion

universe v w

/-- The image of a framed theory `T` with values in `D` under a map `ι` of targets. -/
def imageTheory {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ C)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj) :
    (symmMonoidalFun (PBordFrGamma 3 3) C).Obj :=
  (symmMonoidalFun.postcomp (PBordFrGamma 3 3) ι).app (op ⦋0⦌) T

/-- `A` is a model of the value at the non-bounding circle of the framed theory `F`, read in `D`
along `ι` for a notion of linear functor: it underlies the value of `F` at that circle. -/
def IsNonBoundingModel {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ C) (A : Type w)
    [Category.{v} A]
    (Linear : ∀ {x y : (D.obj (1 : ℕ)).Obj} {f f' : ((D.obj (1 : ℕ)).homSpace x y).Obj},
      (hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ A) → Prop)
    (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) : Prop :=
  IsUnderlyingModel ι A Linear
    ((symmMonoidalFun.evalAt C (op _) nonBoundingCircle).app (op ⦋0⦌) F)

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A Turaev–Viro theory, that is a fully extended 3-framed theory with values in `Fus`, regarded
as a theory with values in `C` by the inclusion: `Fus` is read in its model of the embedding, and
the theory is composed with the embedding and with the inclusion of the fully dualizable part.

See more: freed-teleman-gapped-boundary-3d p.4
See more: freed-teleman-gapped-boundary-3d p.8
Convention: Fus is its model in the embedding, a symmetric monoidal 3-category levelwise equivalent to it. -/
def theoryIn (T : (symmMonoidalFun (PBordFrGamma 3 3) E.embedding.model).Obj) :
    (symmMonoidalFun (PBordFrGamma 3 3) C).Obj :=
  imageTheory (E.incl ≫ E.partι) T

/-- The complex linear category `A` is a value, so determined only up to linear equivalence, of the
framed theory `F` at the circle `S¹_n` with its non-bounding framing: it underlies the value of
`F` at `HigherFusion.nonBoundingCircle`, a 1-morphism from a unit to a unit.

Convention: an object of ΩC is read as the category of morphisms into it from the unit, in the fully dualizable part, as at the bounding circle; units and ends are compared along paths, which changes the category only by an equivalence.

See more: freed-teleman-gapped-boundary-3d p.6 -/
def IsNonBoundingCircleValue (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) (A : Type w)
    [Category.{v} A] [Preadditive A] [Linear ℂ A] : Prop :=
  IsNonBoundingModel E.partι A (fun {_ _ _ _} G => E.PreservesScalarMultiples G) F

end FusEmbedding

end HigherFusion

end
