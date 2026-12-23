import Canon.AlgebraicTopology.SimplicialSet.TwistedArrow
import Canon.Published3.InfinityCat.RelativeNerve

/-!
# Arrows in the fibres of a coCartesian fibration

Let `F` be a diagram of ∞-categories and `N(F)` its coCartesian fibration. The arrows in the fibres
of `N(F)` form a simplicial set over the pairs of their sources and targets.

## Main definitions

* `ComplementaryLemmas.fibreArrows F`: the arrows in the fibres, over `N(Fᵒᵖ) × N(F)`.
* `ComplementaryLemmas.arrowsBetween s t`: the arrows from the values of `s` to the values of `t`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open Export (relativeNerve)

noncomputable section

namespace ComplementaryLemmas

/-- The source of an arrow, naturally in the simplicial set that the arrow belongs to. -/
def arrowSource : edgewiseSubdivision.{u} ⟶ opFunctor where
  app A := twistedDiagonal A ≫ fst _ _
  naturality _ _ f := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    (NatTrans.naturality_apply f _ x).symm)

/-- The target of an arrow, naturally in the simplicial set that the arrow belongs to. -/
def arrowTarget : edgewiseSubdivision.{u} ⟶ 𝟭 _ where
  app A := twistedDiagonal A ≫ snd _ _
  naturality _ _ f := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    (NatTrans.naturality_apply f _ x).symm)

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {S T : SSet.{u}}

variable (F) in
/-- The arrows in the fibres of the coCartesian fibration of a diagram `F` of ∞-categories, over the
pairs of their sources and targets: an object is an arrow `a ⟶ b` of a value `F i`. The sources vary
contravariantly, in the coCartesian fibration of the diagram of the opposite ∞-categories. -/
def fibreArrows :
    relativeNerve (F ⋙ edgewiseSubdivision) ⟶ relativeNerve (F ⋙ opFunctor) ⊗ relativeNerve F :=
  lift ((Published3.relativeNerveFunctor I).map (Functor.whiskerLeft F arrowSource)).left
    ((Published3.relativeNerveFunctor I).map (Functor.whiskerLeft F arrowTarget)).left

/-- The arrows in the fibres from the values of `s` to the values of `t`: an object is an object `x`
of `S`, an object `y` of `T` and an arrow `s(x) ⟶ t(y)` of a value of `F`. -/
def arrowsBetween (s : S ⟶ relativeNerve (F ⋙ opFunctor)) (t : T ⟶ relativeNerve F) : SSet.{u} :=
  pullback (fibreArrows F) (s ⊗ₘ t)

/-- The object `x` of an arrow `s(x) ⟶ t(y)`. -/
def arrowsBetween.fst (s : S ⟶ relativeNerve (F ⋙ opFunctor)) (t : T ⟶ relativeNerve F) :
    arrowsBetween s t ⟶ S :=
  pullback.snd _ _ ≫ CartesianMonoidalCategory.fst _ _

end ComplementaryLemmas
