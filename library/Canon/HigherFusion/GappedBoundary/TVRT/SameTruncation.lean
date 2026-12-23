/-
Framed field theories with the same truncation.
-/
import Canon.Bordism.Higher.Framed
import Canon.HigherCat.PicardCompletion
import Canon.HigherFusion.GappedBoundary.Fus

/-!
# Framed field theories with the same truncation

The truncation of a fully extended framed theory of dimension three forgets its values at points: it
is the restriction to closed 1-manifolds, surfaces between them and 3-dimensional bordisms between
those. Two theories with values in one symmetric monoidal 3-category can have the same truncation.

## Main definitions

* `HigherFusion.restrictToPositive T`: the restriction of `T` to bordisms of positive dimension.
* `HigherFusion.HaveSameTruncation T T'`: these restrictions of `T` and `T'` are equivalent.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion

/-- The 3-framed bordisms of positive dimension, inside all 3-framed bordisms of dimensions zero to
three: the full sub-3-category whose only objects are the empty 0-manifolds. So its 1-morphisms are
the closed 1-manifolds, and all bordisms of dimensions two and three between them are kept. -/
abbrev positiveBord : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  subGamma (PBordFrGamma 3 3) {x | x.1.2 = fun _ => ∅} Set.univ

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The restriction of a fully extended framed theory to the bordisms of positive dimension. -/
def restrictToPositive (T : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) :
    (symmMonoidalFun positiveBord A).Obj :=
  (symmMonoidalFun.restrictAlong (subGamma.ι (PBordFrGamma 3 3) _ _) A).app (op ⦋0⦌) T

/-- Two fully extended framed theories have the same truncation `T_{⟨1,2,3⟩}`: their restrictions to
the closed 1-manifolds and to the bordisms of dimensions two and three between these are equivalent
symmetric monoidal functors. This holds exactly when their truncations `HigherFusion.truncation` are
equivalent, as functors to the endomorphisms of the unit (`HigherFusion.haveSameTruncation_iff`),
and then the two have the same values at the bounding circle
(`HigherFusion.FusEmbedding.IsCircleValue.of_haveSameTruncation`). Their values at points may be
different.

See more: freed-teleman-gapped-boundary-3d p.4
See more: freed-teleman-gapped-boundary-3d p.6
Convention: both theories have values in one 3-category `A`; equivalent functors are those in one path component of the space of functors. -/
def HaveSameTruncation (T T' : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) : Prop :=
  SSet.π₀.mk (restrictToPositive T) = SSet.π₀.mk (restrictToPositive T')

end HigherFusion

end
