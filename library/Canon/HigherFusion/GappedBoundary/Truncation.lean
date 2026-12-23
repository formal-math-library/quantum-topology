import Canon.HigherCat.LoopGamma
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty
import Canon.Lemmas.HigherCat.Strictification
import Canon.Bordism.Higher.Framed

/-!
# Truncation of fully extended theories

A fully extended field theory of dimension three restricts to the bordisms of dimensions one,
two and three: closed 1-manifolds, bordisms between them and bordisms between those.  These form
the symmetric monoidal 2-category of endomorphisms of the empty 0-manifold in the 3-category of
bordisms, and a theory with values in a symmetric monoidal 3-category `C` restricts to a theory
with values in the 2-category of endomorphisms of the unit of `C`.

Both passages are loopings of `Γ`-objects (`HigherCat.loopGamma`).  A symmetric monoidal functor
is a homotopy coherent map, which keeps units only up to homotopy, so the restriction is formed
with its strict model and takes its values in the looping of the resolution of the target, a
`Γ`-object that is levelwise equivalent to the target.

## Main definitions

* `HigherFusion.framedBordLoop`: the symmetric monoidal 2-category of 3-framed bordisms of
  dimensions one, two and three.
* `HigherFusion.truncation e Z`: the truncation of a symmetric monoidal functor `Z`.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

universe u

/-- The `Γ`-object of 3-framed bordisms cut in three directions, read in the universe `u`: the
source of the fully extended 3-framed field theories with values in a target of that
universe. -/
abbrev framedBordThree : SegalGamma ⥤ NUpleSimplicialSpace.{u} (2 + 1) :=
  HigherBord.PBordFrGamma 3 3 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}

/-- The empty 0-manifold with the unit interval in every direction, as the object of the value
at `⟨0⟩` at whose images the framed bordisms are looped. -/
def emptyBordBase : ((framedBordThree.{u}).obj (0 : ℕ)).Obj :=
  ULift.up (HigherBord.PBordStrGamma.empty (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 0)

/-- The symmetric monoidal 2-category of 3-framed bordisms of dimensions one, two and three.
Its objects are the 1-morphisms from the empty 0-manifold to itself in the 3-category of framed
bordisms, that is closed 1-manifolds with a 3-framing; its 1-morphisms and 2-morphisms are the
2-morphisms and 3-morphisms between these, the bordisms of dimensions two and three.  It is the
looping at the empty manifold of the `Γ`-object of framed bordisms, the monoidal product being
disjoint union.  By `HigherFusion.exists_isWeakEquivalence_framedBordLoop` this looping is
equivalent to the framed bordisms whose ends in the first direction are empty.

See more: freed-teleman-gapped-boundary-3d p.3
See more: freed-teleman-gapped-boundary-3d p.4

Convention: the bordisms are the uncompleted Calaque–Scheimbauer spaces, lifted to the universe u; the empty manifold carries the unit intervals, and loops are arrows with paths from their ends to it. -/
def framedBordLoop : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2 :=
  loopGamma 1 framedBordThree emptyBordBase

variable {n : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- The target of the truncation of `Z` at the object `e` of `F⟨0⟩`: the looping of the
resolution of `A` at the image of `e` under the strict model of `Z`, a unit of the resolution
when `A` is symmetric monoidal. -/
abbrev truncationTarget (e : (F.obj (0 : ℕ)).Obj) (Z : (symmMonoidalFun F A).Obj) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  loopGamma 1 (symmMonoidalFun.resolution A)
    (NUpleSimplicialSpace.objMap ((symmMonoidalFun.strictify Z).app (0 : ℕ)) e)

/-- The truncation of a symmetric monoidal functor `Z` from `F` to `A` to the morphisms of degree at
least one between the unit and itself. When `F` is the 3-category of 3-framed bordisms of dimensions
zero to three and `e` is the empty manifold, it is the restriction `Z_{⟨1,2,3⟩}` of the fully
extended theory `Z` to the bordisms of dimensions one, two and three, with values in the
endomorphisms `ΩA` of the unit of `A`: a closed 1-manifold goes to the value of `Z` on it, an
endomorphism of the unit, and the bordisms between closed 1-manifolds to the morphisms between
these. The endomorphisms of the empty manifold are the bordisms of dimensions one, two and three
(`HigherFusion.exists_isWeakEquivalence_framedBordLoop`). It takes the values of `Z`: the value of
the truncation at a morphism of degree at least one from `e` to itself is the value of `Z` at this
morphism (`HigherFusion.π₀_mk_toCell_truncation`).

See more: freed-teleman-gapped-boundary-3d p.4
See more: freed-teleman-gapped-boundary-3d p.6
See more: freed-teleman-gapped-boundary-3d p.8

Convention: stated for every source and target and every base object e of F⟨0⟩, the source's case being framed bordisms and the empty manifold; as a coherent map keeps units only up to homotopy, ΩA is read in the resolution of A, levelwise equivalent to A, at the image of e. -/
def truncation (e : (F.obj (0 : ℕ)).Obj) (Z : (symmMonoidalFun F A).Obj) :
    (symmMonoidalFun (loopGamma 1 F e) (truncationTarget e Z)).Obj :=
  symmMonoidalFun.ofNatTrans (loopGammaMap 1 (symmMonoidalFun.strictify Z) rfl)

end HigherFusion

end
