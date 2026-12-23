/-
The braided category that the truncation of a framed theory assigns to the bounding circle.
-/
import Canon.HigherCat.InvertibleTheories
import Canon.HigherFusion.GappedBoundary.CircleValue.Discs
import Canon.HigherFusion.GappedBoundary.Truncation
import Canon.Lemmas.RefinedNotions.OnceExtended.EmptyBord
import Canon.Published3.SimplicialSet.InjectivelyFibrant

/-!
# The value of a truncated theory at the bounding circle

The truncation of a fully extended theory of dimension three has values at closed curves, at the
surfaces between them and at the 3-dimensional bordisms between those, and none at a point. Its
value at the bounding circle is a braided category: a disc with two holes multiplies the states on
the circle, and moving the holes round each other exchanges the factors.

## Main definitions

* `RefinedNotions.OnceExtended.IsTruncationValue T B`: the braided category `B` is the value of the
  truncation of `T` at the bounding circle.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace AdditionalLemmas

noncomputable section

namespace RefinedNotions.OnceExtended

universe v w

/-- The braided category `B` is the value at the bounding circle of `F`, a theory on closed curves,
on the surfaces between them and on the 3-dimensional bordisms between those that extends to all
bordisms: up to an equivalence `k` of targets `F` is the restriction of a strict functor `f`, and
`B` is the category of states of `f` on the circle. -/
def IsCircleValue {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (F : (symmMonoidalFun (loopGamma 1 (PBordFrGamma 3 3) emptyBord) D).Obj) (B : Type w)
    [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] : Prop :=
  ∃ (R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (f : PBordFrGamma 3 3 ⟶ R)
    (k : D ⟶ loopGamma 1 R (objMap (f.app (0 : ℕ)) emptyBord)) (_ : Discs.Comparisons f B),
      IsSymmetricMonoidal R ∧ Published3.IsInjectivelyFibrant (Functor.uncurry.obj R) ∧
        (∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) ∧
          (∀ m K, IsWeakEquivalence ((k.app m).app K)) ∧
            SSet.π₀.mk ((symmMonoidalFun.postcomp _ k).app (op ⦋0⦌) F) =
              SSet.π₀.mk (symmMonoidalFun.ofNatTrans (loopGammaMap 1 f rfl))

/-- The braided category `B` is the value at the bounding circle of the truncation of the framed
theory `T`: of the theory that is `T` on closed curves, on the surfaces between them and on the
3-dimensional bordisms between those. The objects of `B` are the states on the circle, and its
morphisms are the 2-morphisms between states. The tensor product is given by the disc with two
holes, the braiding moves the holes round each other, and the unit is the state of the disc without
holes. For a Turaev–Viro theory this is the modular fusion category of the associated
Reshetikhin–Turaev theory.

Every truncation is, up to equivalence, the restriction of a strict functor on all bordisms
(`exists_isWeakEquivalence_truncation`), and all functors with this restriction give the same
braided category (`exists_braided_of_loops`).

Convention: any target; the truncation is read as the restriction of some strict functor on all bordisms, and B does not depend on that functor; no linear structure on B.

See more: freed-teleman-gapped-boundary-3d p.6
See more: freed-teleman-gapped-boundary-3d p.3 -/
def IsTruncationValue {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (T : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) (B : Type w) [Category.{v} B]
    [MonoidalCategory B] [BraidedCategory B] : Prop :=
  IsCircleValue (HigherFusion.truncation emptyBord T) B

end RefinedNotions.OnceExtended

end
