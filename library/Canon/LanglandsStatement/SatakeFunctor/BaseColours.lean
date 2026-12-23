import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily

/-!
# The sheaves on tuples in the families over the operations

A point of either family of spaces has a tuple of points of the curve, so sheaves on the tuples
pull back to both.  Over base colours, where a point is no more than its tuple, this puts the
crystals on the powers of the curve into both families.

## Main definitions

* `LanglandsStatement.automorphicPoints.toTuples`: the tuple of a point.
* `LanglandsStatement.tupleSheaves X`: the crystals on tuples over base colours, with their
  pullbacks `representationPullback` and `automorphicPullback`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace LanglandsStatement

/-- The tuple of a chain, over its operation and its algebra. -/
def ChainPoint.toTuples {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    [IsProper X.hom] (G : Over (Spec (CommRingCat.of k))) [GrpObj G] :
    ChainPoint.{u, u + 1} X G ⥤ (operationTupleFunctor X).Elements where
  obj A := ⟨(A.operation, A.algebra), ⟨⟨A.points, A.disjoint⟩⟩⟩
  map f := CategoryOfElements.homMk _ _ (f.operation, f.map)
    (congrArg ULift.up (Subtype.ext (funext fun i => (f.points_eq i).symm)))
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- The tuple of a point of the local Hecke spaces. -/
def automorphicPoints.toTuples : (automorphicPoints k H X).left ⟶ (operationTuples X).left :=
  pullback.lift (pullback.fst _ _)
    (automorphicPoints.toChains k H X ≫
      nerveMap (RootedChainPoint.toChain k H X ⋙ ChainPoint.toTuples X (hopfGroup k H)))
    (by
      rw [Category.assoc]
      exact pullback.condition)

/-- The tuple of a point lies over its operation and algebra. -/
lemma automorphicPoints.toTuples_hom :
    automorphicPoints.toTuples k H X ≫ (operationTuples X).hom = (automorphicPoints k H X).hom :=
  pullback.lift_fst _ _ _

variable {k} [CharZero k] (W : Prestack k)

/-- The operation of a tuple. -/
abbrev operationTuples.toOperation :
    (operationTuples X).left ⟶ nerve FactorisationOperation.{u + 1} :=
  (operationTuples X).hom ≫ fst _ _

/-- The sheaves on the tuples over the tuples of colours of base kind: the crystals on the powers
of the curve, with pullback along maps of labels and tensor product. -/
def tupleSheaves : (sheafFamily (operationTuples.toOperation X)
    (operationTuples.toAlgebras X)).Subcomplex :=
  InfinityCat.fullSubcomplex _ {x | ∀ a, ((x.1.obj 0).colour a).isHecke = false}

/-- Sheaves on tuples among those on the spaces on which representations live. -/
def representationPullback : (tupleSheaves X : SSet.{u + 1}) ⟶
    sheafFamily (representationPoints.toOperation X W) (representationPoints.toAlgebras X W) :=
  (tupleSheaves X).ι ≫ sheafFamily.pullback (representationPoints X W).hom rfl rfl

/-- Sheaves on tuples among those on the local Hecke spaces: over base colours a point is its
tuple, and the crystals on the powers of the curve pull back along it.

See more: zhu-intro-affine-grassmannians p.43 ; glc-i-construction-functor p.10
Convention: along an operation the pullback is to the space of chains of the operation, by the tuple of a chain. -/
def automorphicPullback : (tupleSheaves X : SSet.{u + 1}) ⟶ localHeckeSheaves k H X :=
  (tupleSheaves X).ι ≫ sheafFamily.pullback (automorphicPoints.toTuples k H X)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ fst _ _) (automorphicPoints.toTuples_hom k H X)))
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ snd _ _) (automorphicPoints.toTuples_hom k H X)))

end LanglandsStatement

end
