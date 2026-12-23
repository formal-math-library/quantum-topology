/-
Topological field theories whose algebra of local operators is semisimple.
-/
import Canon.Bordism.BallsRemoved
import Canon.Bordism.TQFT
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimple algebras of local operators

For `m ≥ 1` the value `Z(S^m)` of a field theory `Z` of dimension `m + 1` is a commutative
algebra, whose product is given by the ball with two balls removed and whose unit is given by the
ball: the algebra of local operators of `Z`.

## Main definitions

* `BordismB.TQFT.HasSemisimpleLocalOperators Z`: this algebra is semisimple.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

universe u

namespace BordismB

namespace TQFT

/-- The **algebra of local operators** of the theory `Z`, the space `Z(S^m)` with the product of
the ball with two balls removed and the vector of the ball as unit, is **semisimple**: it is
isomorphic, with product and unit, to a commutative algebra over `k` which is semisimple as a
ring.  For every theory `Z(S^m)` with this product and unit is a commutative algebra `A`, and the
condition says that `A` is a semisimple ring: `BordismB.TQFT.exists_localOperatorAlgebra`.  Both
pieces exist, by `HandleCalculus.exists_standardBall` and
`HandleCalculus.exists_standardBallMinusTwoBalls`.  Over a field it is the same to ask that an
algebra on which `Z` is based be semisimple, that is, an algebra of finite dimension whose Jacobson
radical is zero.

See more: reutter-semisimple-4-dimensional p.7
See more: reutter-semisimple-4-dimensional p.9
See more: reutter-semisimple-4-dimensional p.6
Convention: generalised to dimensions `m + 1 ≥ 2` (`m` nonzero, so the product is commutative, p.6) and any commutative ring; one of the two conditions of semisimplicity, the whole being `IsSemisimple`; semisimple is Mathlib's `IsSemisimpleRing`; bordisms identified with the pieces give one class each. -/
def HasSemisimpleLocalOperators {m : ℕ} [NeZero m] {k : Type u} [CommRing k]
    (Z : TQFT m (ModuleCat.{u} k)) : Prop :=
  ∀ (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
    (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1)))
    (P : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
      (ClosedOrientedManifold.sphere m))
    (ι' : P.carrier → EuclideanSpace ℝ (Fin (m + 1))),
    IsStandardBall W ι → IsStandardBallMinusTwoBalls P ι' →
      ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R)
        (φ : Z.obj (ClosedOrientedManifold.sphere m) ≃ₗ[k] R),
        φ ((ε Z.toFunctor ≫ Z.map (Hom.mk W :
          𝟙_ (ClosedOrientedManifold m) ⟶ ClosedOrientedManifold.sphere m)).hom (1 : k)) = 1 ∧
        (∀ x y : Z.obj (ClosedOrientedManifold.sphere m),
          φ ((μ Z.toFunctor _ _ ≫ Z.map (Hom.mk P :
            ClosedOrientedManifold.sphere m ⊗ ClosedOrientedManifold.sphere m ⟶
              ClosedOrientedManifold.sphere m)).hom (x ⊗ₜ[k] y)) = φ x * φ y) ∧
        IsSemisimpleRing R

end TQFT

end BordismB
