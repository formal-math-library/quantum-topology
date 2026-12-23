/-
Four-dimensional field theories with semisimple fusion algebra.
-/
import Canon.Bordism.SurgerySemisimple
import Canon.Bordism.SemisimpleLocalOperators
import Canon.Bordism.DisjointUnion
import Canon.Bordism.Monoidal
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimple fusion algebras and semisimple theories

The value `Z(S² × S¹)` of a four-dimensional theory is a commutative algebra, its fusion algebra:
the product is given by the 3-dimensional pair of pants times the circle and the unit by
`D³ × S¹`.

## Main definitions

* `BordismB.IsPantsTimesCircle W e ι`: `W` is the ball minus two balls times the circle.
* `BordismB.TQFT.HasSemisimpleFusionAlgebra Z`: the fusion algebra of `Z` is semisimple.
* `BordismB.TQFT.IsSemisimple Z`: `Z` is semisimple, both `Z(S³)` and `Z(S² × S¹)` being so.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace BordismB

/-- The bordism `W` from two copies of `Y` to `Y` is the pair of pants times the circle: the map
`ι` realises it as the domain `(D³ minus the open balls of radius 1/4 about (∓1/2, 0, 0)) × S¹` of
`ℝ³ × S¹`, the two incoming ends being the boundaries about the two holes, by `x ↦ c + x / 4`,
and the outgoing end the outer boundary, all read through the identification `e` of `Y` with
`S² × S¹`. -/
def IsPantsTimesCircle {Y : ClosedOrientedManifold 3} (W : BordismB (Y.sum Y) Y)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle) : Prop :=
  IsDomain (I := (𝓡 3).prod (𝓡 1))
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) W ι ∧
    Set.range ι = (Metric.closedBall 0 1 \
      (Metric.ball (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
        Metric.ball (EuclideanSpace.single 0 (1 / 2)) (1 / 4))) ×ˢ Set.univ ∧
    (∀ y, ι (W.inEnd (Sum.inl y)) =
      (EuclideanSpace.single 0 (-(1 / 2)) + (1 / 4 : ℝ) • ((e y).1 : EuclideanSpace ℝ (Fin 3)),
        (e y).2)) ∧
    (∀ y, ι (W.inEnd (Sum.inr y)) =
      (EuclideanSpace.single 0 (1 / 2) + (1 / 4 : ℝ) • ((e y).1 : EuclideanSpace ℝ (Fin 3)),
        (e y).2)) ∧
    ∀ y, ι (W.outEnd y) = (((e y).1 : EuclideanSpace ℝ (Fin 3)), (e y).2)

namespace TQFT

/-- The **fusion algebra** of the four-dimensional theory `Z`, the space `Z(S² × S¹)` with the
product of the pair of pants times the circle and the vector of `D³ × S¹` as unit, is
**semisimple**: it is isomorphic, with product and unit, to a commutative algebra over `k` which
is semisimple as a ring.

See more: reutter-semisimple-4-dimensional p.9
See more: reutter-semisimple-4-dimensional p.7
Convention: the second of the two conditions of the source's semisimplicity, asked for every manifold identified with `S² × S¹` and all bordisms so described, which give the same classes; `IsSemisimpleRing` is Mathlib's; `k` may be any commutative ring, a field in the source. -/
def HasSemisimpleFusionAlgebra {k : Type u} [CommRing k] (Z : TQFT 3 (ModuleCat.{u} k)) : Prop :=
  ∀ (Y : ClosedOrientedManifold 3)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
    (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle)
    (P : BordismB (Y.sum Y) Y) (ι' : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle),
    Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e →
      IsThickenedCircle W e ι → IsPantsTimesCircle P e ι' →
        ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : Z.obj Y ≃ₗ[k] R),
          φ ((ε Z.toFunctor ≫
            Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1 ∧
          (∀ x y : Z.obj Y, φ ((μ Z.toFunctor Y Y ≫
            Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) = φ x * φ y) ∧
          IsSemisimpleRing R

/-- An oriented field theory `Z` of dimension four is **semisimple** when both of its algebras
are semisimple: the algebra of local operators, which is the space `Z(S³)`, and the fusion
algebra, which is the space `Z(S² × S¹)`.

See more: reutter-semisimple-4-dimensional p.9
See more: reutter-semisimple-4-dimensional p.7
Convention: `k` may be any commutative ring, the source's being an algebraically closed field; the unit of the fusion algebra is `D³ × S¹`. -/
def IsSemisimple {k : Type u} [CommRing k] (Z : TQFT 3 (ModuleCat.{u} k)) : Prop :=
  Z.HasSemisimpleLocalOperators ∧ Z.HasSemisimpleFusionAlgebra

end TQFT

end BordismB
