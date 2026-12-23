/-
Four-dimensional field theories in which surgery on circles can be undone by local operators.
-/
import Canon.Bordism.Domain
import Canon.Bordism.Ends
import Canon.Bordism.TQFT
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Field theories semisimple for surgery on circles

The product `S² × S¹` bounds `D³ × S¹` and `S² × D²`.  For a field theory `Z` of dimension four
the first gives a vector of `Z(S² × S¹)`; the second, with an open ball removed from its interior,
gives a linear map `Z(S³) → Z(S² × S¹)`.  The theory is surgery semisimple when the vector is in
the image of the map: replacing an embedded `D³ × S¹` by `S² × D²` then costs no more than the
insertion of a point operator.

## Main definitions

* `BordismB.IsThickenedCircle W e ι`: `W` is `D³ × S¹` with boundary `S² × S¹`.
* `BordismB.IsPuncturedSphereDisc P e ι Φ`: `P` is `S² × D²` minus an open ball, from `S³` to
  `S² × S¹`.
* `BordismB.TQFT.IsSurgerySemisimple Z`: `Z(D³ × S¹)` lies in the image of `Z(P)`.
* `BordismB.TQFT.IsConnectedSumSemisimple Z`: `Z(D³ × S¹)` lies in the span of the vectors of
  the connected sums of `S² × D²` with closed manifolds.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB

/-- The bordism `W` from the empty manifold to `Y` is `D³ × S¹`: the map `ι` realises it as this
domain of `ℝ³ × S¹` with the product orientation, and carries the outgoing end to the boundary
`S² × S¹` as `e` identifies it. -/
def IsThickenedCircle {Y : ClosedOrientedManifold 3}
    (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle) : Prop :=
  IsDomain (I := (𝓡 3).prod (𝓡 1))
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) W ι ∧
    Set.range ι = Metric.closedBall 0 1 ×ˢ Set.univ ∧
    ∀ y, ι (W.outEnd y) = (((e y).1 : EuclideanSpace ℝ (Fin 3)), (e y).2)

/-- The bordism `P` from `S³` to `Y` is `S² × D²` with an open ball removed from its interior:
the map `ι` realises it as this domain of `S² × ℝ²` with the product orientation, the ball being
the image under the chart `Φ` of the open unit ball, the incoming sphere the image of the unit
sphere under `Φ`, and the outgoing end the boundary `S² × S¹` as `e` identifies it. -/
def IsPuncturedSphereDisc {Y : ClosedOrientedManifold 3}
    (P : BordismB (ClosedOrientedManifold.sphere 3) Y)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (ι : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 4))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∞) : Prop :=
  IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) P ι ∧
    Metric.closedBall 0 1 ⊆ Φ.source ∧
    Φ '' Metric.closedBall 0 1 ⊆ Set.univ ×ˢ Metric.ball 0 1 ∧
    Set.range ι = (Set.univ ×ˢ Metric.closedBall 0 1) \ Φ '' Metric.ball 0 1 ∧
    (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ι (P.inEnd z) = Φ (z : EuclideanSpace ℝ (Fin 4))) ∧
    ∀ y, ι (P.outEnd y) = ((e y).1, Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))

namespace TQFT

variable {k : Type u} [CommRing k]

/-- A four-dimensional theory `Z` is **surgery semisimple** when the vector which `D³ × S¹`
gives in `Z(S² × S¹)`, the image of `1`, lies in the image of the linear map
`Z(S³) → Z(S² × S¹)` of `S² × D²` with an open ball removed from its interior.  Both bordisms
induce on their boundary the product orientation of `S² × S¹`, with which it is read.

See more: standard textbooks
Convention: `D³ × S¹`, `S² × D²` carry product orientations in this order, giving `S² × S¹` one orientation; asked for every `Y` identified with `S² × S¹` and every two bordisms so described, which by uniqueness of collars and of embedded balls are the same two classes up to that identification. -/
def IsSurgerySemisimple (Z : TQFT 3 (ModuleCat.{u} k)) : Prop :=
  ∀ (Y : ClosedOrientedManifold 3)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
    (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle)
    (P : BordismB (ClosedOrientedManifold.sphere 3) Y)
    (ι' : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 4))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∞),
    Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e →
      IsThickenedCircle W e ι → IsPuncturedSphereDisc P e ι' Φ →
        (ε Z.toFunctor ≫ Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k) ∈
          LinearMap.range
            (Z.map (Hom.mk P : ClosedOrientedManifold.sphere 3 ⟶ Y)).hom

/-- A four-dimensional theory `Z` is **connected-sum semisimple** when the vector of `D³ × S¹` in
`Z(S² × S¹)` lies in the linear span of the vectors `Z((S² × D²) # X)`, where `X` runs over the
closed oriented 4-manifolds and the sum is formed in the interior.

See more: standard textbooks
Convention: `(S² × D²) # X` is `X` less a ball, any bordism `∅ → S³`, composed with `S² × D²` less a ball; `D³ × S¹`, `S² × D²` carry product orientations in this order; asked for all `Y` identified with `S² × S¹` and all such bordisms, one class each by uniqueness of collars and of embedded balls. -/
def IsConnectedSumSemisimple (Z : TQFT 3 (ModuleCat.{u} k)) : Prop :=
  ∀ (Y : ClosedOrientedManifold 3)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
    (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle)
    (P : BordismB (ClosedOrientedManifold.sphere 3) Y)
    (ι' : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 4))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∞),
    Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e →
      IsThickenedCircle W e ι → IsPuncturedSphereDisc P e ι' Φ →
        (ε Z.toFunctor ≫ Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k) ∈
          Submodule.span k (Set.range
            fun X : 𝟙_ (ClosedOrientedManifold 3) ⟶ ClosedOrientedManifold.sphere 3 =>
              (ε Z.toFunctor ≫ Z.map X ≫
                Z.map (Hom.mk P : ClosedOrientedManifold.sphere 3 ⟶ Y)).hom (1 : k))

end TQFT

end BordismB
