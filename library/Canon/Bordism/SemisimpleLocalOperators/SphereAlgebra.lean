/-
Four-dimensional field theories whose algebra of the sphere times surfaces is semisimple.
-/
import Canon.Bordism.Domain
import Canon.Bordism.Ends
import Canon.Bordism.TQFT
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimple sphere algebras

For a four-dimensional theory `Z` the spaces `Z(S² × X)` of the closed 1-manifolds `X` are those of
a two-dimensional theory, whose bordisms are the surfaces times the sphere.  So `Z(S² × S¹)` is a
commutative algebra, with the product of `S²` times the pair of pants and the unit `S² × D²`.

## Main definitions

* `BordismB.IsSphereTimesDisc W e ι`: `W` is the sphere times the disc.
* `BordismB.IsSphereTimesPants P e ι`: `P` is the sphere times the disc minus two discs.
* `BordismB.TQFT.HasSemisimpleSphereAlgebra Z`: the algebra so given by `Z` is semisimple.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace BordismB

/-- The bordism `W` from the empty manifold to `Y` is `S² × D²`: the map `ι` realises it as this
domain of `S² × ℝ²` with the product orientation, and carries the outgoing end to the boundary
`S² × S¹` as `e` identifies it. -/
def IsSphereTimesDisc {Y : ClosedOrientedManifold 3}
    (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (ι : W.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) W ι ∧
    Set.range ι = Set.univ ×ˢ Metric.closedBall 0 1 ∧
    ∀ y, ι (W.outEnd y) = ((e y).1, Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))

/-- The bordism `P` from two copies of `Y` to `Y` is the sphere times the pair of pants: the map
`ι` realises it as the domain `S² × (D² minus the open discs of radius 1/4 about (∓1/2, 0))` of
`S² × ℝ²`, the two incoming ends being the boundaries about the two holes, by `z ↦ c + z / 4`, and
the outgoing end the outer boundary, all read through the identification `e` of `Y` with
`S² × S¹`. -/
def IsSphereTimesPants {Y : ClosedOrientedManifold 3} (P : BordismB (Y.sum Y) Y)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (ι : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) P ι ∧
    Set.range ι = Set.univ ×ˢ (Metric.closedBall 0 1 \
      (Metric.ball (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
        Metric.ball (EuclideanSpace.single 0 (1 / 2)) (1 / 4))) ∧
    (∀ y, ι (P.inEnd (Sum.inl y)) = ((e y).1, EuclideanSpace.single 0 (-(1 / 2)) +
      (1 / 4 : ℝ) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) ∧
    (∀ y, ι (P.inEnd (Sum.inr y)) = ((e y).1, EuclideanSpace.single 0 (1 / 2) +
      (1 / 4 : ℝ) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) ∧
    ∀ y, ι (P.outEnd y) = ((e y).1, Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))

namespace TQFT

/-- The **sphere algebra** of the four-dimensional theory `Z`, the space `Z(S² × S¹)` with the
product of `S²` times the pair of pants and the vector of `S² × D²` as unit, is **semisimple**: it
is isomorphic, with product and unit, to a commutative algebra over `k` which is semisimple as a
ring.

See more: reutter-semisimple-4-dimensional p.6
Convention: the Frobenius algebra which the source gives for every closed manifold `M`, here for `M = S²` and the circle, not its fusion algebra; asked for every manifold identified with `S² × S¹` and all bordisms so described, which give the same classes; `IsSemisimpleRing` is Mathlib's; `k` may be any commutative ring, a field in the source. -/
def HasSemisimpleSphereAlgebra {k : Type u} [CommRing k] (Z : TQFT 3 (ModuleCat.{u} k)) : Prop :=
  ∀ (Y : ClosedOrientedManifold 3)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
    (ι : W.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
    (P : BordismB (Y.sum Y) Y)
    (ι' : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)),
    Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e →
      IsSphereTimesDisc W e ι → IsSphereTimesPants P e ι' →
        ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : Z.obj Y ≃ₗ[k] R),
          φ ((ε Z.toFunctor ≫
            Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1 ∧
          (∀ x y : Z.obj Y, φ ((μ Z.toFunctor Y Y ≫
            Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) = φ x * φ y) ∧
          IsSemisimpleRing R

end TQFT

end BordismB
