/-
Topological quantum field theories based on a commutative Frobenius algebra.
-/
import Canon.Bordism.BallsRemoved
import Canon.Bordism.TQFT
import Canon.Frobenius.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Theories based on a commutative Frobenius algebra

A topological quantum field theory `Z` of dimension `d` gives the space `Z(S)` of the sphere
`S = S^(d - 1)` a multiplication, a unit and a trace: the values of `Z` on the ball with two balls
removed, on the ball, and on the sphere `S^d` with one ball removed.  The theory is based on a
commutative Frobenius algebra `A` when `Z(S)` with this structure is isomorphic to `A`.

## Main definition

* `BordismB.TQFT.IsBasedOn Z A`: the theory `Z` is based on the commutative Frobenius algebra `A`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped TensorProduct

universe u

noncomputable section

namespace BordismB

namespace TQFT

variable {m : ℕ} {F : Type u} [Field F]

/-- The topological quantum field theory `Z` of dimension `d = m + 1` over the field `F` is
**based on the commutative Frobenius algebra** `A`: the space `Z(S)` of the sphere `S = S^m`, with
the Frobenius algebra structure that `Z` induces on it, is isomorphic to `A` as a Frobenius
algebra.

The structure of `Z(S)` comes from three elementary cobordisms: the multiplication is the value
of `Z` on the ball with two balls removed `p`, a cobordism from `S ⊔ S` to `S`; the unit is the
value at `1` of `Z` on the ball `b`, a cobordism from the empty manifold to `S`; and the trace is
the value of `Z` on the sphere `S^d` with one ball removed `c`, a cobordism from `S` to the empty
manifold.  An isomorphism of Frobenius algebras is a linear isomorphism `e : Z(S) → A` with
`e (Z(p) (x ⊗ y)) = e x * e y`, `e (Z(b) 1) = 1` and `Z(c) x = ε (e x)`, where `ε` is the trace
(the counit) of `A`; here `Z(S) ⊗ Z(S)`, `F` and `Z(∅)` are read through the isomorphisms
`Z(S) ⊗ Z(S) ≅ Z(S ⊔ S)` and `F ≅ Z(∅)` of the theory.

See more: sawin-direct-sum-indecomposable-tqft p.4
See more: juhasz-tqft-via-surgery p.62
See more: sawin-direct-sum-indecomposable-tqft p.4
Convention: theories are `BordismB.TQFT m (ModuleCat F)`, indexed by the dimension `m` of the objects, the source's `d` being `m + 1`; a Frobenius algebra is an algebra with a coalgebra structure satisfying the Frobenius law (`FrobeniusAlgebra`), its trace being the counit; the three cobordisms are the elementary cobordisms `M₂¹`, `M₀¹` and `M₁⁰` of `BordismB.Hom.IsPuncturedElementary`: the classes of a bordism identified with the closed unit ball of `ℝ^d` minus two open balls (`BordismB.IsStandardBallMinusTwoBalls`), of a bordism identified with the closed unit ball (`BordismB.IsStandardBall`), and of such a ball with the opposite orientation. -/
def IsBasedOn (Z : TQFT m (ModuleCat.{u} F)) (A : Type*) [CommRing A] [Algebra F A]
    [Coalgebra F A] [FrobeniusAlgebra F A] : Prop :=
  ∃ (p : ClosedOrientedManifold.sphere m ⊗ ClosedOrientedManifold.sphere m ⟶
        ClosedOrientedManifold.sphere m)
    (b : 𝟙_ (ClosedOrientedManifold m) ⟶ ClosedOrientedManifold.sphere m)
    (c : ClosedOrientedManifold.sphere m ⟶ 𝟙_ (ClosedOrientedManifold m))
    (e : Z.obj (ClosedOrientedManifold.sphere m) ≃ₗ[F] A),
    (∃ (W : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
        (ClosedOrientedManifold.sphere m)) (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))),
      IsStandardBallMinusTwoBalls W ι ∧ p = Hom.mk W) ∧
    (∃ (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
        (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))), IsStandardBall W ι ∧ b = Hom.mk W) ∧
    (∃ (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
        (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))),
      IsStandardBall W ι ∧ c = Hom.mk W.reverse) ∧
      (∀ x y : Z.obj (ClosedOrientedManifold.sphere m),
        e ((μ Z.toFunctor _ _ ≫ Z.map p).hom (x ⊗ₜ[F] y)) = e x * e y) ∧
      e ((ε Z.toFunctor ≫ Z.map b).hom (1 : F)) = 1 ∧
      ∀ x : Z.obj (ClosedOrientedManifold.sphere m),
        (Z.map c ≫ η Z.toFunctor).hom x = Coalgebra.counit (R := F) (e x)

end TQFT

end BordismB
