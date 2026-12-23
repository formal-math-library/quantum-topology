/-
The elementary cobordisms cut out of balls, spheres and cylinders by removing balls.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Monoidal
import Canon.Bordism.OfDiffeo
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.SphereReflection
import Canon.Manifold.Orientation.Euclidean

/-!
# Elementary cobordisms with balls removed

Fix the dimension `d = m + 1` of cobordisms and write `S` for the sphere `S^m`.  Six kinds of
oriented cobordisms give a topological field theory of dimension `d` its algebraic structure on
the value of `S`: the ball with two balls removed (the product), the ball (the unit), the sphere
`S^d` with one ball removed (the trace), the sphere `S^d` with two balls removed (the pairing),
the connected sum of two balls (the copairing), and the cylinder over a connected manifold `Y`
with one ball removed (the action on the value of `Y`).

## Main definitions

* `BordismB.Hom.IsPuncturedElementary f`: the morphism `f` of the oriented bordism category is
  one of these elementary cobordisms.
* `BordismB.IsEuclideanDomain W ι`: the map `ι` realises the bordism `W` as a closed domain of
  `ℝ^(m + 1)` with its orientation.
* `BordismB.IsStandardBall W ι`, `BordismB.IsStandardBallMinusTwoBalls W ι`: the map `ι`
  identifies the bordism `W` with the closed unit ball of `ℝ^(m + 1)`; with the closed unit ball
  minus two open balls.
* `BordismB.IsCylinderMinusBall W ι Φ`: the map `ι` identifies the bordism `W` with the
  complement, in the cylinder over `Y`, of the open ball cut out by the chart `Φ`.
* `BordismB.sphereFlip m`: the isomorphism of the bordism category from `S` to `S` with the
  opposite orientation given by a reflection.

## Implementation notes

Morphisms of the bordism category are classes of bordisms up to orientation-preserving
diffeomorphism fixing the ends.  A bordism carries collars of its ends, which a description of
its manifold and of the parametrisation of its boundary does not fix; by uniqueness of collars
they do not change the class.  For a connected manifold `Y` of dimension at least one, the disc
theorem of Palais and Cerf (not proved here) says that any two ways of removing a ball from the
cylinder over `Y` give the same class.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ}

/-- The map `ι` realises the bordism `W` as a closed domain of `ℝ^(m + 1)` with its orientation:
it is injective and smooth, a map from a manifold into `W` is smooth at a point as soon as its
composite with `ι` is, and `ι` preserves orientation for the standard orientation of
`ℝ^(m + 1)`. -/
def IsEuclideanDomain {M N : ClosedOrientedManifold m} (W : BordismB M N)
    (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))) : Prop :=
  Function.Injective ι ∧
    ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ ι ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
      (J : ModelWithCorners ℝ E H) {X : Type} [TopologicalSpace X] [ChartedSpace H X]
      (f : X → W.carrier) (x : X),
      ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ (ι ∘ f) x →
        ContMDiffAt J (𝓡∂ (m + 1)) ∞ f x) ∧
    W.orientation.Preserves (Manifold.Orientation.euclidean (m + 1)) ι

/-- The map `ι` identifies the bordism `W`, from the empty manifold to the sphere `S^m`, with the
closed unit ball of `ℝ^(m + 1)`: it realises `W` as a closed domain of `ℝ^(m + 1)` with its
orientation (`BordismB.IsEuclideanDomain`), its image is the closed unit ball, and the outgoing
sphere is carried to the boundary of the ball by the inclusion of `S^m` in `ℝ^(m + 1)`. -/
def IsStandardBall
    (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
    (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))) : Prop :=
  W.IsEuclideanDomain ι ∧
    Set.range ι = Metric.closedBall 0 1 ∧
    ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ι (W.outCollar (Manifold.halfLineMk 0, z)) = z

/-- The map `ι` identifies the bordism `W`, from two copies of the sphere `S^m` to `S^m`, with
the closed unit ball of `ℝ^(m + 1)` minus the open balls of radius `1 / 4` about the points
`(-1 / 2, 0, …, 0)` and `(1 / 2, 0, …, 0)`: it realises `W` as a closed domain of `ℝ^(m + 1)`
with its orientation (`BordismB.IsEuclideanDomain`), its image is that set, the first and the
second incoming sphere are carried to the spheres about the two holes by
`z ↦ (-1 / 2, 0, …, 0) + z / 4` and `z ↦ (1 / 2, 0, …, 0) + z / 4`, and the outgoing sphere is
carried to the unit sphere by the inclusion of `S^m` in `ℝ^(m + 1)`. -/
def IsStandardBallMinusTwoBalls
    (W : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
      (ClosedOrientedManifold.sphere m))
    (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))) : Prop :=
  W.IsEuclideanDomain ι ∧
    Set.range ι = Metric.closedBall 0 1 \
      (Metric.ball (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
        Metric.ball (EuclideanSpace.single 0 (1 / 2)) (1 / 4)) ∧
    (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ι (W.inCollar (Manifold.halfLineMk 0, Sum.inl z)) =
        EuclideanSpace.single 0 (-(1 / 2)) + (1 / 4 : ℝ) • (z : EuclideanSpace ℝ (Fin (m + 1)))) ∧
    (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ι (W.inCollar (Manifold.halfLineMk 0, Sum.inr z)) =
        EuclideanSpace.single 0 (1 / 2) + (1 / 4 : ℝ) • (z : EuclideanSpace ℝ (Fin (m + 1)))) ∧
    ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ι (W.outCollar (Manifold.halfLineMk 0, z)) = z

/-- The map `ι` identifies the bordism `W`, from the disjoint union of the sphere `S^m` and `Y`
to `Y`, with the cylinder `[0, 1] × Y` minus an open ball.  The ball is cut out by `Φ`, a
diffeomorphism from an open set of `ℝ^(m + 1)` containing the closed unit ball onto an open set
of the cylinder: it is the image of the open unit ball.  The map `ι` is injective and smooth, a
map from a manifold into `W` is smooth at a point as soon as its composite with `ι` is, `ι`
carries the orientation of `W` to that of the cylinder, and its image is the complement of the
ball.  The incoming sphere is carried to the boundary of the ball by `z ↦ Φ z`, and the incoming
and the outgoing copy of `Y` are carried to the two ends `{0} × Y` and `{1} × Y` of the cylinder,
by its own parametrisations of them. -/
def IsCylinderMinusBall {Y : ClosedOrientedManifold m}
    (W : BordismB ((ClosedOrientedManifold.sphere m).sum Y) Y)
    (ι : W.carrier → (cylinder Y).carrier)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1))) (cylinder Y).carrier ∞) : Prop :=
  Function.Injective ι ∧
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ι ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
      (J : ModelWithCorners ℝ E H) {X : Type} [TopologicalSpace X] [ChartedSpace H X]
      (f : X → W.carrier) (x : X),
      ContMDiffAt J (𝓡∂ (m + 1)) ∞ (ι ∘ f) x → ContMDiffAt J (𝓡∂ (m + 1)) ∞ f x) ∧
    W.orientation.Preserves (cylinder Y).orientation ι ∧
    Metric.closedBall 0 1 ⊆ Φ.source ∧
    Set.range ι = (Φ '' Metric.ball 0 1)ᶜ ∧
    (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ι (W.inCollar (Manifold.halfLineMk 0, Sum.inl z)) = Φ z) ∧
    (∀ y : Y.carrier, ι (W.inCollar (Manifold.halfLineMk 0, Sum.inr y)) =
      (cylinder Y).inCollar (Manifold.halfLineMk 0, y)) ∧
    ∀ y : Y.carrier, ι (W.outCollar (Manifold.halfLineMk 0, y)) =
      (cylinder Y).outCollar (Manifold.halfLineMk 0, y)

/-- The isomorphism of the oriented bordism category from the sphere `S^m` to the sphere with the
opposite orientation which the reflection `z ↦ (-z₀, z₁, …, z_m)` gives: the class of the
cylinder over `S^m` whose outgoing end is read through the reflection. -/
def sphereFlip (m : ℕ) :
    ClosedOrientedManifold.sphere m ≅ (ClosedOrientedManifold.sphere m).reverse :=
  ClosedOrientedManifold.isoOfDiffeo (sphereReflection m) (preserves_sphereReflection m)

/-- The morphism `f` of the oriented bordism category of dimension `d = m + 1` is one of the
**elementary cobordisms** `M_j^k` obtained by removing balls.  Write `S` for the sphere `S^m`.
The elementary cobordisms are the following classes of bordisms.

1. `M₂¹`, from `S ⊔ S` to `S`: the `d`-ball with two `d`-balls removed, the class of a bordism
   identified with the closed unit ball of `ℝ^d` minus two open balls, the unit sphere being
   the outgoing end (`BordismB.IsStandardBallMinusTwoBalls`).
2. `M₀¹`, from the empty manifold to `S`: the `d`-ball, the class of a bordism identified with
   the closed unit ball of `ℝ^d` (`BordismB.IsStandardBall`).
3. `M₁⁰`, from `S` to the empty manifold: the sphere `S^d` with one `d`-ball removed, the class
   of the `d`-ball with the opposite orientation, its boundary sphere being the incoming end.
4. `M₂⁰`, from `S ⊔ S` to the empty manifold: the sphere `S^d` with two `d`-balls removed, the
   class of the cylinder `[0, 1] × S` with both ends incoming, the end `{1} × S` through a
   reflection of `S`.
5. `M₀²`, from the empty manifold to `S ⊔ S`: the connected sum of two `d`-balls, the class of
   the cylinder `[0, 1] × S` with both ends outgoing, the end `{0} × S` through a reflection
   of `S`.
6. `M_{1,Y}^Y`, from `S ⊔ Y` to `Y`, for a connected closed oriented manifold `Y`: the cylinder
   `[0, 1] × Y` with one `d`-ball removed, the class of a bordism identified with the complement
   of an open ball in the cylinder over `Y` (`BordismB.IsCylinderMinusBall`).

See more: sawin-direct-sum-indecomposable-tqft p.3
See more: sawin-direct-sum-indecomposable-tqft p.4
See more: sawin-direct-sum-indecomposable-tqft p.3
Convention: the sphere `S^d` with one ball removed is a `d`-ball with the opposite orientation; with two balls removed, and likewise the connected sum of two balls, it is the cylinder over `S` with both ends on one side, one of them read through a reflection of `S`, which makes the orientations fit. -/
inductive Hom.IsPuncturedElementary : ∀ {X Y : ClosedOrientedManifold m}, (X ⟶ Y) → Prop
  | ballMinusTwoBalls
      (W : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
        (ClosedOrientedManifold.sphere m))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))) (h : IsStandardBallMinusTwoBalls W ι) :
      Hom.IsPuncturedElementary (Hom.mk W)
  | ball (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))) (h : IsStandardBall W ι) :
      Hom.IsPuncturedElementary (Hom.mk W)
  | sphereMinusBall
      (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))) (h : IsStandardBall W ι) :
      Hom.IsPuncturedElementary (Hom.mk W.reverse)
  | sphereMinusTwoBalls :
      Hom.IsPuncturedElementary
        (((sphereFlip m).hom ▷ ClosedOrientedManifold.sphere m) ≫
          (Hom.mk (cylinder (ClosedOrientedManifold.sphere m)).bendOut :
            (ClosedOrientedManifold.sphere m).reverse ⊗ ClosedOrientedManifold.sphere m ⟶
              𝟙_ (ClosedOrientedManifold m)))
  | sumOfTwoBalls :
      Hom.IsPuncturedElementary
        ((Hom.mk (cylinder (ClosedOrientedManifold.sphere m)).bendIn :
            𝟙_ (ClosedOrientedManifold m) ⟶
              ClosedOrientedManifold.sphere m ⊗ (ClosedOrientedManifold.sphere m).reverse) ≫
          (ClosedOrientedManifold.sphere m ◁ (sphereFlip m).inv))
  | cylinderMinusBall {Y : ClosedOrientedManifold m} (hY : ConnectedSpace Y.carrier)
      (W : BordismB ((ClosedOrientedManifold.sphere m).sum Y) Y)
      (ι : W.carrier → (cylinder Y).carrier)
      (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1))
        (EuclideanSpace ℝ (Fin (m + 1))) (cylinder Y).carrier ∞)
      (h : IsCylinderMinusBall W ι Φ) : Hom.IsPuncturedElementary (Hom.mk W)

end BordismB
