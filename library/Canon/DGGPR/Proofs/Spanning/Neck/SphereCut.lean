/-
Decorated cobordisms coloured by a category cut along spheres.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.PartGraph

/-!
# Cobordisms cut along spheres

A decorated cobordism is cut along a sphere in its interior when a second one covers it by the
exterior of two balls: two points of the exterior have one image only in the collars of the balls,
by the change of chart in the collar.  The cut is a special exterior variation, which is a map
between cobordisms that is only defined outside a closed set and keeps the low parts of the
collars, the graph, the weight and the pairs of classes of the ends that extend.

The balls are read in Euclidean space: the sphere of the cut has the radius two, and the collar is
the shell between the radii one and four.

## Main definitions

* `DGGPR.DecoratedCobordism.IsExteriorVariation`: equal outside a closed set.
* `DGGPR.DecoratedCobordism.IsSphereCut`: cut along a sphere and filled with two balls.
* `DGGPR.sphereTurn`: the change of chart in the collar of a cut.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

/-- The square of the Euclidean distance of a point of space from the origin. -/
def sqRadius (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

/-- The closed round ball of radius `r` about the origin of space. -/
def spaceBall (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | sqRadius p ≤ r ^ 2}

/-- The open shell between the radii one and four. -/
def cutShell : Set (ℝ × ℝ × ℝ) :=
  {p | sqRadius p ∈ Ioo (1 : ℝ) 16}

/-- The closed shell between the radii one and four. -/
def closedCutShell : Set (ℝ × ℝ × ℝ) :=
  {p | sqRadius p ∈ Icc (1 : ℝ) 16}

/-- The inversion in the sphere of radius two after the mirror in height; it keeps orientation. -/
def sphereTurn (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (4 / sqRadius p) • (p.1, p.2.1, -p.2.2)

/-- A map of space into an oriented 3-manifold with boundary that is a positive open embedding. -/
structure IsSpaceChart {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    (o : Manifold.Orientation (𝓡∂ (2 + 1)) X) (φ : ℝ × ℝ × ℝ → X) : Prop where
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ
  /-- It is injective. -/
  injective : Function.Injective φ
  /-- It preserves orientation. -/
  preserves : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves o φ

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C}

namespace DecoratedCobordism

/-- The map `e` carries the part of `M'` outside the closed set `K` onto `M`, by positive local
diffeomorphisms that keep low parts of the collars, with the graph; the weights agree and so do
the pairs of classes of the two ends that extend. -/
structure IsExteriorVariation (M M' : DecoratedCobordism S T)
    (e : M'.toBordismB.carrier → M.toBordismB.carrier) (K : Set M'.toBordismB.carrier) :
    Prop where
  /-- The set is closed. -/
  isClosed : IsClosed K
  /-- The weights agree. -/
  weight : M'.weight = M.weight
  /-- The same pairs of classes of the two ends extend. -/
  extends_iff : ∀ (a : singularCohomologyB ℝ S.surface.carrier ℝ 1)
    (b : singularCohomologyB ℝ T.surface.carrier ℝ 1),
    (∃ c, singularCohomologyB.map ℝ ℝ 1 M'.toBordismB.inEnd c = a ∧
        singularCohomologyB.map ℝ ℝ 1 M'.toBordismB.outEnd c = b) ↔
      ∃ c, singularCohomologyB.map ℝ ℝ 1 M.toBordismB.inEnd c = a ∧
        singularCohomologyB.map ℝ ℝ 1 M.toBordismB.outEnd c = b
  /-- Low parts of the incoming collar are kept. -/
  exists_inCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier,
    p.1.1 0 < ε → M'.toBordismB.inCollar p ∉ K ∧
      e (M'.toBordismB.inCollar p) = M.toBordismB.inCollar p
  /-- Low parts of the outgoing collar are kept. -/
  exists_outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × T.surface.carrier,
    p.1.1 0 < ε → M'.toBordismB.outCollar p ∉ K ∧
      e (M'.toBordismB.outCollar p) = M.toBordismB.outCollar p
  /-- Outside the set the map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ p ∉ K, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e p
  /-- Outside the set the map is positive. -/
  preservesAt : ∀ p ∉ K,
    M'.toBordismB.orientation.PreservesAt M.toBordismB.orientation e p
  /-- The exterior covers the cobordism. -/
  image_compl : e '' Kᶜ = univ
  /-- The graph outside the set goes onto the graph. -/
  figure : (M'.graph.figure.part Kᶜ).map e = M.graph.figure

/-- `M` is `M'` less two balls with the boundaries glued: the charts `φ₁` and `φ₂` of the balls
differ in their collars by the turn, and the balls show the figures `F₁` and `F₂`. -/
structure IsSphereCut (M M' : DecoratedCobordism S T)
    (e : M'.toBordismB.carrier → M.toBordismB.carrier)
    (φ₁ φ₂ : ℝ × ℝ × ℝ → M'.toBordismB.carrier) (F₁ F₂ : Figure C) : Prop where
  /-- Off the unit balls the cobordisms are the same. -/
  exterior : IsExteriorVariation M M' e (φ₁ '' spaceBall 1 ∪ φ₂ '' spaceBall 1)
  /-- The chart of the first ball. -/
  chart₁ : IsSpaceChart M'.toBordismB.orientation φ₁
  /-- The chart of the second ball. -/
  chart₂ : IsSpaceChart M'.toBordismB.orientation φ₂
  /-- The balls are disjoint. -/
  disjoint : Disjoint (φ₁ '' spaceBall 4) (φ₂ '' spaceBall 4)
  /-- What the first ball shows. -/
  ball₁ : M'.graph.figure.part (φ₁ '' spaceBall 4) = Figure.image (𝓡∂ (2 + 1)) φ₁ F₁
  /-- What the second ball shows. -/
  ball₂ : M'.graph.figure.part (φ₂ '' spaceBall 4) = Figure.image (𝓡∂ (2 + 1)) φ₂ F₂
  /-- No coupon meets a closed collar. -/
  collars : ∀ w ∈ M'.graph.figure.2, ∀ q, w.1 q ∉ φ₁ '' closedCutShell ∪ φ₂ '' closedCutShell
  /-- In the collars the two charts differ by the turn. -/
  turn : ∀ p ∈ cutShell, e (φ₁ p) = e (φ₂ (sphereTurn p))
  /-- Two points have one image only in the collars. -/
  eq_iff : ∀ p ∉ φ₁ '' spaceBall 1 ∪ φ₂ '' spaceBall 1,
    ∀ q ∉ φ₁ '' spaceBall 1 ∪ φ₂ '' spaceBall 1, e p = e q →
      p = q ∨ ∃ z ∈ cutShell, (p = φ₁ z ∧ q = φ₂ (sphereTurn z)) ∨
        (q = φ₁ z ∧ p = φ₂ (sphereTurn z))

end DecoratedCobordism

end DGGPR

end
