/-
Linking numbers of cycles, and the chain of the directions of a vertical vector field.
-/
import Canon.Geometry.Manifold.Chain.Boundary
import Canon.Geometry.Manifold.Diffeomorph.DiskBundle
import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson
import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson.FiberwiseBoundary
import Canon.Manifold.SpinBoundary

/-!
# Linking numbers and normalised vector fields

Two chains from the construction of a propagator on a bundle of balls: a chain that a cycle bounds,
whose intersection with a second cycle is the linking number of the two, and the chain of the
directions of a vertical vector field in the space of pairs of points of the fibres.

## Main definitions

* `Manifold.GeometricChain.LinkingDatum c c'`: a chain bounded by the cycle `c`, transverse to the
  cycle `c'`, which bounds as well.
* `Manifold.GeometricChain.linkingNumber`: the linking number of the two cycles.
* `ComplementaryLemmas.IsCoorientedBy`: a chain of the boundary of a manifold is oriented by a map to a
  sphere.
* `DiskBundle.FultonMacPhersonBundleCore.IsNormalizedGradientChain`: the chain of the directions of
  a vertical vector field.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝕊" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

universe u

namespace Manifold.GeometricChain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {p q : ℕ}

/-- The data for the **linking number** of two disjoint cycles `c` and `c'` of the manifold `X` that
both bound: a chain with the boundary `c` that is transverse to `c'`.

The source defines the number for two sphere bundles in a bundle of Euclidean spaces over the circle
and asks only that the first one bounds. In such a bundle the number does not depend on the choice
of the chain. In a general manifold this needs that `c'` bounds as well.

See more: watanabe-smale-conjecture-disproof p.61
Convention: `c'` bounds as well, which p.61, for sphere bundles over the circle, does not ask: otherwise the number would depend on the chain; any manifold in place of the bundle of Euclidean spaces; the number itself is `linkingNumber`. -/
structure LinkingDatum (c : GeometricChain.{u} I X p) (c' : GeometricChain.{u} I X q) where
  /-- A chain that `c` bounds. -/
  chain : GeometricChain.{u} I X (p + 1)
  isChainBoundary_chain : ComplementaryLemmas.IsChainBoundary c chain
  exists_isChainBoundary : ∃ d : GeometricChain.{u} I X (q + 1), ComplementaryLemmas.IsChainBoundary c' d
  disjoint : Disjoint (⋃ σ ∈ c.support, range σ.toFun) (⋃ τ ∈ c'.support, range τ.toFun)
  isStrataTransverse : GeometricChain.IsStrataTransverse (m := fun b : Bool ↦ cond b (p + 1) q)
    fun b ↦ Bool.rec (motive := fun b ↦ GeometricChain.{u} I X (cond b (p + 1) q)) c' chain b

/-- The **linking number** of two disjoint cycles that bound, in an oriented manifold: the
intersection number of a chain bounded by the first one with the second one. -/
def linkingNumber {c : GeometricChain.{u} I X p} {c' : GeometricChain.{u} I X q}
    (oX : X → _root_.Orientation ℝ E (Fin (p + 1 + q))) (L : LinkingDatum c c') : ℚ :=
  L.chain.intersectionNumber oX c'

end Manifold.GeometricChain

namespace ComplementaryLemmas

open Manifold

/-- The chain `c` of the part `A` of the boundary of the oriented manifold `X` is **cooriented by**
the map `φ` from `A` to the sphere `S^d`, in the directions in which `pos` is constant.

Take an interior point of a piece of `c` where the piece is immersed, with the differential `D`. Let
`ν` be an outward vector of `X` there and `e` a frame of the piece. Let `γ_1, …, γ_d` be curves in
`A` through this point on which `pos` is constant, with the velocities `w_1, …, w_d`, and let
`u_1, …, u_d` be the velocities of their images under `φ`. Then the frames `e` and `(ν, De, w)` have
the same sign exactly when `u` is a positive frame of the sphere. So the boundary of `X` is oriented
with the outward vector first, and the vectors along the chain come before those normal to it. -/
def IsCoorientedBy {E H X P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] {n d : ℕ}
    (oX : X → _root_.Orientation ℝ E (Fin (n + 1 + d))) {A : Set X} (φ : A → 𝕊 d) (pos : X → P)
    (c : GeometricChain.{u} I X n) : Prop :=
  ∀ σ ∈ c.support, ∀ p ∈ (modelWithCornersEuclideanQuadrant n).interior σ.carrier,
    let D : 𝔼 n →L[ℝ] E := mfderiv (modelWithCornersEuclideanQuadrant n) I σ.toFun p
    Injective D → ∀ x : A, (x : X) = σ.toFun p → ∀ ν : E, IsOutwardPointing I (x : X) ν →
      ∀ e : Fin n → 𝔼 n, Module.Ray.someVector (σ.orientation p) e ≠ 0 →
        ∀ (γ : Fin d → ℝ → A) (w : Fin d → E) (u : Fin d → 𝔼 (d + 1)),
          (∀ j, γ j 0 = x ∧ (∀ t, pos (γ j t) = pos x) ∧ HasMFDerivAt 𝓘(ℝ, ℝ) I
              (fun t ↦ (γ j t : X)) 0 (ContinuousLinearMap.toSpanSingleton ℝ (w j)) ∧
            HasDerivAt (fun t ↦ (φ (γ j t) : 𝔼 (d + 1))) (u j) 0) →
          (0 < Module.Ray.someVector (σ.orientation p) e * Module.Ray.someVector (oX x)
              (Fin.append (Matrix.vecCons ν fun i ↦ D (e i)) w) ↔
            0 < EuclideanSpace.sphereOrientationForm d (φ x) u)

end ComplementaryLemmas

namespace DiskBundle.FultonMacPhersonBundleCore

open SphereConfigurationSpace SphereConfigurationSpace.FultonMacPherson Manifold

variable {k d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant k) B]
  {Z : DiskBundle (modelWithCornersEuclideanQuadrant k) B (d + 1)}
  (F : Z.FultonMacPhersonBundleCore 2)

/-- The points of the fibrewise boundary of `EC̄_2(π)` in the direction of the vertical vector field
`β`: where the two points `x_1 = x_2 ≠ ∞` collide, the direction is that of `β` at this point, or
any direction at a zero of `β`; elsewhere it is `a`. -/
def normalizedGradientLocus (β : Z.toFiberBundleCore.TotalSpace → 𝔼 (d + 1)) (a : 𝕊 d) :
    Set F.TotalSpace :=
  {x | ∃ h : x ∈ F.fiberwiseBoundaryFM,
    let y := (show FultonMacPherson (d + 1) 2 from x.2).1.1
    let v := β ⟨x.proj, EuclideanSpace.stereoEquator (d + 1) (y (some 0))⟩
    (y (some 0) = y (some 1) ∧ y (some 0) ≠ EuclideanSpace.northPole (d + 1) ∧
        (v = 0 ∨ (gaussMap ⟨_, h⟩ : 𝔼 (d + 1)) = ‖v‖⁻¹ • v)) ∨
      (¬ (y (some 0) = y (some 1) ∧ y (some 0) ≠ EuclideanSpace.northPole (d + 1)) ∧
        gaussMap ⟨_, h⟩ = a)}

/-- The chain `θ` of the fibrewise boundary of `EC̄_2(π)` is the chain `s̄_β` of the **directions of
the vertical vector field** `β`, for a field with the constant direction `a` near infinity. Its
pieces cover the points in the direction of `β` once, with coefficient `1`, and it is cooriented by
the volume form of the sphere under the Gauss map: the two points stay in their positions, in one
fibre, and the direction from one to the other turns.

Here `oE` is the orientation of `EC̄_2(π)`, whose smooth structure is given.

See more: watanabe-smale-conjecture-disproof p.26 -/
def IsNormalizedGradientChain {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {I : ModelWithCorners ℝ EX HX} [ChartedSpace HX F.TotalSpace]
    (oE : F.TotalSpace → _root_.Orientation ℝ EX (Fin (d + 1 + k + 1 + d)))
    (β : Z.toFiberBundleCore.TotalSpace → 𝔼 (d + 1)) (a : 𝕊 d)
    (θ : GeometricChain.{u} I F.TotalSpace (d + 1 + k)) : Prop :=
  ⋃ σ ∈ θ.support, range σ.toFun = F.normalizedGradientLocus β a ∧
    (∀ σ ∈ θ.support, θ σ = 1 ∧ Injective σ.toFun ∧ ∀ τ ∈ θ.support, σ ≠ τ →
      Disjoint (σ.toFun '' (modelWithCornersEuclideanQuadrant (d + 1 + k)).interior σ.carrier)
        (τ.toFun '' (modelWithCornersEuclideanQuadrant (d + 1 + k)).interior τ.carrier)) ∧
    ComplementaryLemmas.IsCoorientedBy oE (A := F.fiberwiseBoundaryFM) (fun x ↦ gaussMap ⟨_, x.2⟩)
      (fun x ↦ (x.proj, (show FultonMacPherson (d + 1) 2 from x.2).1.1)) θ

end DiskBundle.FultonMacPhersonBundleCore
