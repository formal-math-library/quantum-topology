import Canon.Topology.ThreeManifold.Lagrangian.Surface
import Canon.Geometry.Manifold.Corners.CriticalPoint
import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.Lemmas.PiecewiseLinear.WeakTopology
import Canon.Topology.PiecewiseLinear.Smoothing

/-!
# Morse functions, slices and slicings of compact 3-manifolds

A compact piecewise linear 3-manifold `M` is cut into elementary pieces along levels of a Morse
function.

* `PLManifold.IsSmoothing P`: the smooth structure of `M` is a smoothing of the piecewise linear
  structure `P`.
* `PLManifold.MorseFunction P`: a Morse function on a smoothing of `M`.
* `PLManifold.IsSliceOfType P N₀ N₁ τ`, `PLManifold.Slice`: slices, of eleven types.
* `PLManifold.SlicingFunction P`, `PLManifold.Slicing P`: slicing functions and slicings.

None of these depends on the triangulation by which `P` is given: they are the same for any two
piecewise linear structures on `M` between which the identity is piecewise linear.
-/

open Set Topology Manifold ExtendedSurface
open scoped Manifold ContDiff

noncomputable section

local notation "𝓗" => EuclideanHalfSpace 3
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace 𝓗 M]

def stratumTangent (p : M) : Set 𝔼 := {v | p ∈ (𝓡∂ 3).boundary M → v 0 = 0}

def IsStratumCriticalPoint (f : M → ℝ) (p : M) : Prop :=
  ∀ v ∈ stratumTangent p, mfderiv (𝓡∂ 3) 𝓘(ℝ) f p v = (0 : ℝ)

def stratumIndex (f : M → ℝ) (p : M) : ℕ :=
  sSup {n | ∃ V : Submodule ℝ 𝔼, (V : Set 𝔼) ⊆ stratumTangent p ∧ Module.finrank ℝ V = n ∧
    ∀ v ∈ V, v ≠ 0 → hessian (𝓡∂ 3) f p v v < 0}

def IsBoundaryMorseOn (U : Set M) (f : M → ℝ) : Prop :=
  ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ f ∧ (∀ p ∈ U, IsStratumCriticalPoint f p →
    (p ∈ (𝓡∂ 3).boundary M → mfderiv (𝓡∂ 3) 𝓘(ℝ) f p (EuclideanSpace.single 0 1) ≠ (0 : ℝ)) ∧
    ∀ v ∈ stratumTangent p, (∀ w ∈ stratumTangent p, hessian (𝓡∂ 3) f p v w = 0) → v = 0) ∧
  InjOn f {p | p ∈ U ∧ IsStratumCriticalPoint f p}

inductive CriticalPointType
  | interior (k : Fin 4)
  | top (k : Fin 3)
  | bottom (k : Fin 3)
  deriving DecidableEq, Fintype

def HasCriticalPointType (f : M → ℝ) (p : M) : CriticalPointType → Prop
  | .interior k => p ∈ (𝓡∂ 3).interior M ∧ IsStratumCriticalPoint f p ∧ stratumIndex f p = k
  | .top k => p ∈ (𝓡∂ 3).boundary M ∧ IsStratumCriticalPoint f p ∧ stratumIndex f p = k ∧
      LT.lt (α := ℝ) (mfderiv (𝓡∂ 3) 𝓘(ℝ) f p (EuclideanSpace.single 0 1)) 0
  | .bottom k => p ∈ (𝓡∂ 3).boundary M ∧ IsStratumCriticalPoint f p ∧ stratumIndex f p = k ∧
      LT.lt (α := ℝ) 0 (mfderiv (𝓡∂ 3) 𝓘(ℝ) f p (EuclideanSpace.single 0 1))

end Manifold

namespace ComplementaryLemmas

variable {M : Type} [TopologicalSpace M]

/-- The triangulation of `M` by which the piecewise linear structure `P` is given. Its complex is
finite, so that its polyhedron has the topology of a subset of the Euclidean space around it. -/
def spaceTriangulation (P : PLManifold 3 M) :
    SpaceTriangulation M (EuclideanSpace ℝ (Fin P.N)) where
  complex := P.complex
  homeo := P.homeo.ofTopologyEq (Geometry.SimplicialComplex.iSup_coinduced_eq_of_finite
    P.isCombinatorialManifoldWithBoundary.1) rfl

/-- The subset `S` of `M` is a compact surface in the piecewise linear manifold `P`: it is a
piecewise linear surface, with or without boundary, whose inclusion into `M` is piecewise linear.
The empty set is one. -/
def IsPLSurface (P : PLManifold 3 M) (S : Set M) : Prop :=
  ∃ Q : PLManifold 2 S, Q.IsPLMap P (↑)

end ComplementaryLemmas

namespace PLManifold

variable {M : Type} [TopologicalSpace M]

/-- `M`, with the smooth structure that it has, is a smoothing of the piecewise linear manifold
`P`: it is a smooth 3-manifold with boundary, without corners, and its smooth structure is
compatible with the piecewise linear structure `P` (`SpaceTriangulation.IsCompatibleSmoothing`).
That is, `M` has a smooth triangulation for which the identity of `M` is piecewise linear; the
triangulation by which `P` is given need not itself be smooth. -/
def IsSmoothing [ChartedSpace 𝓗 M] (P : PLManifold 3 M) : Prop :=
  IsManifold (𝓡∂ 3) ∞ M ∧ (ComplementaryLemmas.spaceTriangulation P).IsCompatibleSmoothing (𝓡∂ 3)

def boundary (P : PLManifold 3 M) : Set M :=
  P.homeo '' {x | (x : EuclideanSpace ℝ (Fin P.N)) ∈ (P.complex.boundary 3).space}

/-- A Morse function on the compact piecewise linear 3-manifold `P`: a smoothing of `P` and a smooth
function on it whose restrictions to the interior and to the boundary are Morse functions, no two of
whose critical points have the same value.

Convention: at a critical point of the restriction to the boundary the derivative across the boundary is not zero, so that the gradient points into or out of the manifold and the point has one of the ten types of `CriticalPointType`.

See more: standard textbooks -/
structure MorseFunction (P : PLManifold 3 M) where
  /-- The smooth structure of the smoothing. -/
  chartedSpace : ChartedSpace 𝓗 M
  /-- It is a smoothing of `P`. -/
  isSmoothing : P.IsSmoothing
  /-- The function. -/
  toFun : M → ℝ
  /-- The function is a Morse function. -/
  isBoundaryMorseOn : IsBoundaryMorseOn univ toFun

/-- The function `f` on `M`, with the smooth structure that `M` has, shows that the piecewise linear
3-manifold `P` is a slice with incoming end `N₀` and outgoing end `N₁`, of the type `τ`: that of
its one critical point, or `none` if there is no critical point. The smooth structure is a
smoothing of `P`; the ends are compact surfaces in the boundary, where `f` is `0` and `1`; and `f`
is a Morse function away from the ends.

Convention: `f` is smooth on all of `M`, the ends included. A function that is only continuous there becomes smooth, with the same critical points, when it is followed by a homeomorphism of `[0, 1]` that is flat enough at `0` and `1`. -/
def IsSliceFunctionOfType [ChartedSpace 𝓗 M] (P : PLManifold 3 M) (N₀ N₁ : Set M) (f : M → ℝ)
    (τ : Option CriticalPointType) : Prop :=
  P.IsSmoothing ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ f ⁻¹' {0} = N₀ ∧ f ⁻¹' {1} = N₁ ∧
    N₀ ∪ N₁ ⊆ (𝓡∂ 3).boundary M ∧ ComplementaryLemmas.IsPLSurface P N₀ ∧ ComplementaryLemmas.IsPLSurface P N₁ ∧
    IsBoundaryMorseOn (f ⁻¹' Ioo 0 1) f ∧ match τ with
    | none => ∀ p ∈ f ⁻¹' Ioo 0 1, ¬IsStratumCriticalPoint f p
    | some τ => ∃ p ∈ f ⁻¹' Ioo 0 1, HasCriticalPointType f p τ ∧
        ∀ q ∈ f ⁻¹' Ioo 0 1, IsStratumCriticalPoint f q → q = p

/-- The piecewise linear 3-manifold `P` is a slice with incoming end `N₀` and outgoing end `N₁`, of
the type `τ`: some function on some smoothing of `P` shows it (`IsSliceFunctionOfType`). -/
def IsSliceOfType (P : PLManifold 3 M) (N₀ N₁ : Set M) (τ : Option CriticalPointType) : Prop :=
  ∃ (_ : ChartedSpace 𝓗 M) (f : M → ℝ), P.IsSliceFunctionOfType N₀ N₁ f τ

structure Slice where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  pl : PLManifold 3 carrier
  incoming : Set carrier
  outgoing : Set carrier
  exists_isSliceOfType : ∃ τ, pl.IsSliceOfType incoming outgoing τ

attribute [instance] Slice.topologicalSpace

namespace Slice

def vertical (N : Slice) : Set N.carrier := closure (N.pl.boundary \ (N.incoming ∪ N.outgoing))

def IsTrivial (N : Slice) : Prop := N.pl.IsSliceOfType N.incoming N.outgoing none

/-- The slice `N` is a cylinder `Y × [0, 1]` from its incoming end `Y × 0` to its outgoing end
`Y × 1` (`none`), or is the cylinder on its incoming end with a `k`-handle `Dᵏ × D³⁻ᵏ` attached to
`Y × 1` along `Sᵏ⁻¹ × D³⁻ᵏ` (`some k`); its outgoing end is then the surface obtained from `Y × 1`
by putting `Dᵏ × S²⁻ᵏ` in the place of `Sᵏ⁻¹ × D³⁻ᵏ`. -/
def IsHandleAttachment (N : Slice) : Option (Fin 4) → Prop
  | none => ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PLManifold 2 Y)
      (e : Y × unitInterval ≃ₜ N.carrier),
      e '' (univ ×ˢ {0}) = N.incoming ∧ e '' (univ ×ˢ {1}) = N.outgoing
  | some k => ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PLManifold 2 Y)
      (c : Y × unitInterval → N.carrier) (h : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
        ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (3 - k))) 1 : Set _) → N.carrier),
      IsClosedEmbedding c ∧ IsClosedEmbedding h ∧ range c ∪ range h = univ ∧
      range c ∩ range h = h '' {x | ‖x.1.1‖ = 1} ∧ h '' {x | ‖x.1.1‖ = 1} ⊆ c '' (univ ×ˢ {1}) ∧
      c '' (univ ×ˢ {0}) = N.incoming ∧
      c '' (univ ×ˢ {1}) \ h '' {x | ‖x.1.1‖ = 1 ∧ ‖x.1.2‖ < 1} ∪ h '' {x | ‖x.1.2‖ = 1} =
        N.outgoing

end Slice

/-- A slicing function for the compact piecewise linear 3-manifold `P`: a Morse function on `P` and
regular values `t₀ < ⋯ < t_k` of it such that at most one critical value lies between two
consecutive ones, the critical points below `t₀` have types `B0` and `B1`, and those above `t_k`
have types `T2` and `T1`.

See more: standard textbooks -/
structure SlicingFunction (P : PLManifold 3 M) extends P.MorseFunction where
  /-- The index of the last of the regular values. -/
  k : ℕ
  /-- The regular values. -/
  t : Fin (k + 1) → ℝ
  /-- They increase. -/
  strictMono : StrictMono t
  /-- They are no critical values. -/
  regular : ∀ i p, IsStratumCriticalPoint toFun p → toFun p ≠ t i
  /-- Between consecutive ones there is at most one critical point. -/
  subsingleton : ∀ i : Fin k,
    {p | IsStratumCriticalPoint toFun p ∧ toFun p ∈ Ioo (t i.castSucc) (t i.succ)}.Subsingleton
  /-- The critical points below the first one have types `B0` and `B1`. -/
  below : ∀ p, IsStratumCriticalPoint toFun p → toFun p < t 0 →
    HasCriticalPointType toFun p (.bottom 0) ∨ HasCriticalPointType toFun p (.bottom 1)
  /-- The critical points above the last one have types `T2` and `T1`. -/
  above : ∀ p, IsStratumCriticalPoint toFun p → t (Fin.last k) < toFun p →
    HasCriticalPointType toFun p (.top 2) ∨ HasCriticalPointType toFun p (.top 1)

structure Slicing (P : PLManifold 3 M) where
  m : ℕ
  slice : Fin (m + 1) → Slice
  incl : (i : Fin (m + 1)) → (slice i).carrier → M
  isClosedEmbedding : ∀ i, IsClosedEmbedding (incl i)
  isPLMap : ∀ i, (slice i).pl.IsPLMap P (incl i)
  cover : ⋃ i, range (incl i) = univ
  seam : ∀ i : Fin m,
    incl i.castSucc '' (slice i.castSucc).outgoing = incl i.succ '' (slice i.succ).incoming
  overlap : ∀ i j : Fin (m + 1), i < j → range (incl i) ∩ range (incl j) ⊆
    if (j : ℕ) = i + 1 then incl i '' (slice i).outgoing else ∅

namespace Slicing

variable {P : PLManifold 3 M} (s : P.Slicing)

def incoming : Set M := s.incl 0 '' (s.slice 0).incoming

def outgoing : Set M := s.incl (Fin.last s.m) '' (s.slice (Fin.last s.m)).outgoing

def vertical : Set M := ⋃ i, s.incl i '' (s.slice i).vertical

end Slicing

end PLManifold

open PLManifold
