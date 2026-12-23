/-
Lemmas only: the number of intersections of a surface with a four-chain in six-space.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SignedZeros.Homotopy
import Canon.LinearAlgebra.Orientation.Prod
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sum
import Canon.Manifold.OrientedBoundary

/-!
# Hits of a surface with a four-chain

A manifold of dimension six that is an open subset of a vector space allows intersections to be
counted as zeros: the maps `f` of a surface and `g` of a four-manifold meet where `f p - g w = 0`.
The number of these zeros does not ask for transversality.

## Main definitions

* `BareCurves.Room`: six-space.
* `BareCurves.HasHits o K f g n`: the interior of the part `K` of the surface has `n` hits.
* `BareCurves.TendsC1`: convergence of maps with their first derivatives.
* `BareCurves.IsCore j N`: a threefold in six-space with its normal directions.
* `BareCurves.IsApart`: the surface and the chain do not touch at their boundaries.
* `BareCurves.IsWall`: the chain leaves the threefold in given directions.
* `BareCurves.IsRim`: the circles that bound the surface on the threefold.

This file contains definitions for lemmas only.
-/

open Filter Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Six-space. -/
abbrev Room : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)

/-- The standard orientation of six-space. -/
def roomOrientation : Manifold.Orientation 𝓘(ℝ, Room) Room :=
  Manifold.Orientation.ofModel 𝓘(ℝ, Room)
    (_root_.Orientation.prod
      (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) _ from
        (Manifold.Orientation.euclidean 2).toFun 0)
      (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4)) _ from
        (Manifold.Orientation.euclidean 4).toFun 0))

/-- Six-space as the product of two three-spaces, with the coordinates in the same order. -/
def halves : Room →L[ℝ] R3 × R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r => (!₂[r.1 0, r.1 1, r.2 0], !₂[r.2 1, r.2 2, r.2 3])
      map_add' := fun r s => by ext i <;> fin_cases i <;> simp
      map_smul' := fun a r => by ext i <;> fin_cases i <;> simp }

/-- Oriented coordinates of the interior of a manifold with boundary. -/
structure IsInsideAtlas {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) 1 W]
    (o : Manifold.Orientation (𝓡∂ n) W)
    (κ : (𝓡∂ n).interior W →
      OpenPartialHomeomorph ((𝓡∂ n).interior W) (EuclideanSpace ℝ (Fin n))) : Prop where
  isOrientedAtlas : SignedZeros.IsOrientedAtlas κ
  contMDiffOn : ∀ w, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞
    (fun x => ((κ w).symm x : W)) (κ w).target
  preservesAt : ∀ w, ∀ x ∈ (κ w).target,
    (Manifold.Orientation.euclidean n).PreservesAt o (fun x => ((κ w).symm x : W)) x

section Convergence

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']

/-- The maps `f k` tend to `f₀` on the set `K`, locally uniformly with their first derivatives. -/
def TendsC1 (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') {κ D Y : Type*}
    [TopologicalSpace D] [ChartedSpace H D] [IsManifold I 1 D] [TopologicalSpace Y]
    [ChartedSpace H' Y] [IsManifold I' 1 Y] (l : Filter κ) (f : κ → D → Y) (f₀ : D → Y)
    (K : Set D) : Prop :=
  ∀ ξ : TangentBundle I D, ξ.proj ∈ K →
    Tendsto (fun q : κ × TangentBundle I D => tangentMap I I' (f q.1) q.2) (l ×ˢ 𝓝 ξ)
      (𝓝 (tangentMap I I' f₀ ξ))

end Convergence

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]

/-- The maps `f` of a surface and `g` of a four-manifold to six-space have `n` **hits** on the
interior of the part `K` of the surface, with signs: the number of zeros of `f p - g w`. -/
def HasHits (o : Manifold.Orientation (𝓡∂ 4) W) (K : Set S) (f : S → Room) (g : W → Room)
    (n : ℤ) : Prop :=
  ∃ κ κ', IsInsideAtlas (BorderedRiemannSurface.orientation S) κ ∧ IsInsideAtlas o κ' ∧
    SignedZeros.HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | (r.1 : S) ∈ K}
      (fun r => f r.1 - g r.2) n

/-- The pairs of interior points of `K` and of the four-manifold with one image. -/
def hitSet (K : Set S) (f : S → Room) (g : W → Room) : Set (S × W) :=
  {r | r.1 ∈ K ∩ (𝓡∂ 2).interior S ∧ r.2 ∈ (𝓡∂ 4).interior W ∧ f r.1 = g r.2}

variable {U : Opens R3} (j : U → Room) (N : U → R3 →L[ℝ] Room)

/-- The embedding `j` of a threefold in six-space, with the linear maps `N` that turn its tangent
vectors into normal ones: the frames `dj e₁, N e₁, dj e₂, N e₂, dj e₃, N e₃` are positive. -/
structure IsCore : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, Room) ∞ j
  isEmbedding : Topology.IsEmbedding j
  contMDiff_normal : ContMDiff (𝓡 3) 𝓘(ℝ, R3 →L[ℝ] Room) ∞ N
  det_neg : ∀ m, (halves.comp
    ((show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m).coprod (N m))).det < 0

/-- The maps `f` and `g` leave the threefold `j` at the boundary points `p` and `w` in different
directions. -/
def IsCorner (f : S → Room) (g : W → Room) (p : S) (w : W) : Prop :=
  ∀ m, j m = f p → ∀ y q : ℝ, 0 ≤ y → 0 ≤ q →
    (∃ τ : R3, (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) τ =
      y • (show Room from mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) f p (EuclideanSpace.single 0 (1 : ℝ))) -
        q • (show Room from mfderiv (𝓡∂ 4) 𝓘(ℝ, Room) g w (EuclideanSpace.single 0 (1 : ℝ)))) →
    y = 0 ∧ q = 0

/-- The four-manifold `g` has its boundary on the threefold `j`; where it meets the part `K` of the
surface `f` at a boundary point of one of them, it is one of both, and they leave the threefold in
different directions. -/
structure IsApart (K : Set S) (f : S → Room) (g : W → Room) : Prop where
  edge_mem : ∀ w ∈ (𝓡∂ 4).boundary W, g w ∈ range j
  mem_boundary : ∀ p ∈ K, ∀ w, f p = g w → (p ∈ (𝓡∂ 2).boundary S ↔ w ∈ (𝓡∂ 4).boundary W)
  isCorner : ∀ p ∈ K ∩ (𝓡∂ 2).boundary S, ∀ w ∈ (𝓡∂ 4).boundary W, f p = g w → IsCorner j f g p w

/-- The four-manifold `g` has its boundary on two copies of the threefold `j`, which at the points
of `P` it leaves in the directions `N V` and `-N V`. -/
structure IsWall (P : Set U) (V : U → R3) (o : Manifold.Orientation (𝓡∂ 4) W) (edge : U ⊕ U → W)
    (g : W → Room) : Prop where
  contMDiff : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Room) ∞ g
  isBoundary : (((Manifold.Orientation.euclidean 3).restrictOpens U).sum
    ((Manifold.Orientation.euclidean 3).restrictOpens U)).IsBoundary edge o
  apply_edge : ∀ m, g (edge m) = j (Sum.elim id id m)
  mem_range : ∀ w, g w ∈ j '' P → w ∈ range edge
  exists_ray : ∀ m, Sum.elim id id m ∈ P → ∃ ν, Manifold.IsOutwardPointing (𝓡∂ 4) (edge m) ν ∧
    (show Room from mfderiv (𝓡∂ 4) 𝓘(ℝ, Room) g (edge m) ν) =
      Sum.elim (fun m => -N m (V m)) (fun m => N m (V m)) m

/-- The circles `γ k` run once through the boundary points in `K` that `f` sends to the threefold
`j`, with the surface on their left, and `c k` are their images in the threefold. -/
structure IsRim (K : Set S) (f : S → Room) {n : ℕ} (γ : Fin n → ℝ → S) (c : Fin n → ℝ → U) :
    Prop where
  contMDiff : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k)
  periodic : ∀ k, Function.Periodic (γ k) 1
  mem : ∀ k t, γ k t ∈ K ∩ (𝓡∂ 2).boundary S
  speed_pos : ∀ k t, 0 < BorderedRiemannSurface.boundarySpeed (γ k) univ t
  existsUnique : ∀ p ∈ K ∩ (𝓡∂ 2).boundary S, f p ∈ range j →
    ∃! q : Fin n × ℝ, q.2 ∈ Ico 0 1 ∧ γ q.1 q.2 = p
  apply_eq : ∀ k t, j (c k t) = f (γ k t)

end BareCurves
