import Canon.Geometry.Manifold.Corners.CriticalPoint
import Mathlib.LinearAlgebra.Ray

open Set Function Manifold
open scoped ContDiff

noncomputable section

universe u

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "𝓒" j:max => ModelWithCorners.pi fun _ : Fin j => 𝓡∂ 1

namespace ChartedSpace

variable {m : ℕ} (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

def depthStratum (j : ℕ) : Set X :=
  {x | cornerIndex (m := m) x = j}

def depthFiltration (j : ℕ) : Set X :=
  closure (depthStratum (m := m) X j)

def depth : ℕ :=
  ⨆ x : X, cornerIndex (m := m) x

def cornerBoundary : Set X :=
  depthFiltration (m := m) X 1

variable {X}

def cornerDirections (x : X) : Finset (Fin m) :=
  Finset.univ.filter fun i => (chartAt (EuclideanQuadrant m) x x).1 i = 0

def transverseHyperplane (x : X) (i : cornerDirections (m := m) x) :
    Submodule ℝ (TangentSpace (𝓠 m) x) :=
  LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin m)).toLinearMap

def outwardOrientation (x : X) (i : cornerDirections (m := m) x) :
    Module.Ray ℝ (TangentSpace (𝓠 m) x ⧸ transverseHyperplane x i) :=
  rayOfNeZero ℝ (Submodule.Quotient.mk (-EuclideanSpace.single (i : Fin m) (1 : ℝ)))
    fun h => by
      have h' : (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin m)).toLinearMap
          (-EuclideanSpace.single (i : Fin m) (1 : ℝ)) = 0 :=
        LinearMap.mem_ker.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
      simp only [ContinuousLinearMap.coe_coe, PiLp.proj_apply, PiLp.neg_apply,
        PiLp.single_eq_same, neg_eq_zero, one_ne_zero] at h'

def IsBoundaryDecomposition {P : Bool → ℕ → Type*} (q : ℕ → ℕ) [∀ δ j, TopologicalSpace (P δ j)]
    [∀ δ j, ChartedSpace (EuclideanQuadrant (q j)) (P δ j)]
    (ψ : ∀ δ j, (Fin j → unitInterval) × P δ j → X) : Prop :=
  Pairwise (Disjoint on fun a : Bool × ℕ =>
      ψ a.1 a.2 '' (univ ×ˢ depthStratum (m := q a.2) (P a.1 a.2) 0)) ∧
    ⋃ a : Bool × ℕ, ψ a.1 a.2 '' (univ ×ˢ depthStratum (m := q a.2) (P a.1 a.2) 0) =
      cornerBoundary (m := m) X

end ChartedSpace

open ChartedSpace

namespace Bordism

structure DepthMorphism (n k d : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant k) X] [IsManifold (𝓠 k) ∞ X] [CompactSpace X] [T2Space X]
    where
  pos_n : 0 < n
  k_le_n : k ≤ n
  d_le_k : d ≤ k
  depth_le : depth (m := k) X ≤ d
  piece : Bool → ℕ → Type u
  [topologicalSpace : ∀ δ j, TopologicalSpace (piece δ j)]
  [chartedSpace : ∀ δ j, ChartedSpace (EuclideanQuadrant (k - (j + 1))) (piece δ j)]
  [isManifold : ∀ δ j, IsManifold (𝓠 (k - (j + 1))) ∞ (piece δ j)]
  [compactSpace : ∀ δ j, CompactSpace (piece δ j)]
  [t2Space : ∀ δ j, T2Space (piece δ j)]
  depth_piece_le : ∀ δ j, depth (m := k - (j + 1)) (piece δ j) ≤ d - (j + 1)
  isEmpty_piece : ∀ δ j, d ≤ j → IsEmpty (piece δ j)
  nonempty_top : 0 < d → Nonempty (piece false (d - 1)) ∨ Nonempty (piece true (d - 1))
  ψ : ∀ δ j, (Fin j → unitInterval) × piece δ j → X
  ψPiece : ∀ δ j ε l, (Fin l → unitInterval) × piece ε (j + 1 + l) → piece δ j
  isSmoothEmbedding_ψ : ∀ δ j, IsSmoothEmbedding ((𝓒 j).prod (𝓠 (k - (j + 1)))) (𝓠 k) ∞ (ψ δ j)
  isSmoothEmbedding_ψPiece : ∀ δ j ε l, IsSmoothEmbedding
    ((𝓒 l).prod (𝓠 (k - (j + 1 + l + 1)))) (𝓠 (k - (j + 1))) ∞ (ψPiece δ j ε l)
  isBoundaryDecomposition : IsBoundaryDecomposition (m := k) (fun j => k - (j + 1)) ψ
  isBoundaryDecomposition_piece : ∀ δ j,
    IsBoundaryDecomposition (m := k - (j + 1)) (fun l => k - (j + 1 + l + 1)) (ψPiece δ j)
  ψ_ψPiece : ∀ δ i ε l (t : Fin i → unitInterval) (s : Fin l → unitInterval)
    (z : piece ε (i + 1 + l)), ψ δ i (t, ψPiece δ i ε l (s, z)) =
      ψ ε (i + 1 + l) (Fin.append (Fin.append t fun _ : Fin 1 => bif δ then 1 else 0) s, z)

attribute [instance] DepthMorphism.topologicalSpace DepthMorphism.chartedSpace
  DepthMorphism.isManifold DepthMorphism.compactSpace DepthMorphism.t2Space

namespace DepthMorphism

variable {n k d : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant k) X]
  [IsManifold (𝓠 k) ∞ X] [CompactSpace X] [T2Space X]

def IsInteriorRep (B : DepthMorphism n k d X) (δ : Bool) (j : ℕ)
    (p : (Fin j → unitInterval) × B.piece δ j) : Prop :=
  p.2 ∈ depthStratum (m := k - (j + 1)) (B.piece δ j) 0

def tangentFiltration (B : DepthMorphism n k d X) (δ : Bool) (j : ℕ)
    (p : (Fin j → unitInterval) × B.piece δ j) (_hp : B.IsInteriorRep δ j p) (i : ℕ) :
    Submodule ℝ (TangentSpace (𝓠 k) (B.ψ δ j p)) :=
  if i = 0 then ⊤ else
    Submodule.map (mfderiv ((𝓒 j).prod (𝓠 (k - (j + 1)))) (𝓠 k) (B.ψ δ j) p).toLinearMap
      (⨅ (l : Fin j) (_ : (l : ℕ) + 1 < i), LinearMap.ker ((LinearMap.proj (R := ℝ) l).comp
        (LinearMap.fst ℝ (Fin j → EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin (k - (j + 1)))))))

def arrowOfTime (B : DepthMorphism n k d X) (δ : Bool) (j : ℕ)
    (p : (Fin j → unitInterval) × B.piece δ j) (hp : B.IsInteriorRep δ j p) (i : ℕ) :
    Set (TangentSpace (𝓠 k) (B.ψ δ j p)) :=
  if i = 0 then
    {w | ∃ v ∈ inwardTangentCone (𝓠 k) (B.ψ δ j p), v ∉ B.tangentFiltration δ j p hp 1 ∧
      (bif δ then -w else w) - v ∈ B.tangentFiltration δ j p hp 1}
  else
    mfderiv ((𝓒 j).prod (𝓠 (k - (j + 1)))) (𝓠 k) (B.ψ δ j) p ''
      {v : (Fin j → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin (k - (j + 1))) |
        ∃ l : Fin j, (l : ℕ) + 1 = i ∧
          (0 : ℝ) < mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) (p.1 l) (v.1 l) ∧
          ∀ l' : Fin j, l' < l → v.1 l' = 0}

end DepthMorphism

abbrev InflatedTangentSpace (n k : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant k) X] : X → Type :=
  Bundle.Trivial X (Fin (n - k) → ℝ) ×ᵇ TangentSpace (𝓠 k)

end Bordism
