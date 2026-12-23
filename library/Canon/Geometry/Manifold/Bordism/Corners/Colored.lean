import Canon.Geometry.Manifold.Bordism.Corners.Duality

/-!
# Bordisms with a colored boundary

The `k`-morphisms of the bordism multicategory `Bord_{n,B}` with a boundary theory, their tangent
filtrations and arrows of time, and boundary tangential structures.
-/

open Set Function Manifold Bundle ChartedSpace
open scoped ContDiff

noncomputable section

universe u

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "𝓒" j:max => ModelWithCorners.pi fun _ : Fin j => 𝓡∂ 1
local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

namespace Manifold

/-- A boundary tangential structure for a bulk tangential structure of rank `n + 1`. A tangential
structure `ρ : X → BGL_m ℝ` is given here by the real vector bundle of rank `m` over `X` that it
classifies; the bulk one is `ζ` over `Y`. The data are

* a tangential structure of rank `n`: a space `base` with a real vector bundle `bundle` of rank `n`;
* an inclusion `GL_n ℝ ↪ GL_{n+1} ℝ`, given by an isometric embedding `ι : ℝⁿ → ℝⁿ⁺¹` and a unit
  vector `ν` normal to its image: it extends `A` by `ιξ + tν ↦ ι(Aξ) + tν`;
* a continuous map `φ : base → Y` such that the square (A.33) commutes: an isomorphism of vector
  bundles `bundle ⊕ ℝ ≃ φ^*ζ`, where `ℝ` is the trivial line bundle, spanned by `ν`.

The ranks of the source are `n - 1` and `n`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.3.3, (A.33). -/
structure BoundaryTangentialStructure {Y : Type*} [TopologicalSpace Y] (n : ℕ) (ζ : Y → Type*)
    [∀ y, AddCommGroup (ζ y)] [∀ y, Module ℝ (ζ y)]
    [TopologicalSpace (TotalSpace (𝔼 (n + 1)) ζ)] [IsRankVectorBundle (n + 1) ζ] where
  /-- The space `base` over which the boundary bundle lies. -/
  base : Type u
  [topologicalSpace : TopologicalSpace base]
  /-- The fibres of the boundary bundle. -/
  bundle : base → Type u
  [addCommGroup : ∀ b, AddCommGroup (bundle b)]
  [module : ∀ b, Module ℝ (bundle b)]
  [totalSpaceTopology : TopologicalSpace (TotalSpace (𝔼 n) bundle)]
  /-- The boundary bundle is a real vector bundle of rank `n`. -/
  [isRankVectorBundle : IsRankVectorBundle n bundle]
  /-- The isometric embedding `ι : ℝⁿ → ℝⁿ⁺¹`. -/
  inclusion : 𝔼 n →ₗᵢ[ℝ] 𝔼 (n + 1)
  /-- The unit normal vector `ν` of the image of `ι`. -/
  normal : 𝔼 (n + 1)
  normal_mem : normal ∈ (LinearMap.range inclusion.toLinearMap)ᗮ
  norm_normal : ‖normal‖ = 1
  /-- The map `φ : base → Y`. -/
  toFun : C(base, Y)
  /-- The isomorphism `bundle ⊕ ℝ ≃ φ^*ζ` on the fibres. -/
  splitting : ∀ b, (bundle b × ℝ) ≃ₗ[ℝ] ζ (toFun b)
  continuous_splitting : Continuous fun p : TotalSpace (𝔼 n × ℝ) (bundle ×ᵇ Trivial base ℝ) =>
    (⟨p.proj, splitting p.proj p.2⟩ : TotalSpace (𝔼 (n + 1)) (⇑toFun *ᵖ ζ))
  continuous_splitting_symm : Continuous fun q : TotalSpace (𝔼 (n + 1)) (⇑toFun *ᵖ ζ) =>
    (⟨q.proj, (splitting q.proj).symm q.2⟩ : TotalSpace (𝔼 n × ℝ) (bundle ×ᵇ Trivial base ℝ))

namespace BoundaryTangentialStructure

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {ζ : Y → Type*} [∀ y, AddCommGroup (ζ y)]
  [∀ y, Module ℝ (ζ y)] [TopologicalSpace (TotalSpace (𝔼 (n + 1)) ζ)]
  [IsRankVectorBundle (n + 1) ζ] (S : BoundaryTangentialStructure n ζ)

/-- The topology of the base. -/
instance : TopologicalSpace S.base := S.topologicalSpace

/-- The addition on the fibres of the boundary bundle. -/
instance (b : S.base) : AddCommGroup (S.bundle b) := S.addCommGroup b

/-- The fibres of the boundary bundle are real vector spaces. -/
instance (b : S.base) : Module ℝ (S.bundle b) := S.module b

/-- The topology of the total space of the boundary bundle. -/
instance : TopologicalSpace (TotalSpace (𝔼 n) S.bundle) := S.totalSpaceTopology

instance : IsRankVectorBundle n S.bundle := S.isRankVectorBundle

end BoundaryTangentialStructure

end Manifold

namespace ChartedSpace

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- The boundary of `X` is the disjoint union of three kinds of sets: the images under `ψ` of the
products of the cubes with the interiors of the pieces `P`, the images under `ι ∘ γ` of the products
of the cubes with the interiors of the pieces `Q` of the colored boundary `B`, and the image under
`ι` of the interior of `B`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Remark A.28. -/
def IsColoredBoundaryDecomposition {P Q : Bool → ℕ → Type*} {B : Type*} (q r : ℕ → ℕ) (b : ℕ)
    [∀ δ j, TopologicalSpace (P δ j)] [∀ δ j, ChartedSpace (EuclideanQuadrant (q j)) (P δ j)]
    [∀ δ j, TopologicalSpace (Q δ j)] [∀ δ j, ChartedSpace (EuclideanQuadrant (r j)) (Q δ j)]
    [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant b) B]
    (ψ : ∀ δ j, (Fin j → unitInterval) × P δ j → X) (ι : B → X)
    (γ : ∀ δ j, (Fin j → unitInterval) × Q δ j → B) : Prop :=
  let S : (Bool × ℕ) ⊕ Option (Bool × ℕ) → Set X := fun
    | .inl a => ψ a.1 a.2 '' (univ ×ˢ depthStratum (m := q a.2) (P a.1 a.2) 0)
    | .inr (some a) => ι '' (γ a.1 a.2 '' (univ ×ˢ depthStratum (m := r a.2) (Q a.1 a.2) 0))
    | .inr none => ι '' depthStratum (m := b) B 0
  Pairwise (Disjoint on S) ∧ ⋃ a, S a = cornerBoundary (m := m) X

end ChartedSpace

namespace Bordism

/-- The data of a `k`-morphism of depth `d` in `Bord_{n,B}` on a compact `k`-manifold `X` with
corners: the pieces `X^δ_{-(j+1)}` of its boundary (`piece δ j`) and its colored boundary `B_{-1}`
(`colored`) with the pieces `B^δ_{-(j+2)}` (`coloredPiece δ j`). The diffeomorphisms of the source
are replaced by the embeddings that they combine to: `ψ δ j` of `[0,1]^j × X^δ_{-(j+1)}` in `X`,
`γ δ j` of `[0,1]^j × B^δ_{-(j+2)}` in `B_{-1}` and `ι` of `B_{-1}` in `X`, and the same for the
pieces. The incoming pieces have `δ = false`, the outgoing ones `δ = true`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Definition A.24, Remark A.28.
-/
structure ColoredDepthMorphism (n k d : ℕ) (X : Type u) [TopologicalSpace X]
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
  colored : Type u
  [topologicalSpaceColored : TopologicalSpace colored]
  [chartedSpaceColored : ChartedSpace (EuclideanQuadrant (k - 1)) colored]
  [isManifoldColored : IsManifold (𝓠 (k - 1)) ∞ colored]
  [compactSpaceColored : CompactSpace colored]
  [t2SpaceColored : T2Space colored]
  coloredPiece : Bool → ℕ → Type u
  [topologicalSpaceCP : ∀ δ j, TopologicalSpace (coloredPiece δ j)]
  [chartedSpaceCP : ∀ δ j, ChartedSpace (EuclideanQuadrant (k - (j + 2))) (coloredPiece δ j)]
  [isManifoldCP : ∀ δ j, IsManifold (𝓠 (k - (j + 2))) ∞ (coloredPiece δ j)]
  [compactSpaceCP : ∀ δ j, CompactSpace (coloredPiece δ j)]
  [t2SpaceCP : ∀ δ j, T2Space (coloredPiece δ j)]
  depth_piece_le : ∀ δ j, depth (m := k - (j + 1)) (piece δ j) ≤ d - (j + 1)
  depth_colored_le : depth (m := k - 1) colored ≤ d - 1
  depth_coloredPiece_le : ∀ δ j, depth (m := k - (j + 2)) (coloredPiece δ j) ≤ d - (j + 2)
  isEmpty_piece : ∀ δ j, d ≤ j → IsEmpty (piece δ j)
  isEmpty_coloredPiece : ∀ δ j, d ≤ j + 1 → IsEmpty (coloredPiece δ j)
  nonempty_top : 0 < d → (∃ δ, Nonempty (piece δ (d - 1))) ∨ (d = 1 ∧ Nonempty colored) ∨
    ∃ δ, 2 ≤ d ∧ Nonempty (coloredPiece δ (d - 2))
  ψ : ∀ δ j, (Fin j → unitInterval) × piece δ j → X
  ψPiece : ∀ δ j ε l, (Fin l → unitInterval) × piece ε (j + 1 + l) → piece δ j
  ι : colored → X
  γ : ∀ δ j, (Fin j → unitInterval) × coloredPiece δ j → colored
  γPiece : ∀ δ j ε l, (Fin l → unitInterval) × coloredPiece ε (j + 1 + l) → coloredPiece δ j
  ιPiece : ∀ δ j, coloredPiece δ j → piece δ j
  isSmoothEmbedding_ψ : ∀ δ j, IsSmoothEmbedding ((𝓒 j).prod (𝓠 (k - (j + 1)))) (𝓠 k) ∞ (ψ δ j)
  isSmoothEmbedding_ψPiece : ∀ δ j ε l, IsSmoothEmbedding
    ((𝓒 l).prod (𝓠 (k - (j + 1 + l + 1)))) (𝓠 (k - (j + 1))) ∞ (ψPiece δ j ε l)
  isSmoothEmbedding_ι : IsSmoothEmbedding (𝓠 (k - 1)) (𝓠 k) ∞ ι
  isSmoothEmbedding_γ : ∀ δ j,
    IsSmoothEmbedding ((𝓒 j).prod (𝓠 (k - (j + 2)))) (𝓠 (k - 1)) ∞ (γ δ j)
  isSmoothEmbedding_γPiece : ∀ δ j ε l, IsSmoothEmbedding
    ((𝓒 l).prod (𝓠 (k - (j + 1 + l + 2)))) (𝓠 (k - (j + 2))) ∞ (γPiece δ j ε l)
  isSmoothEmbedding_ιPiece : ∀ δ j,
    IsSmoothEmbedding (𝓠 (k - (j + 2))) (𝓠 (k - (j + 1))) ∞ (ιPiece δ j)
  isColoredBoundaryDecomposition : IsColoredBoundaryDecomposition (m := k)
    (fun j => k - (j + 1)) (fun j => k - (j + 2)) (k - 1) ψ ι γ
  isColoredBoundaryDecomposition_piece : ∀ δ j, IsColoredBoundaryDecomposition (m := k - (j + 1))
    (fun l => k - (j + 1 + l + 1)) (fun l => k - (j + 1 + l + 2)) (k - (j + 2))
    (ψPiece δ j) (ιPiece δ j) (γPiece δ j)
  isBoundaryDecomposition_colored : IsBoundaryDecomposition (m := k - 1) (fun j => k - (j + 2)) γ
  isBoundaryDecomposition_coloredPiece : ∀ δ j, IsBoundaryDecomposition (m := k - (j + 2))
    (fun l => k - (j + 1 + l + 2)) (γPiece δ j)
  ψ_ψPiece : ∀ δ i ε l (t : Fin i → unitInterval) (s : Fin l → unitInterval)
    (z : piece ε (i + 1 + l)), ψ δ i (t, ψPiece δ i ε l (s, z)) =
      ψ ε (i + 1 + l) (Fin.append (Fin.append t fun _ : Fin 1 => bif δ then 1 else 0) s, z)
  γ_γPiece : ∀ δ i ε l (t : Fin i → unitInterval) (s : Fin l → unitInterval)
    (z : coloredPiece ε (i + 1 + l)), γ δ i (t, γPiece δ i ε l (s, z)) =
      γ ε (i + 1 + l) (Fin.append (Fin.append t fun _ : Fin 1 => bif δ then 1 else 0) s, z)
  ψ_ιPiece : ∀ δ j (t : Fin j → unitInterval) (z : coloredPiece δ j),
    ψ δ j (t, ιPiece δ j z) = ι (γ δ j (t, z))

attribute [instance] ColoredDepthMorphism.topologicalSpace ColoredDepthMorphism.chartedSpace
  ColoredDepthMorphism.isManifold ColoredDepthMorphism.compactSpace ColoredDepthMorphism.t2Space
  ColoredDepthMorphism.topologicalSpaceColored ColoredDepthMorphism.chartedSpaceColored
  ColoredDepthMorphism.isManifoldColored ColoredDepthMorphism.compactSpaceColored
  ColoredDepthMorphism.t2SpaceColored ColoredDepthMorphism.topologicalSpaceCP
  ColoredDepthMorphism.chartedSpaceCP ColoredDepthMorphism.isManifoldCP
  ColoredDepthMorphism.compactSpaceCP ColoredDepthMorphism.t2SpaceCP

namespace ColoredDepthMorphism

variable {n k d : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant k) X]
  [IsManifold (𝓠 k) ∞ X] [CompactSpace X] [T2Space X]

/-- The subspace `T_{x,-i}X` of the tangent space at `x = ψ(p)`: for `i = 0` the whole space, for
`i ≥ 1` the image under `dψ` of the vectors whose first `i - 1` cube coordinates vanish.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, (A.11), (A.12). -/
def tangentFiltration (B : ColoredDepthMorphism n k d X) (δ : Bool) (j : ℕ)
    (p : (Fin j → unitInterval) × B.piece δ j) (i : ℕ) :
    Submodule ℝ (TangentSpace (𝓠 k) (B.ψ δ j p)) :=
  if i = 0 then ⊤ else
    Submodule.map (mfderiv ((𝓒 j).prod (𝓠 (k - (j + 1)))) (𝓠 k) (B.ψ δ j) p).toLinearMap
      (⨅ (l : Fin j) (_ : (l : ℕ) + 1 < i), LinearMap.ker ((LinearMap.proj (R := ℝ) l).comp
        (LinearMap.fst ℝ (Fin j → EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin (k - (j + 1)))))))

/-- The arrow of time on the line `T_{x,-i}X / T_{x,-(i+1)}X` at `x = ψ(p)`, given by the vectors of
`T_{x,-i}X` in its positive direction. For `i = 0` this direction leads into `X` if the piece is
incoming and out of `X` if it is outgoing; for `i ≥ 1` it points towards increasing `tᵢ`, the `i`-th
coordinate of the cube, at the end `tᵢ = 1` as well.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.2, (A.13), and §A.3.2. -/
def arrowOfTime (B : ColoredDepthMorphism n k d X) (δ : Bool) (j : ℕ)
    (p : (Fin j → unitInterval) × B.piece δ j) (i : ℕ) : Set (TangentSpace (𝓠 k) (B.ψ δ j p)) :=
  if i = 0 then
    {w | ∃ v ∈ inwardTangentCone (𝓠 k) (B.ψ δ j p), v ∉ B.tangentFiltration δ j p 1 ∧
      (bif δ then -w else w) - v ∈ B.tangentFiltration δ j p 1}
  else
    mfderiv ((𝓒 j).prod (𝓠 (k - (j + 1)))) (𝓠 k) (B.ψ δ j) p ''
      {v : (Fin j → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin (k - (j + 1))) |
        ∃ l : Fin j, (l : ℕ) + 1 = i ∧
          (0 : ℝ) < mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) (p.1 l) (v.1 l) ∧
          ∀ l' : Fin j, l' < l → v.1 l' = 0}

/-- The subspace `T_{x,-i}X` of the tangent space at a point `x = ι(γ(p))` of the colored boundary:
for `i = 0` the whole space, for `i = 1` the tangent space of the colored boundary, and for `i ≥ 2`
the image under `d(ι ∘ γ)` of the vectors whose first `i - 2` cube coordinates vanish.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, (A.30), (A.31). -/
def coloredTangentFiltration (B : ColoredDepthMorphism n k d X) (δ : Bool) (j : ℕ)
    (p : (Fin j → unitInterval) × B.coloredPiece δ j) (i : ℕ) :
    Submodule ℝ (TangentSpace (𝓠 k) (B.ι (B.γ δ j p))) :=
  if i = 0 then ⊤ else if i = 1 then
    LinearMap.range (mfderiv (𝓠 (k - 1)) (𝓠 k) B.ι (B.γ δ j p)).toLinearMap
  else Submodule.map (mfderiv ((𝓒 j).prod (𝓠 (k - (j + 2)))) (𝓠 k) (B.ι ∘ B.γ δ j) p).toLinearMap
      (⨅ (l : Fin j) (_ : (l : ℕ) + 2 < i), LinearMap.ker ((LinearMap.proj (R := ℝ) l).comp
        (LinearMap.fst ℝ (Fin j → EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin (k - (j + 2)))))))

/-- The arrow of time on the line `T_{x,-i}X / T_{x,-(i+1)}X` at a point `x = ι(γ(p))` of the
colored boundary, given by the vectors of `T_{x,-i}X` in its positive direction. For `i = 0` this
direction leads into `X`, for a boundary theory `1 → τF`, or, if `out` holds, out of `X`, for a
boundary theory `τF → 1`. For `i = 1` it leads into the colored boundary if the piece is incoming
and out of it if the piece is outgoing. For `i ≥ 2` it points towards increasing `tᵢ₋₁`, the
`(i - 1)`-th coordinate of the cube, at the end `tᵢ₋₁ = 1` as well.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.3.2, (A.32). -/
def coloredArrowOfTime (B : ColoredDepthMorphism n k d X) (out δ : Bool) (j : ℕ)
    (p : (Fin j → unitInterval) × B.coloredPiece δ j) (i : ℕ) :
    Set (TangentSpace (𝓠 k) (B.ι (B.γ δ j p))) :=
  if i = 0 then
    {w | ∃ v ∈ inwardTangentCone (𝓠 k) (B.ι (B.γ δ j p)), v ∉ B.coloredTangentFiltration δ j p 1 ∧
      (bif out then -w else w) - v ∈ B.coloredTangentFiltration δ j p 1}
  else if i = 1 then
    mfderiv (𝓠 (k - 1)) (𝓠 k) B.ι (B.γ δ j p) '' {w | ∃ v ∈ inwardTangentCone (𝓠 (k - 1))
      (B.γ δ j p), v ∉ LinearMap.range (mfderiv ((𝓒 j).prod (𝓠 (k - (j + 2)))) (𝓠 (k - 1))
        (B.γ δ j) p).toLinearMap ∧ (bif δ then -w else w) - v ∈
      LinearMap.range (mfderiv ((𝓒 j).prod (𝓠 (k - (j + 2)))) (𝓠 (k - 1)) (B.γ δ j) p).toLinearMap}
  else
    mfderiv ((𝓒 j).prod (𝓠 (k - (j + 2)))) (𝓠 k) (B.ι ∘ B.γ δ j) p ''
      {v : (Fin j → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin (k - (j + 2))) |
        ∃ l : Fin j, (l : ℕ) + 2 = i ∧
          (0 : ℝ) < mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) (p.1 l) (v.1 l) ∧
          ∀ l' : Fin j, l' < l → v.1 l' = 0}

end ColoredDepthMorphism

end Bordism

/-- The inclusion `ℝⁿ → ℝⁿ⁺¹`, `(ξ¹, …, ξⁿ) ↦ (ξ¹, …, ξⁿ, 0)`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, (A.35). -/
def EuclideanSpace.boundaryInclusion (n : ℕ) : 𝔼 n →ₗᵢ[ℝ] 𝔼 (n + 1) where
  toFun ξ := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) ξ.ofLp 0)
  map_add' ξ η := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [WithLp.ofLp_add, Fin.snoc_last, Fin.snoc_castSucc, Pi.add_apply, PiLp.add_apply,
        add_zero]
  map_smul' c ξ := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [WithLp.ofLp_smul, Fin.snoc_last, Fin.snoc_castSucc, Pi.smul_apply,
        RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, mul_zero]
  norm_map' ξ := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]

namespace InnerProductSpace

variable (n : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Stiefel manifold of isometric embeddings `ℝⁿ → H`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Remark A.34. -/
abbrev Stiefel : Type _ := {f : 𝔼 n →L[ℝ] H // Isometry f}

variable {n H} in
/-- Two frames are equivalent if an isometry in `G` carries one to the other. -/
def Stiefel.orbitSetoid (G : Subgroup (𝔼 n ≃ₗᵢ[ℝ] 𝔼 n)) : Setoid (Stiefel n H) where
  r f g := ∃ A ∈ G, ⇑g.1 = ⇑f.1 ∘ ⇑A
  iseqv := ⟨fun _ => ⟨1, G.one_mem, rfl⟩,
    fun ⟨A, hA, h⟩ => ⟨A⁻¹, G.inv_mem hA, by
      rw [h, LinearIsometryEquiv.coe_inv]; funext x
      simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]⟩,
    fun ⟨A, hA, h⟩ ⟨B, hB, h'⟩ => ⟨A * B, G.mul_mem hA hB, by
      rw [h', h, LinearIsometryEquiv.coe_mul]; rfl⟩⟩

/-- The Grassmannian `Gr_n` of `n`-dimensional subspaces of `H`, as the quotient of the Stiefel
manifold by the orthogonal group.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Remark A.34. -/
abbrev Grassmannian : Type _ :=
  Quotient (Stiefel.orbitSetoid (H := H) (⊤ : Subgroup (𝔼 n ≃ₗᵢ[ℝ] 𝔼 n)))

/-- The isometries of `ℝⁿ⁺¹` that fix the last basis vector: the image of `O_n` in `O_{n+1}`. -/
def boundaryOrthogonalSubgroup : Subgroup (𝔼 (n + 1) ≃ₗᵢ[ℝ] 𝔼 (n + 1)) where
  carrier := {A | A (EuclideanSpace.single (Fin.last n) 1) = EuclideanSpace.single (Fin.last n) 1}
  mul_mem' {A B} hA hB := by
    have hA' : A (EuclideanSpace.single (Fin.last n) 1) = _ := hA
    have hB' : B (EuclideanSpace.single (Fin.last n) 1) = _ := hB
    show A (B _) = _
    rw [hB', hA']
  one_mem' := rfl
  inv_mem' {A} hA := by
    have hA' : A (EuclideanSpace.single (Fin.last n) 1) = _ := hA
    exact A.symm_apply_eq.2 hA'.symm

/-- The space of `n`-dimensional subspaces of `H` with a unit normal vector, as the quotient of the
Stiefel manifold of `(n + 1)`-frames by `O_n`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Remark A.34. -/
abbrev BoundaryGrassmannian : Type _ :=
  Quotient (Stiefel.orbitSetoid (H := H) (boundaryOrthogonalSubgroup n))

variable {n H}

/-- The quotient map `ρ_n` from the Stiefel manifold of `(n + 1)`-frames. -/
def Stiefel.toBoundaryGrassmannian : Stiefel (n + 1) H → BoundaryGrassmannian n H :=
  Quotient.mk _

/-- The `(n + 1)`-dimensional subspace spanned by a subspace and its unit normal vector. -/
def BoundaryGrassmannian.toGrassmannian : BoundaryGrassmannian n H → Grassmannian (n + 1) H :=
  Quotient.lift (Quotient.mk _) fun _ _ ⟨A, _, h⟩ => Quotient.sound ⟨A, Subgroup.mem_top A, h⟩

/-- The subspace without its unit normal vector. -/
def BoundaryGrassmannian.forget (x : BoundaryGrassmannian n H) : Grassmannian n H :=
  Quotient.mk _ ⟨x.out.1.comp (EuclideanSpace.boundaryInclusion n).toContinuousLinearMap,
    x.out.2.comp (EuclideanSpace.boundaryInclusion n).isometry⟩

end InnerProductSpace
