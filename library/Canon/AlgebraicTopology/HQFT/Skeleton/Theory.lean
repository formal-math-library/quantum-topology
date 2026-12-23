import Canon.AlgebraicTopology.HQFT.Lattice.Theory
import Canon.AlgebraicTopology.HQFT.Skeleton

open scoped Manifold TensorProduct

universe u v

noncomputable section

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  {X : Type v} [TopologicalSpace X] {x : X}

namespace ComplementaryLemmas

/-- The splitting `sP` of a disjoint union `P = M ⊔ N` is made up of the splittings `sM` and `sN`:
the bijection `e` matches its split points with those of `M` and `N`, which carry the same
elements.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.5, Step 1.
Catalogue: qt-def-split-1-dimensional-x-manifold-and-its-module-a-m. -/
structure IsSplitUnion {M N P : HQFT.XManifold.{u} X x 1} (D : M.DisjointUnion N P)
    (sM : M.Splitting) (sN : N.Splitting) (sP : P.Splitting)
    (e : sP.SplitPoint ≃ sM.SplitPoint ⊕ sN.SplitPoint) : Prop where
  point_inl : ∀ p, sP.point (e.symm (.inl p)).1 (e.symm (.inl p)).2 = D.i (sM.point p.1 p.2)
  point_inr : ∀ p, sP.point (e.symm (.inr p)).1 (e.symm (.inr p)).2 = D.j (sN.point p.1 p.2)
  label_inl : ∀ p, sP.label (e.symm (.inl p)).1 (e.symm (.inl p)).2 = sM.label p.1 p.2
  label_inr : ∀ p, sP.label (e.symm (.inr p)).1 (e.symm (.inr p)).2 = sN.label p.1 p.2

/-- The splitting `A(P) = A(M) ⊗ A(N)` of the module of a disjoint union `P = M ⊔ N` of split
1-manifolds: the tensor factors over the split points of `P` are sorted into those over `M` and
those over `N`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.5, Step 1.
Catalogue: qt-def-split-1-dimensional-x-manifold-and-its-module-a-m. -/
def skeletonSplit {M N P : HQFT.XManifold.{u} X x 1} {D : M.DisjointUnion N P}
    {sM : M.Splitting} {sN : N.Splitting} {sP : P.Splitting}
    {e : sP.SplitPoint ≃ sM.SplitPoint ⊕ sN.SplitPoint} (he : IsSplitUnion D sM sN sP e)
    (𝒜 : π → Submodule K L) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) :
    sP.splitModule 𝒜 φ ≃ₗ[K] sM.splitModule 𝒜 φ ⊗[K] sN.splitModule 𝒜 φ :=
  splitTensor e (S := fun p => 𝒜 (φ (sP.label p.1 p.2)))
    (fun p => congrArg (fun g => 𝒜 (φ g)) (he.label_inl p))
    fun p => congrArg (fun g => 𝒜 (φ g)) (he.label_inr p)

end ComplementaryLemmas

namespace HQFT

variable [DecidableEq π]

/-- The HQFT `(Â, τ̂)` of a biangular π-algebra via skeletons: an HQFT with target a `K(π, 1)`,
with inclusions of `Â(M)` into `A(M, s)` for all splittings `s`, onto the cylinder image,
intertwining `τ̂(W)` with each `⟨g⟩`. They carry the identifications of the HQFT to those of the
construction: `Â(M ⊔ N) ≅ Â(M) ⊗ Â(N)` is the restriction of `A(M ⊔ N) = A(M) ⊗ A(N)`, and
`Â(∅) = K = A(∅)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.5, Step 3.
Catalogue: qt-con-the-1-1-dimensional-hqft-built-from-a-biangular-algebra-via. -/
structure SkeletonHQFT (h : IsBiangularAlgebra 𝒜) (X : Type v) [TopologicalSpace X] (x : X)
    extends HQFT.{u} X x 1 K where
  isEilenbergMacLaneOne : IsEilenbergMacLaneOne π X
  /-- `π₁(X, x)ᵐᵒᵖ ≅ π`. -/
  fundamentalGroupEquiv : (FundamentalGroup X x)ᵐᵒᵖ ≃* π
  /-- The inclusion `Â(M) → A(M, s)`. -/
  stateMap : ∀ (M : XManifold.{u} X x 1) (s : M.Splitting),
    space M →ₗ[K] s.splitModule 𝒜 fundamentalGroupEquiv.toMonoidHom
  stateMap_injective : ∀ M s, Function.Injective (stateMap M s)
  /-- `Â(M)` is the image of the amplitude of a cylinder. -/
  range_stateMap : ∀ (W : XSurface.{u} X x) s₀ s₁ k₀ m k₁ (P : W.SkeletonPresentation s₀ s₁ k₀ m k₁)
    (M : XManifold.{u} X x 1), M.Cylinder W → LinearMap.range (stateMap _ s₁) =
      LinearMap.range (P.amplitude h fundamentalGroupEquiv.toMonoidHom)
  /-- The inclusions intertwine `τ̂(W)` with `⟨g⟩`. -/
  stateMap_τ : ∀ (W : XSurface.{u} X x) s₀ s₁ k₀ m k₁ (P : W.SkeletonPresentation s₀ s₁ k₀ m k₁),
    stateMap _ s₁ ∘ₗ τ W = P.amplitude h fundamentalGroupEquiv.toMonoidHom ∘ₗ stateMap _ s₀
  /-- On an empty `M` the inclusion is `Â(∅) = K = A(∅)`. -/
  stateMap_empty : ∀ M s (hM : IsEmpty M.M) (v : space M),
    stateMap M s v = unitIso M hM v • PiTensorProduct.tprod K fun p => hM.elim (p.1 : M.M)
  /-- The inclusions carry `Â(M ⊔ N) ≅ Â(M) ⊗ Â(N)` to `A(M ⊔ N) = A(M) ⊗ A(N)`. -/
  stateMap_tensor : ∀ {M N P : XManifold.{u} X x 1} {D : M.DisjointUnion N P} {sM : M.Splitting}
    {sN : N.Splitting} {sP : P.Splitting} {e : sP.SplitPoint ≃ sM.SplitPoint ⊕ sN.SplitPoint}
    (he : ComplementaryLemmas.IsSplitUnion D sM sN sP e),
    (ComplementaryLemmas.skeletonSplit he 𝒜 fundamentalGroupEquiv.toMonoidHom).toLinearMap ∘ₗ
        stateMap P sP =
      TensorProduct.map (stateMap M sM) (stateMap N sN) ∘ₗ (tensorIso D).toLinearMap

end HQFT

end
