import Canon.AlgebraicTopology.HQFT.LatticeState.Split

open scoped Manifold TensorProduct DirectSum
open Set Topology Topology.CWComplex

universe u v

noncomputable section

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  {X : Type v} [TopologicalSpace X] {x : X}

namespace HQFT

open scoped Classical in
/-- The (1+1)-dimensional HQFT `(Â, τ̂)` of a non-degenerate π-algebra, as a carrier: an HQFT with
target a `K(π, 1)`, with injections `Â(M) → A(M)` for every CW-decomposition, onto the image of
the cylinder map, intertwining `τ̂(W)` with `τ(W)` (for closed `W`, `τ̂(W) = τ(W)`). They carry the
identifications of the HQFT to those of the construction: `Â(M ⊔ N) ≅ Â(M) ⊗ Â(N)` is the
restriction of the splitting `A(M ⊔ N) ≅ A(M) ⊗ A(N)`, and `Â(∅) = K = A(∅)`.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 3 (unnumbered).
Catalogue: qt-con-hqft-associated-to-a-non-degenerate-algebra. -/
structure NonDegenerateLatticeHQFT [Finite π] (h : IsNonDegenerateAlgebra 𝒜) (X : Type v)
    [TopologicalSpace X] (x : X) extends HQFT.{u} X x 1 K where
  /-- The target is an Eilenberg–MacLane space `K(π, 1)`. -/
  isEilenbergMacLaneOne : IsEilenbergMacLaneOne π X
  /-- The identification `π₁(X, x)ᵐᵒᵖ ≅ π`. -/
  fundamentalGroupEquiv : (FundamentalGroup X x)ᵐᵒᵖ ≃* π
  /-- The inclusion `Â(M) → A(M)`. -/
  stateMap : ∀ (M : XManifold.{u} X x 1) [CWComplex (univ : Set M.M)]
    (d : M.OrientedCWDecomposition), space M →ₗ[K] d.latticeStateModule 𝒜
      fundamentalGroupEquiv.toMonoidHom
  /-- The inclusion `Â(M) → A(M)` is injective. -/
  stateMap_injective : ∀ (M : XManifold.{u} X x 1) [CWComplex (univ : Set M.M)]
    (d : M.OrientedCWDecomposition), Function.Injective (stateMap M d)
  /-- `Â(M)` is the image of the cylinder map `τ(M × [0, 1])`. -/
  range_stateMap : ∀ (W : XSurface.{u} X x) [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    (d₀ : W.xBase₀.OrientedCWDecomposition) (d₁ : W.xBase₁.OrientedCWDecomposition) (m : ℕ)
    (P : W.FlagPresentation d₀.k m d₁.k), ComplementaryLemmas.ExtendsDecompositions P →
    (∃ M : XManifold.{u} X x 1, Nonempty (M.Cylinder W)) → LinearMap.range (stateMap _ d₁) =
      LinearMap.range (XSurface.latticeCobordismMap h P fundamentalGroupEquiv.toMonoidHom)
  /-- The inclusions intertwine `τ̂(W)` with `τ(W)`. -/
  stateMap_τ : ∀ (W : XSurface.{u} X x) [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    (d₀ : W.xBase₀.OrientedCWDecomposition) (d₁ : W.xBase₁.OrientedCWDecomposition) (m : ℕ)
    (P : W.FlagPresentation d₀.k m d₁.k), ComplementaryLemmas.ExtendsDecompositions P →
    stateMap _ d₁ ∘ₗ τ W =
      XSurface.latticeCobordismMap h P fundamentalGroupEquiv.toMonoidHom ∘ₗ stateMap _ d₀
  /-- On an empty `M`, `Â(∅) = K = A(∅)`: `v` goes to `v` times the unit tensor, in the summand of
  the unique enriched system. -/
  stateMap_empty : ∀ (M : XManifold.{u} X x 1) [CWComplex (univ : Set M.M)]
    (d : M.OrientedCWDecomposition) (hM : IsEmpty M.M) (s : M.CharacteristicEnrichedSystem)
    (v : space M), stateMap M d v = DirectSum.lof K _ _ s
      (unitIso M hM v • PiTensorProduct.tprod K fun e => hM.elim (map 1 e 0))
  /-- The inclusions carry the identification `Â(M ⊔ N) ≅ Â(M) ⊗ Â(N)` to the splitting
  `A(M ⊔ N) ≅ A(M) ⊗ A(N)`. -/
  stateMap_tensor : ∀ {M N P : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    [CWComplex (univ : Set N.M)] [CWComplex (univ : Set P.M)] {D : M.DisjointUnion N P}
    {dM : M.OrientedCWDecomposition} {dN : N.OrientedCWDecomposition}
    {dP : P.OrientedCWDecomposition}
    (hD : ComplementaryLemmas.IsDisjointUnionDecomposition D dM dN dP),
    (ComplementaryLemmas.latticeStateSplit hD 𝒜 fundamentalGroupEquiv.toMonoidHom).toLinearMap ∘ₗ
        stateMap P dP =
      TensorProduct.map (stateMap M dM) (stateMap N dN) ∘ₗ (tensorIso D).toLinearMap

end HQFT

end
