import Canon.AlgebraicTopology.HQFT.Lattice

open scoped Manifold TensorProduct
open Set Topology Topology.CWComplex

universe u v w

noncomputable section

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}

namespace ComplementaryLemmas

/-- Tensors over a family of submodules whose index set is the disjoint union of two, `ι ≃ ι₁ ⊕ ι₂`,
split as `⨂_a S_a ≅ (⨂_b S₁_b) ⊗ (⨂_c S₂_c)`: `⨂_a v_a` goes to the tensor of its factors over `ι₁`
times that of its factors over `ι₂`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 1).
Catalogue: qt-con-the-module-a-m-of-a-trivialized-1-manifold. -/
def splitTensor {ι ι₁ ι₂ : Type*} (e : ι ≃ ι₁ ⊕ ι₂) {S : ι → Submodule K L}
    {S₁ : ι₁ → Submodule K L} {S₂ : ι₂ → Submodule K L} (h₁ : ∀ b, S (e.symm (.inl b)) = S₁ b)
    (h₂ : ∀ b, S (e.symm (.inr b)) = S₂ b) :
    (⨂[K] a, S a) ≃ₗ[K] (⨂[K] b, S₁ b) ⊗[K] (⨂[K] b, S₂ b) :=
  PiTensorProduct.reindex K (fun a => ↥(S a)) e ≪≫ₗ
    (PiTensorProduct.tmulEquivDep K fun s => ↥(S (e.symm s))).symm ≪≫ₗ
    TensorProduct.congr (PiTensorProduct.congr fun b => LinearEquiv.ofEq _ _ (h₁ b))
      (PiTensorProduct.congr fun b => LinearEquiv.ofEq _ _ (h₂ b))

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The splitting `A(L) ≅ A(M) ⊗ A(N)` of the module of a disjoint union `L = M ⊔ N` of
trivialized 1-manifolds, for compatible trivializations: the tensor factors over the edges of `L`
are sorted into those over `M` and those over `N`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 1).
Catalogue: qt-con-the-module-a-m-of-a-trivialized-1-manifold. -/
def latticeSplit {M N P : HQFT.XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    [CWComplex (univ : Set N.M)] [CWComplex (univ : Set P.M)] {D : M.DisjointUnion N P}
    {tM : M.Trivialization} {tN : N.Trivialization} {tP : P.Trivialization}
    (hD : HQFT.XManifold.Trivialization.IsDisjointUnion D tM tN tP) (𝒜 : π → Submodule K L)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) :
    tP.latticeModule 𝒜 φ ≃ₗ[K] tM.latticeModule 𝒜 φ ⊗[K] tN.latticeModule 𝒜 φ :=
  splitTensor hD.choose (S := fun e => 𝒜 (φ (tP.system (e, tP.positive e))))
    (S₁ := fun e => 𝒜 (φ (tM.system (e, tM.positive e))))
    (S₂ := fun e => 𝒜 (φ (tN.system (e, tN.positive e))))
    (fun b => congrArg (fun g => 𝒜 (φ g))
      (hD.choose_spec.1 _ b (hD.choose.apply_symm_apply _)).2)
    fun b => congrArg (fun g => 𝒜 (φ g)) (hD.choose_spec.2 _ b (hD.choose.apply_symm_apply _)).2

/-- The splitting sorts the factors of a pure tensor.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 1).
Catalogue: qt-con-the-module-a-m-of-a-trivialized-1-manifold. -/
theorem splitTensor_tprod {ι ι₁ ι₂ : Type*} (e : ι ≃ ι₁ ⊕ ι₂) {S : ι → Submodule K L}
    {S₁ : ι₁ → Submodule K L} {S₂ : ι₂ → Submodule K L} (h₁ : ∀ b, S (e.symm (.inl b)) = S₁ b)
    (h₂ : ∀ b, S (e.symm (.inr b)) = S₂ b) (v : ∀ a, S a) :
    splitTensor e h₁ h₂ (PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod K (fun b => ⟨v (e.symm (.inl b)), h₁ b ▸ (v _).2⟩) ⊗ₜ
        PiTensorProduct.tprod K (fun b => ⟨v (e.symm (.inr b)), h₂ b ▸ (v _).2⟩) := by
  simp only [splitTensor, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
    PiTensorProduct.tmulEquivDep_symm_apply, TensorProduct.congr_tmul, PiTensorProduct.congr_tprod]
  rfl

/-- The splitting respects lines: for fixed elements `u_α ∈ L_α` it sends the tensor of the
`u_{g_e}` over `L = M ⊔ N` to the product of those over `M` and `N`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 1).
Catalogue: qt-con-the-module-a-m-of-a-trivialized-1-manifold. -/
theorem latticeSplit_comp_toSpanSingleton {M N P : HQFT.XManifold.{u} X x 1}
    [CWComplex (univ : Set M.M)] [CWComplex (univ : Set N.M)] [CWComplex (univ : Set P.M)]
    {D : M.DisjointUnion N P} {tM : M.Trivialization} {tN : N.Trivialization}
    {tP : P.Trivialization} (hD : HQFT.XManifold.Trivialization.IsDisjointUnion D tM tN tP)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) (u : ∀ α, 𝒜 α) :
    (latticeSplit hD 𝒜 φ).toLinearMap ∘ₗ LinearMap.toSpanSingleton K _
        (PiTensorProduct.tprod K fun e => u (φ (tP.system (e, tP.positive e)))) =
      TensorProduct.map
          (LinearMap.toSpanSingleton K _
            (PiTensorProduct.tprod K fun e => u (φ (tM.system (e, tM.positive e)))))
          (LinearMap.toSpanSingleton K _
            (PiTensorProduct.tprod K fun e => u (φ (tN.system (e, tN.positive e))))) ∘ₗ
        (TensorProduct.lid K K).symm.toLinearMap := by
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, LinearEquiv.coe_coe,
    TensorProduct.lid_symm_apply, TensorProduct.map_tmul]
  refine (splitTensor_tprod _ _ _ _).trans (congrArg₂ _ ?_ ?_)
  · refine congrArg _ (funext fun b => Subtype.ext ?_)
    exact congrArg (fun g => (u (φ g) : L))
      (hD.choose_spec.1 _ b (hD.choose.apply_symm_apply _)).2
  · refine congrArg _ (funext fun b => Subtype.ext ?_)
    exact congrArg (fun g => (u (φ g) : L))
      (hD.choose_spec.2 _ b (hD.choose.apply_symm_apply _)).2

end ComplementaryLemmas

namespace HQFT

variable [DecidableEq π]

/-- The (1+1)-dimensional HQFT of a biangular π-algebra, as a carrier: an HQFT with target a
`K(π, 1)` with injections `Â(M) → A(M, t)` for all trivializations, onto the image of
`p(t₀, t) = τ(cylinder)`, intertwining `τ̂(W)` with `τ(W)`. They carry the identifications of the
HQFT to those of the construction: `Â(M ⊔ N) ≅ Â(M) ⊗ Â(N)` is the restriction of the splitting
`A(M ⊔ N) ≅ A(M) ⊗ A(N)`, and `Â(∅) = K = A(∅)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 3).
Catalogue: qt-def-passage-from-a-pseudo-tqft-to-a-genuine-tqft-by-projecting-o. -/
structure LatticeHQFT (h : IsBiangularAlgebra 𝒜) (X : Type v) [TopologicalSpace X] (x : X)
    extends HQFT.{u} X x 1 K where
  /-- The target is an Eilenberg–MacLane space `K(π, 1)`. -/
  isEilenbergMacLaneOne : IsEilenbergMacLaneOne π X
  /-- The identification `π₁(X, x)ᵐᵒᵖ ≅ π`. -/
  fundamentalGroupEquiv : (FundamentalGroup X x)ᵐᵒᵖ ≃* π
  /-- The inclusion `Â(M) → A(M, t)`. -/
  stateMap : ∀ (M : XManifold.{u} X x 1) [CWComplex (univ : Set M.M)] (t : M.Trivialization),
    space M →ₗ[K] t.latticeModule 𝒜 fundamentalGroupEquiv.toMonoidHom
  /-- The inclusion `Â(M) → A(M, t)` is injective. -/
  stateMap_injective : ∀ (M : XManifold.{u} X x 1) [CWComplex (univ : Set M.M)]
    (t : M.Trivialization), Function.Injective (stateMap M t)
  /-- `Â(M)` is the image of the cylinder amplitude `p(t₀, t₁)`. -/
  range_stateMap : ∀ (W : XSurface.{u} X x) [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    (t₀ : W.xBase₀.Trivialization) (t₁ : W.xBase₁.Trivialization) (m : ℕ)
    (P : W.FlagPresentation t₀.k m t₁.k) (g : PiSystem (univ : Set W.W) _), P.Extends g →
    (∃ M : XManifold.{u} X x 1, Nonempty (M.Cylinder W)) → LinearMap.range (stateMap _ t₁) =
      LinearMap.range (XSurface.latticeAmplitude h t₀ t₁ P fundamentalGroupEquiv.toMonoidHom g)
  /-- The inclusions intertwine `τ̂(W)` with the amplitude `τ(W)`. -/
  stateMap_τ : ∀ (W : XSurface.{u} X x) [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    (t₀ : W.xBase₀.Trivialization) (t₁ : W.xBase₁.Trivialization) (m : ℕ)
    (P : W.FlagPresentation t₀.k m t₁.k) (g : PiSystem (univ : Set W.W) _), P.Extends g →
    stateMap _ t₁ ∘ₗ τ W =
      XSurface.latticeAmplitude h t₀ t₁ P fundamentalGroupEquiv.toMonoidHom g ∘ₗ stateMap _ t₀
  /-- On an empty `M` the inclusion is `Â(∅) = K = A(∅)`: it sends `v` to `v` times the unit
  tensor of the empty family. -/
  stateMap_empty : ∀ (M : XManifold.{u} X x 1) [CWComplex (univ : Set M.M)]
    (t : M.Trivialization) (hM : IsEmpty M.M) (v : space M),
    stateMap M t v = unitIso M hM v • PiTensorProduct.tprod K fun e => hM.elim (map 1 e 0)
  /-- The inclusions carry the identification `Â(M ⊔ N) ≅ Â(M) ⊗ Â(N)` to the splitting
  `A(M ⊔ N) ≅ A(M) ⊗ A(N)`. The default proof is for theories of rank one, whose `Â(M)` is the line
  spanned by the tensor of fixed elements `u_α ∈ L_α`. -/
  stateMap_tensor : ∀ {M N P : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    [CWComplex (univ : Set N.M)] [CWComplex (univ : Set P.M)] {D : M.DisjointUnion N P}
    {tM : M.Trivialization} {tN : N.Trivialization} {tP : P.Trivialization}
    (hD : XManifold.Trivialization.IsDisjointUnion D tM tN tP),
    (ComplementaryLemmas.latticeSplit hD 𝒜 fundamentalGroupEquiv.toMonoidHom).toLinearMap ∘ₗ
        stateMap P tP =
      TensorProduct.map (stateMap M tM) (stateMap N tN) ∘ₗ (tensorIso D).toLinearMap := by
    intro _ _ _ _ _ _ _ _ _ _ hD; exact ComplementaryLemmas.latticeSplit_comp_toSpanSingleton hD _ _

/-- A (1+1)-dimensional lattice TQFT: the underlying TQFT of the lattice HQFT of a biangular
algebra graded by the trivial group, up to isomorphism (a state sum on cell decompositions).
See more: Turaev, HQFTs in dimension 2 and group algebras, §7, prose.
Catalogue: qt-def-lattice-tqft. -/
def IsLatticeTQFT {K : Type w} [CommRing K] (Z : TQFT.{u} 1 K) : Prop :=
  ∃ (L : Type w) (_ : Ring L) (_ : Algebra K L) (𝒜 : Unit → Submodule K L)
    (h : IsBiangularAlgebra 𝒜) (H : LatticeHQFT.{u} h PUnit.{1} PUnit.unit),
    Nonempty (CategoryTheory.Iso H.toHQFT Z)

end HQFT

end
