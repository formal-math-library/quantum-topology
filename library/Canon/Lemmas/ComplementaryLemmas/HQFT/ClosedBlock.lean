/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.LatticeStateSum

/-!
# The lattice map of a closed surface

The lattice state module of the empty curve is the ground ring, and the lattice map of a closed
surface multiplies by the renormalized lattice state sum.

## Main results

* `ComplementaryLemmas.latticeBlock_closed`: the block of a closed surface.
-/

open Set Topology Topology.CWComplex HQFT
open scoped TensorProduct DirectSum

universe u v

noncomputable section

namespace ComplementaryLemmas

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The decomposition of the empty curve. -/
def emptyDecomposition (M : XManifold.{u} X x 1) [IsEmpty M.M] [CWComplex (univ : Set M.M)] :
    M.OrientedCWDecomposition where
  isCWDecomposition := ⟨fun Δ => isEmptyElim (map 2 Δ 0), fun p => isEmptyElim p⟩
  k := 0
  edge := @Equiv.equivOfIsEmpty _ _ _ ⟨fun e => isEmptyElim (map 1 e 0)⟩
  positive _ := true
  isPositive e := isEmptyElim (map 1 e 0)

variable {π K L : Type*} [Group π] [Finite π] [CommRing K] [Ring L] [Algebra K L]
  {𝒜 : π → Submodule K L} {W : XSurface.{u} X x}

/-- The incoming curve of a closed surface is empty. -/
instance [IsEmpty W.base₀.M] : IsEmpty W.xBase₀.M := ‹IsEmpty W.base₀.M›

/-- The outgoing curve of a closed surface is empty. -/
instance [IsEmpty W.base₁.M] : IsEmpty W.xBase₁.M := ‹IsEmpty W.base₁.M›

variable [CWComplex (univ : Set W.W)] [IsEmpty W.base₀.M] [IsEmpty W.base₁.M]
  [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)] {m : ℕ}

omit [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)] in
/-- A closed surface has no base vertices, so an enriched system is a system. -/
theorem induced_closed
    (s : EnrichedPiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ W.baseVertices) :
    s.induced = s.system := by
  have h (v : vertices (univ : Set W.W)) : s.extension.1 v = 1 := dif_neg (by
    rintro (⟨p, -, -⟩ | ⟨p, -, -⟩) <;> exact isEmptyElim p)
  funext ε
  change s.extension.1 _ * _ * (s.extension.1 _)⁻¹ = _
  rw [h, h, one_mul, inv_one, mul_one]

/-- The amplitude of an enriched system on a closed surface multiplies by the state sum. -/
theorem enrichedAmplitude_closed (h : IsNonDegenerateAlgebra 𝒜)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) (P : W.FlagPresentation 0 m 0)
    (s₀ : W.xBase₀.CharacteristicEnrichedSystem) (s₁ : W.xBase₁.CharacteristicEnrichedSystem)
    (s : EnrichedPiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ W.baseVertices) (v₀) (v₁) :
    enrichedAmplitude (d₀ := emptyDecomposition W.xBase₀) (d₁ := emptyDecomposition W.xBase₁)
        h P φ s₀ s₁ s (PiTensorProduct.tprod K v₀) =
      XSurface.latticeStateSum9 h P φ s.system • PiTensorProduct.tprod K v₁ := by
  have : IsEmpty (cell (univ : Set W.xBase₁.M) 1) := ⟨fun e => isEmptyElim (map 1 e 0)⟩
  have h1 (v : Fin 0 → L) : PiTensorProduct.tprod K v = TensorPower.algebraMap₀ 1 :=
    (congrArg _ (Subsingleton.elim _ _)).trans TensorPower.algebraMap₀_one.symm
  have h2 (t : ⨂[K]^0 L) : t = (TensorPower.algebraMap₀ (R := K) (M := L)).symm t •
      PiTensorProduct.tprod K finZeroElim := by
    rw [h1, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
  let R : ⨂[K]^0 L →ₗ[K] (emptyDecomposition W.xBase₁).stateModule 𝒜 φ s₁.1 :=
    PiTensorProduct.map (fun _ => h.toIsGroupGradedAlgebra.decompose _) ∘ₗ
      (PiTensorProduct.reindex K (fun _ => L) (emptyDecomposition W.xBase₁).edge).toLinearMap
  have hR : R (PiTensorProduct.tprod K finZeroElim) = PiTensorProduct.tprod K v₁ :=
    (congrArg _ (PiTensorProduct.reindex_tprod _ _)).trans ((PiTensorProduct.map_tprod _ _).trans
      (congrArg _ (Subsingleton.elim _ _)))
  simp only [enrichedAmplitude, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
  refine (congrArg R (h2 _)).trans ((map_smul R _ _).trans (congrArg₂ _ ?_ hR))
  rw [induced_closed]
  exact congrArg₂ (fun g₁ t => TensorPower.algebraMap₀.symm (h.amplitude P.toFlagData _ g₁ t))
    (Subsingleton.elim _ _) (h1 _)

/-- On a closed surface the extensions of the empty systems are the characteristic systems. -/
def extensionsEquiv (P : W.FlagPresentation 0 m 0) (s₀ : W.xBase₀.CharacteristicEnrichedSystem)
    (s₁ : W.xBase₁.CharacteristicEnrichedSystem) :
    {s // XSurface.FlagPresentation.ExtendsEnriched (d₀ := emptyDecomposition W.xBase₀)
        (d₁ := emptyDecomposition W.xBase₁) P s₀ s₁ s} ≃
      {g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ //
        ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints} where
  toFun s := ⟨s.1.system, s.2.2.2.2.2.2⟩
  invFun g := ⟨⟨1, g.1⟩, ⟨finZeroElim, finZeroElim⟩, finZeroElim, finZeroElim,
    fun v => isEmptyElim (v.1.1 : W.xBase₀.M), fun v => isEmptyElim (v.1.1 : W.xBase₁.M), g.2⟩
  left_inv := by
    rintro ⟨⟨ω, g⟩, hs⟩
    refine Subtype.ext (congrArg (EnrichedPiSystem.mk · g) (funext fun v => ?_))
    obtain ⟨p, -, -⟩ | ⟨p, -, -⟩ := v.2 <;> exact isEmptyElim p
  right_inv _ := rfl

/-- **The block of a closed surface is the multiplication by the renormalized state sum.** -/
theorem latticeBlock_closed (h : IsNonDegenerateAlgebra 𝒜) (φ : (FundamentalGroup X x)ᵐᵒᵖ ≃* π)
    (P : W.FlagPresentation 0 m 0) (s₀ : W.xBase₀.CharacteristicEnrichedSystem)
    (s₁ : W.xBase₁.CharacteristicEnrichedSystem) (v₀) (v₁) :
    XSurface.latticeBlock (d₀ := emptyDecomposition W.xBase₀) (d₁ := emptyDecomposition W.xBase₁)
        h P φ.toMonoidHom s₀ s₁ (PiTensorProduct.tprod K v₀) =
      XSurface.renormalizedLatticeStateSum h P φ • PiTensorProduct.tprod K v₁ := by
  have : IsEmpty (cell (univ : Set W.xBase₀.M) 1) := ⟨fun e => isEmptyElim (map 1 e 0)⟩
  have : IsEmpty (cell (univ : Set W.xBase₁.M) 1) := ⟨fun e => isEmptyElim (map 1 e 0)⟩
  -- linear maps between the two lines are scalars
  let Φ : ((emptyDecomposition W.xBase₀).stateModule 𝒜 φ.toMonoidHom s₀.1 →ₗ[K]
      (emptyDecomposition W.xBase₁).stateModule 𝒜 φ.toMonoidHom s₁.1) ≃ₗ[K] K :=
    LinearEquiv.arrowCongr (PiTensorProduct.isEmptyEquiv _) (PiTensorProduct.isEmptyEquiv _) ≪≫ₗ
      LinearMap.ringLmapEquivSelf K K K
  have hΦ (T) (c : K) : Φ T = c ↔
      T (PiTensorProduct.tprod K v₀) = c • PiTensorProduct.tprod K v₁ := by
    have h0 : (PiTensorProduct.isEmptyEquiv (R := K) _).symm 1 = PiTensorProduct.tprod K v₀ := by
      rw [PiTensorProduct.isEmptyEquiv_symm_apply, one_smul, Subsingleton.elim v₀ isEmptyElim]
    have h1 : PiTensorProduct.isEmptyEquiv _ (c • PiTensorProduct.tprod K v₁) = c := by
      rw [map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one]
    rw [← (PiTensorProduct.isEmptyEquiv _).injective.eq_iff, h1, ← h0]
    rfl
  refine (hΦ _ _).1 ?_
  unfold XSurface.latticeBlock XSurface.renormalizedLatticeStateSum XSurface.totalLatticeStateSum
  rw [map_nsmul, Nat.card_congr (extensionsEquiv P s₀ s₁), ← finsum_subtype_eq_finsum_cond,
    ← finsum_comp_equiv (extensionsEquiv P s₀ s₁)]
  refine congrArg₂ _ ?_ ((Φ.toAddEquiv.map_finsum _).trans (finsum_congr fun s => ?_))
  · rw [show range W.incl₀ ∪ range W.incl₁ = W.basepoints by
      rw [range_eq_empty, range_eq_empty, XCobordism.basepoints,
        eq_empty_of_isEmpty W.base₀.basepoints, eq_empty_of_isEmpty W.base₁.basepoints, image_empty,
        image_empty]]
  · exact (hΦ _ _).2 (enrichedAmplitude_closed h _ P s₀ s₁ s.1 v₀ v₁)

end ComplementaryLemmas

end
