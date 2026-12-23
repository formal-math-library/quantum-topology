/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.LatticeState.Split

/-!
# The splitting of the lattice state module of a disjoint union

An enriched system on a disjoint union is determined by its restrictions to the two parts.  So the
splitting of the lattice state module does not depend on the choices in its construction: it sends a
tensor of elements over the edges of the union, in the summand of a system, to the product of the
tensors over the edges of the two parts, in the summands of the restrictions.

## Main results

* `ComplementaryLemmas.latticeStateSplit_lof_tprod`: the value of the splitting on a pure tensor.
-/

open Set Topology Topology.CWComplex HQFT
open scoped TensorProduct DirectSum

universe u v

noncomputable section

namespace ComplementaryLemmas

/-- A direct sum over pairs, sorted into a tensor product of two direct sums: the value on an
element of one summand. -/
theorem directSum_split {K ι ι₁ ι₂ : Type*} [CommRing K] [DecidableEq ι] [DecidableEq ι₁]
    [DecidableEq ι₂] {A : ι → Type*} {B₁ : ι₁ → Type*} {B₂ : ι₂ → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, Module K (A i)] [∀ i, AddCommGroup (B₁ i)] [∀ i, Module K (B₁ i)]
    [∀ i, AddCommGroup (B₂ i)] [∀ i, Module K (B₂ i)] (σ : ι ≃ ι₁ × ι₂)
    (f : ∀ p, A (σ.symm p) ≃ₗ[K] B₁ p.1 ⊗[K] B₂ p.2) {p : ι₁ × ι₂} {a : A (σ.symm p)} {b₁ : B₁ p.1}
    {b₂ : B₂ p.2} (h : f p a = b₁ ⊗ₜ b₂) :
    (DirectSum.lequivCongrLeft K σ ≪≫ₗ DFinsupp.mapRange.linearEquiv f ≪≫ₗ
      (TensorProduct.directSum K K B₁ B₂).symm) (DirectSum.lof K ι A (σ.symm p) a) =
        DirectSum.lof K ι₁ B₁ p.1 b₁ ⊗ₜ DirectSum.lof K ι₂ B₂ p.2 b₂ := by
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    ← (LinearEquiv.symm_apply_eq _).1 (DirectSum.lequivCongrLeft_symm_lof (R := K) (M := A)
      (h := σ) (k := p) (x := a)), LinearEquiv.symm_apply_eq, TensorProduct.directSum_lof_tmul_lof,
    ← h]
  exact DFinsupp.mapRange_single (hf := fun i => map_zero (f i))

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  {X : Type v} [TopologicalSpace X] {x : X} {M N P : XManifold.{u} X x 1}
  [CWComplex (univ : Set M.M)] [CWComplex (univ : Set N.M)] [CWComplex (univ : Set P.M)]
  {D : M.DisjointUnion N P} {dM : M.OrientedCWDecomposition} {dN : N.OrientedCWDecomposition}
  {dP : P.OrientedCWDecomposition}

omit [CWComplex (univ : Set N.M)] in
/-- An enriched system is determined by the values of `ω` and of `ωg` on the canonically oriented
edges. -/
theorem enrichedPiSystem_ext {s t : M.CharacteristicEnrichedSystem} (hω : s.1.ω = t.1.ω)
    (h : ∀ b, s.1.induced (b, dM.positive b) = t.1.induced (b, dM.positive b)) : s = t := by
  obtain ⟨⟨ω, g⟩, hs⟩ := s
  obtain ⟨⟨ω', g'⟩, ht⟩ := t
  obtain rfl : ω = ω' := hω
  have hg (b) : g (b, dM.positive b) = g' (b, dM.positive b) :=
    mul_left_cancel (mul_right_cancel (h b))
  refine Subtype.ext (congrArg (EnrichedPiSystem.mk ω) (PiSystem.ext ?_))
  rintro ⟨b, c⟩
  by_cases hc : c = dM.positive b
  · exact hc ▸ hg b
  · rw [Bool.eq_not.2 hc]
    exact (g.map_rev (b, _)).trans ((congrArg _ (hg b)).trans (g'.map_rev (b, _)).symm)

open scoped Classical in
/-- **The splitting `A(M ⊔ N) ≅ A(M) ⊗ A(N)` restricts the enriched systems and sorts the factors.**
If `sM` and `sN` are the restrictions of `s` to `M` and `N`, it sends the tensor of elements `v_a`
over the edges of `M ⊔ N`, in the summand of `s`, to the product of the tensors of the same elements
over the edges of `M` and of `N`, in the summands of `sM` and `sN`. -/
theorem latticeStateSplit_lof_tprod (hD : IsDisjointUnionDecomposition D dM dN dP)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) (s : P.CharacteristicEnrichedSystem)
    (sM : M.CharacteristicEnrichedSystem) (sN : N.CharacteristicEnrichedSystem)
    (v : ∀ a, 𝒜 (φ (s.1.induced (a, dP.positive a))))
    (vM : ∀ b, 𝒜 (φ (sM.1.induced (b, dM.positive b))))
    (vN : ∀ b, 𝒜 (φ (sN.1.induced (b, dN.positive b))))
    (hM : ∀ a b, IsEdgeImage D.i (a, dP.positive a) (b, dM.positive b) →
      s.1.induced (a, dP.positive a) = sM.1.induced (b, dM.positive b) ∧ (vM b : L) = v a)
    (hN : ∀ a b, IsEdgeImage D.j (a, dP.positive a) (b, dN.positive b) →
      s.1.induced (a, dP.positive a) = sN.1.induced (b, dN.positive b) ∧ (vN b : L) = v a)
    (hωM : ∀ (b : M.baseVertices) (a : P.baseVertices), (a.1.1 : P.M) = D.i b.1.1 →
      s.1.ω a = sM.1.ω b)
    (hωN : ∀ (b : N.baseVertices) (a : P.baseVertices), (a.1.1 : P.M) = D.j b.1.1 →
      s.1.ω a = sN.1.ω b) :
    latticeStateSplit hD 𝒜 φ (DirectSum.lof K _ _ s (PiTensorProduct.tprod K v)) =
      DirectSum.lof K _ (fun s : M.CharacteristicEnrichedSystem => dM.stateModule 𝒜 φ s.1) sM
          (PiTensorProduct.tprod K vM) ⊗ₜ
        DirectSum.lof K _ (fun s : N.CharacteristicEnrichedSystem => dN.stateModule 𝒜 φ s.1) sN
          (PiTensorProduct.tprod K vN) := by
  have hs : hD.choose_spec.choose s = (sM, sN) := by
    refine Prod.ext (enrichedPiSystem_ext (dM := dM) (funext fun b => ?_) fun b => ?_)
      (enrichedPiSystem_ext (dM := dN) (funext fun b => ?_) fun b => ?_)
    · have ha : D.i b.1.1 ∈ P.basepoints := D.basepoints ▸ .inl ⟨_, b.2, rfl⟩
      let a : P.baseVertices := ⟨⟨_, dP.isCWDecomposition.basepoints_subset ha⟩, ha⟩
      exact (hD.choose_spec.choose_spec.2.2.1 b a rfl s).symm.trans (hωM b a rfl)
    · have h := hD.choose_spec.choose_spec.1 b
      exact (h.2 s).symm.trans (hM _ b h.1).1
    · have ha : D.j b.1.1 ∈ P.basepoints := D.basepoints ▸ .inr ⟨_, b.2, rfl⟩
      let a : P.baseVertices := ⟨⟨_, dP.isCWDecomposition.basepoints_subset ha⟩, ha⟩
      exact (hD.choose_spec.choose_spec.2.2.2 b a rfl s).symm.trans (hωN b a rfl)
    · have h := hD.choose_spec.choose_spec.2.1 b
      exact (h.2 s).symm.trans (hN _ b h.1).1
  obtain rfl : s = hD.choose_spec.choose.symm (sM, sN) := (Equiv.eq_symm_apply _).2 hs
  rw [latticeStateSplit]
  refine directSum_split (A := fun s : P.CharacteristicEnrichedSystem => dP.stateModule 𝒜 φ s.1)
    (B₁ := fun s : M.CharacteristicEnrichedSystem => dM.stateModule 𝒜 φ s.1)
    (B₂ := fun s : N.CharacteristicEnrichedSystem => dN.stateModule 𝒜 φ s.1)
    hD.choose_spec.choose _ (p := (sM, sN)) ((splitTensor_tprod _ _ _ _).trans
      (congrArg₂ _ (congrArg _ (funext fun b => Subtype.ext ?_))
        (congrArg _ (funext fun b => Subtype.ext ?_))))
  · exact (hM _ b (hD.choose_spec.choose_spec.1 b).1).2.symm
  · exact (hN _ b (hD.choose_spec.choose_spec.2.1 b).1).2.symm

end ComplementaryLemmas

end
