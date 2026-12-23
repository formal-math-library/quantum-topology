/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.Lattice
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower

/-!
# The lattice amplitudes of a group ring

If every canonical element of a biangular algebra is a pure tensor, the amplitude of a flag
presentation sends pure tensors to multiples of pure tensors, and the factor is the product of the
values of the face forms.  In a group ring `K[π]` the canonical elements are `α ⊗ α⁻¹`, and by the
boundary relation of a system every face form has the value `1`: the lattice amplitude of an
X-surface sends the tensor of the holonomies of its incoming edges to that of its outgoing edges.
This is stated for elements `u α` with the same two properties in any biangular algebra.
-/

open scoped Manifold TensorProduct DirectSum
open Set Topology Topology.CWComplex HQFT

universe u v

noncomputable section

namespace ComplementaryLemmas.LatticeAmplitude

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  [DecidableEq π]

/-- A homogeneous pure tensor in the graded ring of tensor powers is a product of vectors. -/
theorem of_tprod {M : Type*} [AddCommGroup M] [Module K M] {n : ℕ} (a : Fin n → M) :
    DirectSum.of (fun n => ⨂[K]^n M) n (PiTensorProduct.tprod K a) =
      TensorAlgebra.toDirectSum ((List.ofFn a).map (TensorAlgebra.ι K)).prod := by
  rw [← TensorAlgebra.toDirectSum_tensorPower_tprod, TensorAlgebra.tprod_apply, List.map_ofFn]
  rfl

/-- A product of homogeneous pure tensors of degree `2` is a pure tensor. -/
theorem prod_of_tprod_pair {M : Type*} [AddCommGroup M] [Module K M] {m : ℕ}
    (a : Fin m × Fin 2 → M) :
    (List.ofFn fun e => DirectSum.of (fun n => ⨂[K]^n M) 2
      (PiTensorProduct.tprod K fun i => a (e, i))).prod =
    DirectSum.of (fun n => ⨂[K]^n M) (m * 2)
      (PiTensorProduct.tprod K fun k => a (finProdFinEquiv.symm k)) := by
  simp only [of_tprod]
  have hl : List.ofFn (fun k : Fin (m * 2) => a (finProdFinEquiv.symm k)) =
      (List.ofFn fun e => List.ofFn fun i => a (e, i)).flatten := by
    rw [List.ofFn_mul]
    refine congrArg _ (congrArg _ (funext fun e => congrArg _ (funext fun i => congrArg a ?_)))
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp [mul_comm, add_comm])
  rw [hl, List.map_flatten, List.prod_flatten, map_list_prod, List.map_map, List.map_map,
    List.map_ofFn]
  rfl

/-- The values on the slots of flag data when the canonical elements are `p α ⊗ q α`: `v` on the
incoming slots, `p` and `q` on the two slots of an interior edge and `q` on an outgoing slot. -/
def slotValue {k₀ m k₁ : ℕ} (p q : π → L) (v : Fin k₀ → L) (g : Fin m → π) (g₁ : Fin k₁ → π) :
    Fin k₀ ⊕ (Fin m × Fin 2) ⊕ Fin k₁ → L :=
  Sum.elim v (Sum.elim (fun e => if e.2 = 0 then p (g e.1) else q (g e.1)) fun i => q (g₁ i))

/-- If the canonical elements of a biangular algebra are the pure tensors `p α ⊗ q α`, the amplitude
of flag data on a pure tensor is the product of the values of the face forms times the tensor of the
`p α` of the outgoing edges. -/
theorem amplitude_tprod (h : IsBiangularAlgebra 𝒜) {p q : π → L} (hp : ∀ α, p α ∈ 𝒜 α)
    (hq : ∀ α, q α ∈ 𝒜 α⁻¹)
    (hb : ∀ α, h.canonicalElement α = (⟨p α, hp α⟩ : 𝒜 α) ⊗ₜ[K] (⟨q α, hq α⟩ : 𝒜 α⁻¹))
    {k₀ m k₁ : ℕ} (d : FlagData k₀ m k₁) (g : Fin m → π) (g₁ : Fin k₁ → π) (v : Fin k₀ → L) :
    h.amplitude d g g₁ (PiTensorProduct.tprod K v) =
      (∏ c, h.toIsGroupGradedAlgebra.cyclicForm (d.sides c) fun j =>
        slotValue p q v g g₁ (d.flag ⟨c, j⟩)) • PiTensorProduct.tprod K fun i => p (g₁ i) := by
  have happ : ∀ a b : L, Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) =
      fun i => if i = 0 then a else b := fun a b => by
    funext i
    fin_cases i <;> rfl
  simp only [IsBiangularAlgebra.amplitude, LinearMap.comp_apply, hb,
    TensorProduct.map_tmul, Submodule.coe_subtype, LinearEquiv.coe_coe,
    PiTensorProduct.subsingletonEquiv_symm_apply', ← TensorPower.gMul_def,
    TensorPower.tprod_mul_tprod, LinearMap.mulRight_apply, DirectSum.lof_eq_of, happ]
  rw [prod_of_tprod_pair (fun e => if e.2 = 0 then p (g e.1) else q (g e.1)),
    prod_of_tprod_pair (fun e => if e.2 = 0 then p (g₁ e.1) else q (g₁ e.1))]
  simp only [DirectSum.of_mul_of, TensorPower.tprod_mul_tprod]
  rw [← DirectSum.lof_eq_of K, DirectSum.component.lof_self, PiTensorProduct.lift.tprod]
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
  congr 1
  · rw [MultilinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
    refine Finset.prod_congr rfl fun c _ => congrArg _ (funext fun j => ?_)
    rw [Sigma.curry]
    rcases d.flag ⟨c, j⟩ with i | ⟨e, i⟩ | i
    · simp [slotValue]
    · simp [slotValue, -finProdFinEquiv_symm_apply]
    · simp [slotValue, -finProdFinEquiv_symm_apply, finTwoEquiv]
  · refine congrArg _ (funext fun i => ?_)
    simp [-finProdFinEquiv_symm_apply, finTwoEquiv]

/-- The projection of a graded algebra to a piece is the identity on the piece. -/
theorem proj_coe (h : IsGroupGradedAlgebra 𝒜) {α : π} (a : 𝒜 α) : h.proj α (a : L) = a := by
  have ha : (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒜)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.independent
        h.iSup_eq_top)).symm (a : L) = DirectSum.lof K π (fun β => 𝒜 β) α a :=
    (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of (A := 𝒜) α a).symm
  exact (congrArg (DirectSum.component K π (fun β => 𝒜 β) α) ha).trans (by
    rw [DirectSum.component.lof_self])

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- **The lattice amplitude on group-like elements.** Let `u α ∈ L_α` be elements with canonical
elements `u α ⊗ u α⁻¹` on which the face forms have the value `1` when the product of the degrees
is `1` (as the elements of `π` in the group ring `K[π]`). Then the amplitude of an X-surface sends
the tensor of the `u` of the holonomies of the incoming edges to that of the outgoing edges. -/
theorem latticeAmplitude_tprod (h : IsBiangularAlgebra 𝒜) (u : ∀ α, 𝒜 α)
    (hb : ∀ α, h.canonicalElement α = u α ⊗ₜ[K] u α⁻¹)
    (hu : ∀ (n : ℕ) (l : Fin n → π), (List.ofFn l).prod = 1 →
      h.toIsGroupGradedAlgebra.cyclicForm n (fun j => (u (l j) : L)) = 1)
    {W : XSurface.{u} X x} [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    (t₀ : W.xBase₀.Trivialization) (t₁ : W.xBase₁.Trivialization) {m : ℕ}
    {P : W.FlagPresentation t₀.k m t₁.k} (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    {g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ} (hg : P.Extends g) :
    XSurface.latticeAmplitude h t₀ t₁ P φ g
        (PiTensorProduct.tprod K fun e => u (φ (t₀.system (e, t₀.positive e)))) =
      PiTensorProduct.tprod K fun e => u (φ (t₁.system (e, t₁.positive e))) := by
  have hs : ∀ s, slotValue (fun α => (u α : L)) (fun α => (u α⁻¹ : L))
      (fun i => (u (φ (t₀.system (t₀.edge i, t₀.positive (t₀.edge i)))) : L))
      (fun e => φ (g (P.edge (.inr (.inl (e, 0))))))
      (fun i => φ (t₁.system (t₁.edge i, t₁.positive (t₁.edge i)))) s =
        (u (φ (g (P.edge s))) : L) := by
    rintro (i | ⟨e, i⟩ | i)
    · exact congrArg (fun a => (u (φ a) : L)) (hg.1 i).2.symm
    · fin_cases i
      · rfl
      · have he : g (P.edge (.inr (.inl (e, 1)))) = (g (P.edge (.inr (.inl (e, 0)))))⁻¹ := by
          rw [P.rev_edge]
          exact g.map_rev _
        exact congrArg (fun a => (u a : L)) ((congrArg φ he).trans (map_inv φ _)).symm
    · exact congrArg (fun a => (u a : L)) ((congrArg φ (hg.2.1 i).2).trans (map_inv φ _)).symm
  have key := amplitude_tprod h (fun α => (u α).2) (fun α => (u α⁻¹).2) hb P.toFlagData
    (fun e => φ (g (P.edge (.inr (.inl (e, 0))))))
    (fun i => φ (t₁.system (t₁.edge i, t₁.positive (t₁.edge i))))
    fun i => (u (φ (t₀.system (t₀.edge i, t₀.positive (t₀.edge i)))) : L)
  simp only [hs] at key
  have hc : ∀ c : P.Cell, (List.ofFn fun j => φ (g (P.edge (P.flag ⟨c, j⟩)))).prod = 1 := by
    intro c
    obtain ⟨σ, -, -, p, E, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := P.isOrientedBoundaryWord c
    have h := congrArg φ (g.prod_boundary _ _ ⟨σ, p, E, h₁, h₂, h₃, h₄, h₅, h₆⟩)
    rw [map_list_prod, map_one, List.map_ofFn, List.map_ofFn] at h
    exact h
  rw [Finset.prod_eq_one fun c _ => hu _ _ (hc c), one_smul] at key
  simp only [XSurface.latticeAmplitude, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod, Submodule.coe_subtype, Equiv.symm_symm, key]
  refine congrArg _ (funext fun e => ?_)
  rw [Equiv.apply_symm_apply]
  exact proj_coe _ (u (φ (t₁.system (e, t₁.positive e))))

end ComplementaryLemmas.LatticeAmplitude

end
