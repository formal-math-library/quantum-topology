/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.Lattice.Theory
import Canon.AlgebraicTopology.HQFT.Skeleton
import Canon.Lemmas.ComplementaryLemmas.HQFT.ComponentNumber
import Canon.Lemmas.ComplementaryLemmas.HQFT.LineGraded

/-!
# The skeleton amplitudes of the group ring of an abelian group

Let a biangular algebra have elements `u α ∈ L_α` with canonical elements `u α ⊗ u α⁻¹`, on which
the vertex forms are `1` when the product of the degrees is `1`, as the elements of the group in the
group ring.  If the group is abelian, the amplitude of a skeleton presentation sends the tensor of
the `u` of the labels of the incoming split points to that of the outgoing ones.  (For an abelian
group the labels around a vertex can be multiplied in any order.)

For an algebra whose pieces are lines, like the group ring, these tensors span the modules of split
curves, so the amplitudes are isomorphisms.

## Main definitions

* `ComplementaryLemmas.SkeletonAmplitude.states`: the multiples of the tensor of generators.

## Main results

* `ComplementaryLemmas.SkeletonAmplitude.amplitude_tprod`: the amplitude on these tensors.
* `ComplementaryLemmas.SkeletonAmplitude.amplitude_comp_states`: the same for algebras of lines.
* `ComplementaryLemmas.SkeletonAmplitude.splitTensor_comp_states`: these tensors are multiplicative.
-/

open HQFT Set Topology Topology.CWComplex
open scoped TensorProduct

universe u v

noncomputable section

namespace ComplementaryLemmas.SkeletonAmplitude

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  [DecidableEq π] {X : Type v} [TopologicalSpace X] {x : X} {W : XSurface.{u} X x}
  {s₀ : W.xBase₀.Splitting} {s₁ : W.xBase₁.Splitting} {k₀ m k₁ : ℕ}

omit [DecidableEq π] in
/-- The labels around a vertex of a skeleton multiply to `1`, in any order, in an abelian group. -/
theorem prod_label (hc : ∀ a b : π, a * b = b * a) (P : W.SkeletonPresentation s₀ s₁ k₀ m k₁)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) (c : P.Cell) :
    (List.ofFn fun j => φ (P.system.toFun (P.edge (P.flag ⟨c, j⟩)))).prod = 1 := by
  obtain ⟨w, hw, hp⟩ := P.system.prod_vertex (P.vertex c) (P.vertex c).2
  have hv := P.isVertexWord c
  have hperm : List.Perm (List.ofFn fun j => P.edge (P.flag ⟨c, j⟩)) w :=
    (List.perm_ext_iff_of_nodup hv.1 hw.1).2 fun ε => (hv.2.1 ε).trans (hw.2.1 ε).symm
  let _ : CommGroup π := { (inferInstance : Group π) with mul_comm := hc }
  have h := (hperm.map fun ε => φ (P.system.toFun ε)).prod_eq
  rw [List.map_ofFn] at h
  refine h.trans ?_
  have h' := congrArg φ hp
  rwa [map_list_prod, map_one, List.map_map] at h'

/-- The skeleton amplitude on group-like elements, for an abelian group. -/
theorem amplitude_tprod (h : IsBiangularAlgebra 𝒜) (u : ∀ α, 𝒜 α)
    (hb : ∀ α, h.canonicalElement α = u α ⊗ₜ[K] u α⁻¹)
    (hu : ∀ (n : ℕ) (l : Fin n → π), (List.ofFn l).prod = 1 →
      h.toIsGroupGradedAlgebra.cyclicForm n (fun j => (u (l j) : L)) = 1)
    (hc : ∀ a b : π, a * b = b * a) (P : W.SkeletonPresentation s₀ s₁ k₀ m k₁)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) :
    P.amplitude h φ (PiTensorProduct.tprod K fun p : s₀.SplitPoint => u (φ (s₀.label p.1 p.2))) =
      PiTensorProduct.tprod K fun p : s₁.SplitPoint => u (φ (s₁.label p.1 p.2)) := by
  have hout : ∀ i, P.system.toFun (P.edge (.inr (.inr i))) =
      (s₁.label (P.point₁ i).1 (P.point₁ i).2)⁻¹ := fun i => by
    have hr := P.extends_splitting.2.2 (P.point₁ i) (P.edge (.inr (.inr i))).rev (by
      rw [OrientedEdge.tgt, show (P.edge (.inr (.inr i))).rev.rev = P.edge (.inr (.inr i)) from
        Prod.ext rfl (Bool.not_not _)]
      exact P.src_outgoing i)
    rw [P.system.map_rev] at hr
    rw [← hr, inv_inv]
  have hs : ∀ s, LatticeAmplitude.slotValue (fun α => (u α : L)) (fun α => (u α⁻¹ : L))
      (fun i => (u (φ (s₀.label (P.point₀ i).1 (P.point₀ i).2)) : L))
      (fun e => φ (P.system.toFun (P.edge (.inr (.inl (e, 0))))))
      (fun i => φ (s₁.label (P.point₁ i).1 (P.point₁ i).2)) s =
        (u (φ (P.system.toFun (P.edge s))) : L) := by
    rintro (i | ⟨e, i⟩ | i)
    · exact congrArg (fun a => (u (φ a) : L))
        (P.extends_splitting.2.1 _ _ (P.src_incoming i)).symm
    · fin_cases i
      · rfl
      · have he : P.system.toFun (P.edge (.inr (.inl (e, 1)))) =
            (P.system.toFun (P.edge (.inr (.inl (e, 0)))))⁻¹ := by
          rw [P.rev_edge]
          exact P.system.map_rev _
        exact congrArg (fun a => (u a : L)) ((congrArg φ he).trans (map_inv φ _)).symm
    · exact congrArg (fun a => (u a : L)) ((congrArg φ (hout i)).trans (map_inv φ _)).symm
  have key := LatticeAmplitude.amplitude_tprod h (fun α => (u α).2) (fun α => (u α⁻¹).2) hb
    P.toFlagData (fun e => φ (P.system.toFun (P.edge (.inr (.inl (e, 0))))))
    (fun i => φ (s₁.label (P.point₁ i).1 (P.point₁ i).2))
    fun i => (u (φ (s₀.label (P.point₀ i).1 (P.point₀ i).2)) : L)
  simp only [hs] at key
  rw [Finset.prod_eq_one fun c _ => hu _ _ (prod_label hc P φ c), one_smul] at key
  simp only [XSurface.SkeletonPresentation.amplitude, LinearMap.comp_apply,
    PiTensorProduct.map_tprod, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod,
    Submodule.coe_subtype, Equiv.symm_symm, key]
  refine congrArg _ (funext fun p => ?_)
  rw [Equiv.apply_symm_apply]
  exact LatticeAmplitude.proj_coe _ (u (φ (s₁.label p.1 p.2)))

section Line

variable {M : XManifold.{u} X x 1} (e : ∀ α, 𝒜 α ≃ₗ[K] K) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)

/-- The multiples of the tensor of the generators at the split points of a curve. -/
def states (s : M.Splitting) : K →ₗ[K] s.splitModule 𝒜 φ :=
  LinearMap.toSpanSingleton K _
    (PiTensorProduct.tprod K fun p : s.SplitPoint => (e (φ (s.label p.1 p.2))).symm 1)

omit [DecidableEq π] in
/-- Every tensor over the split points of a curve is a multiple of the tensor of the generators. -/
theorem bijective_states (s : M.Splitting) : Function.Bijective (states e φ s) := by
  have := (finite_basepoints M).to_subtype
  have := Fintype.ofFinite s.SplitPoint
  exact LineGraded.IsUnitGraded.bijective_toSpanSingleton e
    fun p : s.SplitPoint => φ (s.label p.1 p.2)

omit [DecidableEq π] in
/-- If the split points of a third curve are those of two curves, with the same elements, its tensor
of generators is the product of those of the two curves. -/
theorem splitTensor_comp_states {N P : XManifold.{u} X x 1} {sM : M.Splitting} {sN : N.Splitting}
    {sP : P.Splitting} (f : sP.SplitPoint ≃ sM.SplitPoint ⊕ sN.SplitPoint)
    (hM : ∀ p, sP.label (f.symm (.inl p)).1 (f.symm (.inl p)).2 = sM.label p.1 p.2)
    (hN : ∀ p, sP.label (f.symm (.inr p)).1 (f.symm (.inr p)).2 = sN.label p.1 p.2) :
    (splitTensor f (S := fun p => 𝒜 (φ (sP.label p.1 p.2)))
        (fun p => congrArg (fun g => 𝒜 (φ g)) (hM p))
        fun p => congrArg (fun g => 𝒜 (φ g)) (hN p)).toLinearMap ∘ₗ states e φ sP =
      TensorProduct.map (states e φ sM) (states e φ sN) ∘ₗ
        (TensorProduct.lid K K).symm.toLinearMap := by
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, states, LinearMap.toSpanSingleton_apply, one_smul,
    LinearEquiv.coe_coe, TensorProduct.lid_symm_apply, TensorProduct.map_tmul]
  refine (splitTensor_tprod _ _ _ _).trans (congrArg₂ _ ?_ ?_)
  · exact congrArg _ (funext fun p => Subtype.ext
      (congrArg (fun g => ((e (φ g)).symm 1 : L)) (hM p)))
  · exact congrArg _ (funext fun p => Subtype.ext
      (congrArg (fun g => ((e (φ g)).symm 1 : L)) (hN p)))

variable {e}

/-- The skeleton amplitudes carry the tensors of generators to each other. -/
theorem amplitude_comp_states (h : LineGraded.IsUnitGraded e) (hc : ∀ a b : π, a * b = b * a)
    (P : W.SkeletonPresentation s₀ s₁ k₀ m k₁) :
    P.amplitude h.isBiangularAlgebra φ ∘ₗ states e φ s₀ = states e φ s₁ := by
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, states, LinearMap.toSpanSingleton_apply, one_smul]
  exact amplitude_tprod h.isBiangularAlgebra (fun α => (e α).symm 1) h.canonicalElement h.cyclicForm
    hc P φ

/-- The skeleton amplitudes are onto. -/
theorem range_amplitude (h : LineGraded.IsUnitGraded e) (hc : ∀ a b : π, a * b = b * a)
    (P : W.SkeletonPresentation s₀ s₁ k₀ m k₁) :
    LinearMap.range (P.amplitude h.isBiangularAlgebra φ) = ⊤ := by
  refine LinearMap.range_eq_top.2 (Function.Surjective.of_comp (g := states e φ s₀) ?_)
  rw [← LinearMap.coe_comp, amplitude_comp_states φ h hc P]
  exact (bijective_states e φ s₁).surjective

end Line

end ComplementaryLemmas.SkeletonAmplitude

end
