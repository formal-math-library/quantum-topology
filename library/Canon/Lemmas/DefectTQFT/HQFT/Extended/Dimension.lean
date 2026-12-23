/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.HQFT.Extended.VectorSystem

/-!
# The dimension of a space of a theory with gluing anomaly

The two elbows over an extended surface glue to a closed manifold, whose number is the dimension of
the space of the surface.  So the numbers of closed manifolds determine the dimensions if the field
has characteristic zero.

## Main results

* `ShortProofs.SurgeryHQFT.exists_natCast_finrank_eq`: the dimension as a number of elbows.
* `ShortProofs.SurgeryHQFT.IsVectorSystem.span_eq_top`: if one of two corresponding families of
  vectors spans, so does the other one.
-/

open Set HQFT DefectTQFT FieldTheoryResults.HQFTUnique
open scoped TensorProduct

universe u v w

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v} [TopologicalSpace X] {x : X} (M : ExtendedXSurface X x)

/-- **The dimension of the space of an extended surface is the number of a closed manifold**, which
is glued from the two elbows over the surface. -/
theorem exists_natCast_finrank_eq : ∃ (ν : ℤ) (e : (cupW M ν).base₁.Iso (capW M 0).base₀),
    ∀ {k : Type w} [Field k] (E : ExtendedHQFT X x k),
      (Module.finrank k (E.space M) : k) = E.unitIso _ (isEmpty_capW₁ M 0) (E.τ (capW M 0)
        (E.act e (E.τ (cupW M ν) ((E.unitIso _ (isEmpty_cupW₀ M ν)).symm 1)))) := by
  obtain ⟨ν, h⟩ := exists_weight_lid_eq M 0
  let D := unionData (revSurface M) M (cupUnion M.toXManifold)
  let D' := unionData M (revSurface M) (capUnion M.toXManifold)
  let Ds : M.DisjointUnion (revSurface M) (cupW M ν).base₁ :=
    ⟨D.toDisjointUnion.symm, D.lagrangian_eq.trans (inf_comm _ _)⟩
  obtain ⟨e, hi, hj⟩ := exists_iso_of_unions Ds D' (isoRefl M) (isoRefl _)
  refine ⟨ν, e, fun {k} _ E => ?_⟩
  have := E.finite M
  let y := E.τ (cupW M ν) ((E.unitIso _ (isEmpty_cupW₀ M ν)).symm 1)
  let f : E.space M ⊗[k] E.space (revSurface M) →ₗ[k] k :=
    (E.unitIso _ (isEmpty_capW₁ M 0)).toLinearMap ∘ₗ E.τ (capW M 0) ∘ₗ
      (E.tensorIso D').symm.toLinearMap
  let β : E.space (revSurface M) →ₗ[k] Module.Dual k (E.space M) :=
    ((TensorProduct.mk k (E.space M) (E.space (revSurface M))).compr₂ f).flip
  have hid : dualTensorHom k (E.space M) (E.space M)
      (TensorProduct.map β LinearMap.id (E.tensorIso D y)) = LinearMap.id :=
    LinearMap.ext fun a => by
      refine Eq.trans ?_ (h E a)
      have key : (LinearMap.applyₗ a ∘ₗ dualTensorHom k (E.space M) (E.space M)) ∘ₗ
          TensorProduct.map β LinearMap.id = (TensorProduct.lid k (E.space M)).toLinearMap ∘ₗ
            TensorProduct.map (f ∘ₗ TensorProduct.mk k _ _ a) LinearMap.id :=
        TensorProduct.ext' fun z m => rfl
      exact LinearMap.congr_fun key _
  have hswap : E.tensorIso D' (E.act e y) =
      TensorProduct.comm k (E.space (revSurface M)) (E.space M) (E.tensorIso D y) := by
    refine (LinearMap.congr_fun (E.tensorIso_natural Ds D' (isoRefl M) (isoRefl _) e hi hj)
      y).trans ?_
    have hs := LinearMap.congr_fun (E.tensorIso_swap D Ds (fun _ => rfl) fun _ => rfl) y
    have hr : ∀ N : ExtendedXSurface X x, (E.act (isoRefl N)).toLinearMap = LinearMap.id :=
      fun N => LinearMap.ext fun a => act_eq_refl E (isoRefl N) (fun _ => rfl) a
    rw [hr, hr, TensorProduct.map_id]
    exact hs
  rw [← LinearMap.trace_id, ← hid, LinearMap.trace_eq_contract_apply]
  have key : contractLeft k (E.space M) ∘ₗ TensorProduct.map β LinearMap.id =
      f ∘ₗ (TensorProduct.comm k (E.space (revSurface M)) (E.space M)).toLinearMap :=
    TensorProduct.ext' fun z m => rfl
  refine (LinearMap.congr_fun key _).trans ((congrArg f hswap.symm).trans ?_)
  exact congrArg (fun b => E.unitIso _ (isEmpty_capW₁ M 0) (E.τ (capW M 0) b))
    ((E.tensorIso D').symm_apply_apply _)

namespace IsVectorSystem

variable {M} {k : Type w} [Field k] {E E' : ExtendedHQFT X x k} {I : Type u}
  {s : I → ExtendedXSurface X x} {a : ∀ i, E.space (s i)} {b : ∀ i, E'.space (s i)}
  (h : IsVectorSystem s a b)
  (hspan : ∀ M, Submodule.span k {y | ∃ (i : I) (e : (s i).Iso M), y = E'.act e (b i)} = ⊤)
include h hspan

/-- The units of the spaces of an empty surface are a pair. -/
theorem unit_mem {N : ExtendedXSurface X x} (hN : IsEmpty N.toXManifold.M) :
    ((E.unitIso N hN).symm 1, (E'.unitIso N hN).symm 1) ∈ systemPairs s a b N := by
  obtain ⟨i, e, hi⟩ : ∃ (i : I) (e : (s i).Iso N), E'.act e (b i) ≠ 0 := by
    by_contra! H
    have h0 : Submodule.span k {y | ∃ (i : I) (e : (s i).Iso N), y = E'.act e (b i)} ≤ ⊥ :=
      Submodule.span_le.2 fun y ⟨i, e, hy⟩ => hy.trans (H i e)
    have h1 := h0 ((hspan N).ge (Submodule.mem_top (x := (E'.unitIso N hN).symm 1)))
    exact one_ne_zero ((E'.unitIso N hN).symm.map_eq_zero_iff.1 h1)
  have hr := h.unitIso_eq hN (mk_mem_systemPairs (a := a) (b := b) i e)
  have hr0 : E'.unitIso N hN (E'.act e (b i)) ≠ 0 := fun H =>
    hi ((LinearEquiv.map_eq_zero_iff _).1 H)
  convert (systemPairs s a b N).smul_mem (E'.unitIso N hN (E'.act e (b i)))⁻¹
    (mk_mem_systemPairs (a := a) (b := b) i e) using 1
  refine Prod.ext ((E.unitIso N hN).symm_apply_eq.2 ?_) ((E'.unitIso N hN).symm_apply_eq.2 ?_)
  · exact ((map_smul _ _ _).trans (by rw [hr, smul_eq_mul, inv_mul_cancel₀ hr0])).symm
  · exact ((map_smul _ _ _).trans (by rw [smul_eq_mul, inv_mul_cancel₀ hr0])).symm

/-- **If one of two corresponding families of vectors spans, the other one does**, in characteristic
zero. -/
theorem span_eq_top [CharZero k] (M : ExtendedXSurface X x) :
    Submodule.span k {y | ∃ (i : I) (e : (s i).Iso M), y = E.act e (a i)} = ⊤ := by
  have := E.finite M
  have := E'.finite M
  obtain ⟨ν, e, hdim⟩ := exists_natCast_finrank_eq M
  have hrank : Module.finrank k (E.space M) = Module.finrank k (E'.space M) := by
    refine Nat.cast_injective (R := k) ((hdim E).trans (Eq.trans ?_ (hdim E').symm))
    exact h.unitIso_eq _ (h.τ_mem _ (act_mem_systemPairs e (h.τ_mem _
      (h.unit_mem hspan (isEmpty_cupW₀ M ν)))))
  have hsnd : (systemPairs s a b M).map (LinearMap.snd k _ _) = ⊤ := by
    refine eq_top_iff.2 ((hspan M).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨i, e, rfl⟩
    exact ⟨_, mk_mem_systemPairs i e, rfl⟩
  have hfst : (systemPairs s a b M).map (LinearMap.fst k _ _) =
      Submodule.span k {y | ∃ (i : I) (e : (s i).Iso M), y = E.act e (a i)} := by
    rw [systemPairs, Submodule.map_span]
    congr 1
    ext y
    exact ⟨fun ⟨_, ⟨i, e, rfl⟩, hy⟩ => ⟨i, e, hy.symm⟩, fun ⟨i, e, hy⟩ => ⟨_, ⟨i, e, rfl⟩, hy.symm⟩⟩
  have hinj : Function.Injective ((LinearMap.fst k (E.space M) (E'.space M)).domRestrict
      (systemPairs s a b M)) := fun p q hpq => by
    have hz : (0, p.1.2 - q.1.2) ∈ systemPairs s a b M :=
      (Prod.ext (sub_eq_zero.2 hpq) rfl : p.1 - q.1 = (0, p.1.2 - q.1.2)) ▸
        (systemPairs s a b M).sub_mem p.2 q.2
    exact Subtype.ext (Prod.ext hpq (sub_eq_zero.1 (h.snd_eq_zero hspan hz)))
  have hle := Submodule.finrank_map_le (LinearMap.snd k (E.space M) (E'.space M))
    (systemPairs s a b M)
  rw [hsnd, finrank_top, ← LinearMap.finrank_range_of_inj hinj, LinearMap.range_domRestrict,
    hfst] at hle
  exact Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm (hrank.le.trans hle))

end IsVectorSystem

end ShortProofs.SurgeryHQFT
