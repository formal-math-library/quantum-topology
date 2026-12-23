/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Assoc
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Elbows
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Contracting one piece of a disjoint union

An elbow pairs the space of an extended surface with that of the reverse surface; the pairings
exhaust the dual space, and a straight piece beside an elbow contracts the second piece of a
disjoint union.

## Main results

* `ShortProofs.SurgeryHQFT.capPair`: the pairing of an elbow of a given weight.
* `ShortProofs.SurgeryHQFT.span_capPair_eq_top`: the pairings exhaust the dual space.
* `ShortProofs.SurgeryHQFT.act_τ_contract`: contraction of the second piece of a union.
-/

open Set Topology AlgebraicTopology HQFT DefectTQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff TensorProduct

universe v w

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The straight piece over `M` beside an elbow over `N`. -/
abbrev contractW (M N : ExtendedXSurface X x) (n : ℤ) : WeightedXCobordism X x :=
  sumW (cylW M 0) (capW N n)

/-- The outgoing surface of a straight piece beside an elbow is that of the straight piece. -/
theorem exists_contractIso (M N : ExtendedXSurface X x) (n : ℤ) :
    ∃ j : M.Iso (contractW M N n).base₁,
      ∀ m, j.toXHomeomorph.toDiffeomorph m =
        (sumW₁ (cylW M 0) (capW N n)).toDisjointUnion.i m := by
  obtain ⟨e, he⟩ := exists_xHomeomorph_of_union_isEmpty
    (sumW₁ (cylW M 0) (capW N n)).toDisjointUnion (isEmpty_capW₁ N n)
  refine ⟨⟨e, ?_⟩, he⟩
  have : IsEmpty (emptySurface X x).toXManifold.M := isEmpty_capW₁ N n
  have := subsingleton_singularCohomology_of_subsingleton ℝ (emptySurface X x).toXManifold.M ℝ
    one_ne_zero
  refine (map_diffeomorph_eq_comap _ _).trans ?_
  refine (Submodule.comap_inf _ _ _).trans ((congrArg₂ (· ⊓ ·) (x' := M.lagrangian) (y' := ⊤) ?_
    (eq_top_iff.2 fun c _ => ?_)).trans (inf_top_eq _))
  · refine (comap_comap_map _ _ (ContinuousMap.id _) (fun m => ?_) M.lagrangian).trans
      ((congrArg (fun f => Submodule.comap f _) (singularCohomologyB.map_id ℝ ℝ 1)).trans
        (Submodule.comap_id _))
    show e.toDiffeomorph.symm ((sumW₁ (cylW M 0) (capW N n)).toDisjointUnion.i m) = m
    exact (congrArg e.toDiffeomorph.symm (he m).symm).trans (e.toDiffeomorph.symm_apply_apply m)
  · exact (congrArg (· ∈ (⊥ : Submodule ℝ _)) (Subsingleton.elim _ 0)).mpr (zero_mem _)

variable {k : Type w} [Field k] (E : ExtendedHQFT X x k)

/-- Contracting the last two factors of a regrouped tensor contracts the middle one. -/
theorem map_eq_of_assoc_eq {A B C B' : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] [AddCommGroup B'] [Module k B']
    (u : B' ≃ₗ[k] B ⊗[k] C) (ψ : B' →ₗ[k] k) (t : A ⊗[k] B') (s : A ⊗[k] B) (c : C)
    (h : TensorProduct.assoc k A B C (s ⊗ₜ c) = TensorProduct.map LinearMap.id u.toLinearMap t) :
    TensorProduct.map LinearMap.id ψ t = TensorProduct.map LinearMap.id
      (((TensorProduct.mk k B C).compr₂ (ψ ∘ₗ u.symm.toLinearMap)).flip c) s := by
  have ht : t = TensorProduct.map LinearMap.id u.symm.toLinearMap
      (TensorProduct.assoc k A B C (s ⊗ₜ c)) := by
    rw [h, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    simp
  rw [ht]
  clear h ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq =>
    simp only [TensorProduct.add_tmul, map_add, hp, hq]
  | tmul p q => simp

/-- The pairing of the spaces of an extended surface and of its reverse by an elbow of weight
`n`. -/
def capPair (N : ExtendedXSurface X x) (n : ℤ) :
    E.space (revSurface N) →ₗ[k] E.space N →ₗ[k] k :=
  ((TensorProduct.mk k (E.space N) (E.space (revSurface N))).compr₂
    ((E.unitIso (capW N n).base₁ (isEmpty_capW₁ N n)).toLinearMap ∘ₗ E.τ (capW N n) ∘ₗ
      (E.tensorIso (unionData N (revSurface N) (capUnion N.toXManifold))).symm.toLinearMap)).flip

/-- **The pairings exhaust the dual space.** -/
theorem span_capPair_eq_top (N : ExtendedXSurface X x) :
    (⨆ n : ℤ, LinearMap.range (capPair E N n)) = ⊤ := by
  have := E.finite N
  have h : (⨆ n : ℤ, LinearMap.range (capPair E N n)).dualCoannihilator = ⊥ :=
    eq_bot_iff.2 fun a ha => (Submodule.mem_bot k).2 ?_
  · refine Submodule.eq_top_of_finrank_eq ?_
    have hr := Subspace.finrank_add_finrank_dualCoannihilator_eq
      (⨆ n : ℤ, LinearMap.range (capPair E N n))
    rw [h, finrank_bot, add_zero] at hr
    rw [hr, Subspace.dual_finrank_eq]
  refine eq_zero_of_capPairing N E a fun n z => ?_
  rw [Submodule.mem_dualCoannihilator] at ha
  exact (E.unitIso (capW N n).base₁ (isEmpty_capW₁ N n)).map_eq_zero_iff.1
    (ha (capPair E N n z) (Submodule.mem_iSup_of_mem n ⟨z, rfl⟩))

/-- **A straight piece beside an elbow contracts the second piece.** -/
theorem act_τ_contract {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L) (n : ℤ)
    (D₂ : L.DisjointUnion (revSurface N) (contractW M N n).base₀)
    (h₁ : ∀ m, D₂.toDisjointUnion.i (D.toDisjointUnion.i m) =
      (sumW₀ (cylW M 0) (capW N n)).toDisjointUnion.i m)
    (h₂ : ∀ m, D₂.toDisjointUnion.i (D.toDisjointUnion.j m) =
      (sumW₀ (cylW M 0) (capW N n)).toDisjointUnion.j
        ((unionData N (revSurface N) (capUnion N.toXManifold)).toDisjointUnion.i m))
    (h₃ : ∀ m, D₂.toDisjointUnion.j m = (sumW₀ (cylW M 0) (capW N n)).toDisjointUnion.j
      ((unionData N (revSurface N) (capUnion N.toXManifold)).toDisjointUnion.j m))
    (j : M.Iso (contractW M N n).base₁)
    (hj : ∀ m, j.toXHomeomorph.toDiffeomorph m =
      (sumW₁ (cylW M 0) (capW N n)).toDisjointUnion.i m)
    (l : E.space L) (w : E.space (revSurface N)) :
    (E.act j).symm (E.τ (contractW M N n) ((E.tensorIso D₂).symm (l ⊗ₜ w))) =
      TensorProduct.rid k (E.space M)
        (TensorProduct.map LinearMap.id (capPair E N n w) (E.tensorIso D l)) := by
  have hassoc := LinearMap.congr_fun (E.tensorIso_assoc D D₂
    (unionData N (revSurface N) (capUnion N.toXManifold)) (sumW₀ (cylW M 0) (capW N n))
    h₁ h₂ h₃) ((E.tensorIso D₂).symm (l ⊗ₜ w))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul, LinearMap.id_apply] at hassoc
  have hτ := τ_sumW E (cylW M 0) (capW N n) ((E.tensorIso D₂).symm (l ⊗ₜ w))
  have hu := LinearMap.congr_fun (E.tensorIso_unit_right (sumW₁ (cylW M 0) (capW N n))
    (isEmpty_capW₁ N n) j hj) (E.τ (contractW M N n) ((E.tensorIso D₂).symm (l ⊗ₜ w)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hu
  refine hu.symm.trans ?_
  rw [hτ]
  -- both sides are linear in the first piece
  have key : ∀ t : E.space (cylW M 0).base₀ ⊗[k] E.space (capW N n).base₀,
      TensorProduct.map LinearMap.id (E.unitIso (capW N n).base₁ (isEmpty_capW₁ N n)).toLinearMap
        (TensorProduct.map (E.τ (cylW M 0)) (E.τ (capW N n)) t) =
      TensorProduct.map LinearMap.id
        ((E.unitIso (capW N n).base₁ (isEmpty_capW₁ N n)).toLinearMap ∘ₗ E.τ (capW N n)) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]; rfl
    | tmul p q => exact congrArg (· ⊗ₜ[k] _) (τ_cylW M E p)
  refine congrArg (TensorProduct.rid k (E.space M)) ((key _).trans ?_)
  exact map_eq_of_assoc_eq (E.tensorIso (unionData N (revSurface N) (capUnion N.toXManifold)))
    _ _ _ w hassoc

end ShortProofs.SurgeryHQFT

end
