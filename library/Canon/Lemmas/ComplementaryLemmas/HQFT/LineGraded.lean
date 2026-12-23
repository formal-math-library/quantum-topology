/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.HQFT.GroupRingAmplitude
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.RingTheory.PiTensorProduct

/-!
# Graded algebras whose pieces are lines

Let the pieces of an algebra graded by a group be free of rank one, with generators that multiply
like the elements of the group, as in the group ring.  Then the algebra is biangular, its canonical
elements are the tensors of generators of inverse degrees, and the face forms are `1` on generators
whose degrees multiply to `1`.

## Main definitions

* `ComplementaryLemmas.LineGraded.IsUnitGraded`: the generators multiply like the elements of the group.

## Main results

* `ComplementaryLemmas.LineGraded.IsUnitGraded.isBiangularAlgebra`: the algebra is biangular.
* `ComplementaryLemmas.LineGraded.IsUnitGraded.canonicalElement`: its canonical elements.
* `ComplementaryLemmas.LineGraded.IsUnitGraded.cyclicForm`: its face forms.
* `ComplementaryLemmas.LineGraded.isUnitGraded_groupRing`: the group ring.
-/

open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.LineGraded

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}

/-- The pieces of a graded algebra are lines, with generators that multiply like the elements of
the group. -/
structure IsUnitGraded (e : ∀ α, 𝒜 α ≃ₗ[K] K) : Prop extends IsGroupGradedAlgebra 𝒜 where
  one : ((e 1).symm 1 : L) = 1
  mul : ∀ α β, ((e α).symm 1 : L) * (e β).symm 1 = (e (α * β)).symm 1

namespace IsUnitGraded

variable {e : ∀ α, 𝒜 α ≃ₗ[K] K} (h : IsUnitGraded e)

omit [Group π] in
/-- Every element of a piece is a multiple of the generator. -/
theorem exists_smul (e : ∀ α, 𝒜 α ≃ₗ[K] K) (α : π) (a : 𝒜 α) : ∃ k : K, a = k • (e α).symm 1 :=
  ⟨e α a, (e α).injective (by simp)⟩

include h

/-- The trace of an endomorphism of a piece. -/
theorem pieceTrace (α : π) (f : Module.End K (𝒜 α)) :
    h.toIsGroupGradedAlgebra.pieceTrace α f = e α (f ((e α).symm 1)) := by
  have := h.finite α
  have := h.projective α
  have hf : f = dualTensorHomEquiv K (𝒜 α) (𝒜 α) ((e α).toLinearMap ⊗ₜ f ((e α).symm 1)) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨k, rfl⟩ := exists_smul e α x
    simp [dualTensorHomEquiv]
  conv_lhs => rw [hf]
  simp only [IsGroupGradedAlgebra.pieceTrace, LinearMap.projectiveTrace, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, contractLeft_apply]

/-- The trace of the multiplication by a multiple of the unit is the factor. -/
theorem pieceTrace_mulLeftOn (α : π) (k : K) :
    h.toIsGroupGradedAlgebra.pieceTrace α
      (h.toIsGroupGradedAlgebra.mulLeftOn α (k • (e 1).symm 1)) = k := by
  have hm : h.toIsGroupGradedAlgebra.mulLeftOn α (k • (e 1).symm 1) ((e α).symm 1) =
      k • (e α).symm 1 := Subtype.ext (by
    change ((k • (e 1).symm 1 : 𝒜 1) : L) * ((e α).symm 1 : 𝒜 α) = k • (((e α).symm 1 : 𝒜 α) : L)
    rw [Submodule.coe_smul, h.one, smul_mul_assoc, one_mul])
  rw [h.pieceTrace, hm]
  simp

/-- The form of the algebra on the generators. -/
theorem traceForm (α : π) (c d : K) :
    h.toIsGroupGradedAlgebra.traceForm α (c • (e α).symm 1) (d • (e α⁻¹).symm 1) = c * d := by
  rw [IsGroupGradedAlgebra.traceForm_apply]
  refine Eq.trans (congrArg (fun a => h.toIsGroupGradedAlgebra.pieceTrace 1
    (h.toIsGroupGradedAlgebra.mulLeftOn 1 a)) (Subtype.ext ?_)) (h.pieceTrace_mulLeftOn 1 (c * d))
  change ((c • (e α).symm 1 : 𝒜 α) : L) * ((d • (e α⁻¹).symm 1 : 𝒜 α⁻¹) : L) =
    (((c * d) • (e 1).symm 1 : 𝒜 1) : L)
  rw [Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_smul, smul_mul_smul_comm, h.mul,
    mul_inv_cancel]

/-- The algebra is biangular. -/
theorem isBiangularAlgebra : IsBiangularAlgebra 𝒜 where
  toIsGroupGradedAlgebra := h.toIsGroupGradedAlgebra
  trace_eq ℓ α := by
    obtain ⟨k, rfl⟩ := exists_smul e 1 ℓ
    rw [h.pieceTrace_mulLeftOn, h.pieceTrace_mulLeftOn]
  isPerfPair α := by
    have hmul : Function.Bijective (LinearMap.mul K K) :=
      ⟨fun a b hab => by simpa using LinearMap.congr_fun hab 1,
        fun g => ⟨g 1, LinearMap.ext_ring (by simp)⟩⟩
    have := LinearMap.IsPerfPair.of_bijective _ hmul
    refine LinearMap.IsPerfPair.congr (LinearMap.mul K K) (e α) (e α⁻¹) _ ?_
    refine LinearMap.ext_ring (LinearMap.ext_ring ?_)
    have ht := h.traceForm α 1 1
    rw [one_smul, one_smul] at ht
    exact ht

/-- The canonical elements are the tensors of generators of inverse degrees. -/
theorem canonicalElement (α : π) :
    h.isBiangularAlgebra.canonicalElement α = (e α).symm 1 ⊗ₜ[K] (e α⁻¹).symm 1 := by
  have := h.finite α
  have := h.projective α
  have := h.isBiangularAlgebra.isPerfPair α
  have hid : (dualTensorHomEquiv K (𝒜 α) (𝒜 α)).symm LinearMap.id =
      (e α).toLinearMap ⊗ₜ[K] (e α).symm 1 := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => ?_
    obtain ⟨k, rfl⟩ := exists_smul e α x
    simp [dualTensorHomEquiv]
  have hq : (h.toIsGroupGradedAlgebra.traceForm α).flip.toPerfPair.symm (e α).toLinearMap =
      (e α⁻¹).symm 1 := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => ?_
    obtain ⟨k, rfl⟩ := exists_smul e α x
    have ht := h.traceForm α k 1
    rw [one_smul] at ht
    rw [LinearMap.toPerfPair_apply, LinearMap.flip_apply, ht]
    simp
  rw [IsBiangularAlgebra.canonicalElement, hid, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.comm_tmul, LinearEquiv.coe_coe, hq]

/-- A product of generators is the generator of the product of the degrees. -/
theorem prod_ofFn {n : ℕ} (l : Fin n → π) :
    (List.ofFn fun j => ((e (l j)).symm 1 : L)).prod = (e (List.ofFn l).prod).symm 1 := by
  induction n with
  | zero => exact h.one.symm
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, h.mul]

omit [Group π] h in
/-- The tensors over lines are the multiples of the tensor of the generators. -/
theorem bijective_toSpanSingleton {ι : Type*} [Fintype ι] (e : ∀ α, 𝒜 α ≃ₗ[K] K) (α : ι → π) :
    Function.Bijective (LinearMap.toSpanSingleton K (⨂[K] i, 𝒜 (α i))
      (PiTensorProduct.tprod K fun i => (e (α i)).symm 1)) := by
  let E : (⨂[K] i, 𝒜 (α i)) ≃ₗ[K] K := PiTensorProduct.congr (fun i => e (α i)) ≪≫ₗ
    (PiTensorProduct.constantBaseRingEquiv ι K).toLinearEquiv
  have hE : LinearMap.toSpanSingleton K (⨂[K] i, 𝒜 (α i))
      (PiTensorProduct.tprod K fun i => (e (α i)).symm 1) = E.symm.toLinearMap := by
    refine LinearMap.ext_ring (E.injective ?_)
    simp [E, PiTensorProduct.constantBaseRingEquiv_tprod]
  rw [hE]
  exact E.symm.bijective

variable [DecidableEq π]

/-- The face form is `1` on generators whose degrees multiply to `1`. -/
theorem cyclicForm (n : ℕ) (l : Fin n → π) (hl : (List.ofFn l).prod = 1) :
    h.isBiangularAlgebra.toIsGroupGradedAlgebra.cyclicForm n
      (fun j => ((e (l j)).symm 1 : L)) = 1 := by
  have ht := h.pieceTrace_mulLeftOn 1 1
  rw [one_smul] at ht
  rw [IsGroupGradedAlgebra.cyclicForm, LinearMap.compMultilinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, h.prod_ofFn, hl, LinearMap.comp_apply,
    LinearMap.comp_apply, LatticeAmplitude.proj_coe]
  exact ht

end IsUnitGraded

section GroupRing

variable (K) (M : Type*) [AddGroup M] [DecidableEq M]

/-- The pieces of the group ring of an additive group. -/
def groupRingPiece (α : Multiplicative M) : Submodule K (AddMonoidAlgebra K M) :=
  AddMonoidAlgebra.grade K α.toAdd

/-- A piece of the group ring is a line: its elements are given by their coefficient. -/
def groupRingEquiv (α : Multiplicative M) : groupRingPiece K M α ≃ₗ[K] K where
  toFun a := (a : AddMonoidAlgebra K M).coeff α.toAdd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun k := ⟨AddMonoidAlgebra.single α.toAdd k, AddMonoidAlgebra.single_mem_grade _ _⟩
  left_inv := by
    rintro ⟨a, ha⟩
    obtain ⟨k, rfl⟩ := (AddMonoidAlgebra.mem_grade_iff' K α.toAdd a).1 ha
    exact Subtype.ext (by simp)
  right_inv k := by simp

/-- The group ring is a graded algebra of lines, with the elements of the group as generators. -/
theorem isUnitGraded_groupRing : IsUnitGraded (groupRingEquiv K M) where
  independent := (AddMonoidAlgebra.grade.isInternal (R := K) (ι := M)).submodule_iSupIndep
  iSup_eq_top := (AddMonoidAlgebra.grade.isInternal (R := K) (ι := M)).submodule_iSup_eq_top
  one_mem := SetLike.GradedOne.one_mem (A := (AddMonoidAlgebra.grade K : M → Submodule K _))
  mul_mem α β _ _ ha hb :=
    SetLike.GradedMul.mul_mem (A := (AddMonoidAlgebra.grade K : M → Submodule K _)) ha hb
  projective α := Module.Projective.of_equiv (groupRingEquiv K M α).symm
  finite α := Module.Finite.equiv (groupRingEquiv K M α).symm
  one := rfl
  mul α β := (AddMonoidAlgebra.single_mul_single _ _ _ _).trans (by rw [one_mul]; rfl)

end GroupRing

end ComplementaryLemmas.LineGraded

end
