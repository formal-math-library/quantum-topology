/-
Embeddings of countable fields in the complex numbers.
-/
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Embeddings of countable fields in the complex numbers

The complex numbers have a transcendence basis of the size of the continuum over every countable
subfield, so every isomorphism of two countable subfields extends to a field automorphism of `ℂ`.

## Main results

* `IsAlgClosed.exists_ringEquiv_algebraMap`: algebraically closed fields with transcendence bases
  of one size over a common subfield are isomorphic over it.
* `Complex.exists_ringEquiv_apply_eq`: two embeddings of a countable field in `ℂ` differ by a field
  automorphism of `ℂ`.
-/

open Cardinal

/-- Algebraically closed extensions of a field with transcendence bases of one size are isomorphic
over the field. -/
theorem IsAlgClosed.exists_ringEquiv_algebraMap {F K L ι κ : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [IsAlgClosed K] [IsAlgClosed L] {v : ι → K} {w : κ → L}
    (hv : IsTranscendenceBasis F v) (hw : IsTranscendenceBasis F w) (i : ι ≃ κ) :
    ∃ σ : K ≃+* L, ∀ a : F, σ (algebraMap F K a) = algebraMap F L a := by
  let _ := isAlgClosure_of_transcendence_basis v hv
  let _ := isAlgClosure_of_transcendence_basis w hw
  let e : Algebra.adjoin F (Set.range v) ≃ₐ[F] Algebra.adjoin F (Set.range w) :=
    hv.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv F i).trans hw.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L e.toRingEquiv, fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap K L e.toRingEquiv (algebraMap F _ a)
  exact h.trans (congrArg (algebraMap _ L) (e.commutes a))

/-- **Two embeddings of a countable field in `ℂ` differ by a field automorphism of `ℂ`.** -/
theorem Complex.exists_ringEquiv_apply_eq {F : Type} [Field F] [Countable F] (f g : F →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a, σ (f a) = g a := by
  have key : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra F K], Cardinal.mk K = Cardinal.mk ℂ →
      ∃ s : Set K, IsTranscendenceBasis F ((↑) : s → K) ∧ Cardinal.mk s = Cardinal.mk ℂ := by
    intro K _ _ _ hK
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    refine ⟨s, hs, ?_⟩
    rw [← hK]
    exact (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
      (mk_le_aleph0_iff.2 inferInstance) (hK ▸ mk_complex ▸ aleph0_lt_continuum)).symm
  obtain ⟨s, hs, hs'⟩ := @key ℂ _ _ f.toAlgebra rfl
  obtain ⟨t, ht, ht'⟩ := @key ℂ _ _ g.toAlgebra rfl
  obtain ⟨e⟩ := Cardinal.eq.1 (hs'.trans ht'.symm)
  exact @IsAlgClosed.exists_ringEquiv_algebraMap F ℂ ℂ s t _ _ _ f.toAlgebra g.toAlgebra _ _ _ _
    hs ht e
