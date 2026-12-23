import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Ring homomorphisms on a completion at a principal ideal

A ring homomorphism `f : R →+* S` with `f a = b` extends in exactly one way to the `a`-adic
completion of `R` when `S` is `b`-adically complete.

## Main definitions and results

* `ComplementaryLemmas.PhiGamma.extendCompletion`: the extension.
* `ComplementaryLemmas.PhiGamma.ringHom_ext_completion`: its uniqueness.
-/

open Ideal

namespace ComplementaryLemmas.PhiGamma

section General

variable {R S : Type*} [CommRing R] [CommRing S] (a : R) {b : S}

theorem exists_algebraMap_add (n : ℕ) (x : AdicCompletion (span {a}) R) :
    ∃ l y, x = algebraMap R (AdicCompletion (span {a}) R) l + algebraMap R _ a ^ n * y := by
  obtain ⟨l, hl⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have hk : x - algebraMap R _ l ∈ span {a} ^ n •
      (⊤ : Submodule R (AdicCompletion (span {a}) R)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker,
      map_sub, sub_eq_zero, AdicCompletion.eval_apply, ← hl]
    rfl
  rw [span_singleton_pow, Submodule.ideal_span_singleton_smul] at hk
  obtain ⟨y, -, hy⟩ := hk
  refine ⟨l, y, ?_⟩
  rw [← sub_eq_iff_eq_add', ← map_pow, ← Algebra.smul_def]
  exact hy.symm

theorem evalₐ_algebraMap_add {m n : ℕ} (hmn : m ≤ n) (l : R) (y : AdicCompletion (span {a}) R) :
    AdicCompletion.evalₐ (span {a}) m (algebraMap R _ l + algebraMap R _ a ^ n * y) =
      Ideal.Quotient.mk _ l := by
  have h : Ideal.Quotient.mk (span {a} ^ m) (a ^ n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_le_pow_right hmn
      (Ideal.pow_mem_pow (mem_span_singleton_self a) n))
  rw [map_add, map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, Ideal.Quotient.algebraMap_eq,
    ← map_pow, h, zero_mul, add_zero]

theorem eq_of_forall_sub_mem [IsHausdorff (span {b}) S] {x y : S}
    (h : ∀ n : ℕ, b ^ n ∣ x - y) : x = y := by
  refine (IsHausdorff.eq_iff_smodEq (I := span {b})).2 fun n => ?_
  obtain ⟨z, hz⟩ := h n
  rw [SModEq.sub_mem, hz, smul_eq_mul, Ideal.mul_top, span_singleton_pow]
  exact Ideal.mul_mem_right _ _ (mem_span_singleton_self _)

theorem ringHom_ext_completion [IsHausdorff (span {b}) S] {σ τ : AdicCompletion (span {a}) R →+* S}
    (hσ : σ (algebraMap R _ a) = b) (h : σ.comp (algebraMap R _) = τ.comp (algebraMap R _)) :
    σ = τ := by
  ext x
  refine eq_of_forall_sub_mem (b := b) fun n => ?_
  obtain ⟨l, y, rfl⟩ := exists_algebraMap_add a n x
  have hl : ∀ r, σ (algebraMap R _ r) = τ (algebraMap R _ r) := fun r => RingHom.congr_fun h r
  refine ⟨σ y - τ y, ?_⟩
  rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, hl l, ← hl a, hσ]
  ring

variable (f : R →+* S) (h : f a = b)

/-- The map on the completion modulo `b ^ n`. -/
noncomputable def completionLevel (n : ℕ) : AdicCompletion (span {a}) R →+* S ⧸ span {b} ^ n :=
  (quotientMap (span {b} ^ n) f (by
      rw [← map_le_iff_le_comap, Ideal.map_pow, map_span, Set.image_singleton, h])).comp
    (AdicCompletion.evalₐ (span {a}) n : AdicCompletion (span {a}) R →+* R ⧸ span {a} ^ n)

theorem completionLevel_algebraMap_add {m n : ℕ} (hmn : m ≤ n) (l : R)
    (y : AdicCompletion (span {a}) R) :
    completionLevel a f h m (algebraMap R _ l + algebraMap R _ a ^ n * y) =
      Ideal.Quotient.mk _ (f l) := by
  rw [completionLevel, RingHom.comp_apply, RingHom.coe_coe, evalₐ_algebraMap_add a hmn,
    quotientMap_mk]

theorem factorPow_comp_completionLevel {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow (span {b}) hmn).comp (completionLevel a f h n) =
      completionLevel a f h m := by
  ext x
  obtain ⟨l, y, rfl⟩ := exists_algebraMap_add a n x
  rw [RingHom.comp_apply, completionLevel_algebraMap_add a f h le_rfl,
    completionLevel_algebraMap_add a f h hmn]
  rfl

variable [IsAdicComplete (span {b}) S]

/-- A ring homomorphism to a `b`-adically complete ring extends to the `a`-adic completion if it
sends `a` to `b`. -/
noncomputable def extendCompletion : AdicCompletion (span {a}) R →+* S :=
  IsAdicComplete.liftRingHom (span {b}) (completionLevel a f h)
    (factorPow_comp_completionLevel a f h)

theorem extendCompletion_algebraMap (r : R) :
    extendCompletion a f h (algebraMap R _ r) = f r := by
  refine eq_of_forall_sub_mem (b := b) fun n => ?_
  rw [← mem_span_singleton, ← span_singleton_pow, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem,
    extendCompletion, IsAdicComplete.mk_liftRingHom]
  have := completionLevel_algebraMap_add a f h (le_refl n) r 0
  rwa [mul_zero, add_zero] at this

end General

end ComplementaryLemmas.PhiGamma
