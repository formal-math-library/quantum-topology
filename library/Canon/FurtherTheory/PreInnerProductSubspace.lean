/-
Subspaces of a complex vector space on which a form is a pre-inner product.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Subspaces with a pre-inner product

A form on a complex vector space may be a Hermitian form on some subspaces alone: the product of
the values of two functions at a point is definite on a line of functions that do not vanish there,
but not on all functions. This file bundles a subspace with the pre-inner product that the form
gives.

## Main definitions

* `FurtherTheory.PreInnerProductSubspace`: a subspace on which the form is a pre-inner product.
* `FurtherTheory.PreInnerProductSubspace.ofFunctional`: a subspace with the form of a linear
  functional.
-/

open scoped ComplexConjugate

namespace FurtherTheory

/-- A subspace of a complex vector space `V` on which the form `⟨v, w⟩` of `V` is a pre-inner
product: conjugate symmetric, positive semidefinite and conjugate linear in `v`.

See more: standard textbooks -/
structure PreInnerProductSubspace (V : Type*) [AddCommGroup V] [Module ℂ V] [Inner ℂ V] extends
    Submodule ℂ V where
  /-- The pre-inner product. -/
  core : PreInnerProductSpace.Core ℂ toSubmodule
  /-- It is the restriction of the form. -/
  inner_eq : ∀ v w : toSubmodule, core.inner v w = inner ℂ (v : V) (w : V)

namespace PreInnerProductSubspace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

section Inner

variable [Inner ℂ V]

instance : SetLike (PreInnerProductSubspace V) V where
  coe L := L.toSubmodule
  coe_injective := by
    rintro ⟨L, ⟨⟨i⟩, _, _, _, _⟩, h⟩ ⟨L', ⟨⟨i'⟩, _, _, _, _⟩, h'⟩ e
    obtain rfl : L = L' := SetLike.coe_injective e
    obtain rfl : i = i' := funext fun v => funext fun w => (h v w).trans (h' v w).symm
    rfl

instance : AddSubgroupClass (PreInnerProductSubspace V) V where
  add_mem {L} _ _ h h' := L.add_mem h h'
  zero_mem L := L.zero_mem
  neg_mem {L} _ h := L.toSubmodule.neg_mem h

instance : SMulMemClass (PreInnerProductSubspace V) ℂ V where
  smul_mem {L} c _ h := L.smul_mem c h

variable (L : PreInnerProductSubspace V)

instance : AddCommMonoid L :=
  inferInstanceAs (AddCommMonoid L.toSubmodule)

instance : SMul ℂ L :=
  inferInstanceAs (SMul ℂ L.toSubmodule)

instance : Module ℂ L :=
  inferInstanceAs (Module ℂ L.toSubmodule)

instance : Inner ℂ L :=
  ⟨L.core.inner⟩

end Inner

/-- The form `⟨v, w⟩ = conj (e v) * e w` of a linear functional `e`. -/
@[reducible] def formOf (e : V →ₗ[ℂ] ℂ) : Inner ℂ V :=
  ⟨fun v w => conj (e v) * e w⟩

/-- A subspace with the form of a linear functional. -/
def ofFunctional (L : Submodule ℂ V) (e : V →ₗ[ℂ] ℂ) :
    @PreInnerProductSubspace V _ _ (formOf e) :=
  letI := formOf e
  { toSubmodule := L
    core :=
      { inner v w := conj (e v) * e w
        conj_inner_symm v w := by simp [mul_comm]
        re_inner_nonneg v := by
          rw [← Complex.normSq_eq_conj_mul_self]
          exact Complex.normSq_nonneg _
        add_left u v w := by simp [add_mul]
        smul_left v w c := by simp [mul_assoc] }
    inner_eq _ _ := rfl }

end PreInnerProductSubspace

end FurtherTheory
