/-
Submodules and their subquotients over two isomorphic rings.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Submodules over two isomorphic rings

A module over two rings with the same action through an isomorphism `φ` of the rings has the same
submodules over both, and the same subquotients.

## Main definitions

* `Submodule.transportEquiv`: the order isomorphism of the lattices of submodules.

## Main results

* `Submodule.exists_transportQuotientEquiv`: the identification of the subquotients.
-/

noncomputable section

namespace Submodule

variable {R A A' V : Type*} [CommRing R] [Ring A] [Ring A'] [Algebra R A] [Algebra R A']
  [AddCommGroup V] [Module R V] [Module A V] [Module A' V] [IsScalarTower R A V]
  [IsScalarTower R A' V] (φ : A ≃ₐ[R] A') (h : ∀ (a : A) (v : V), φ a • v = a • v)

include h in
omit [Module R V] [IsScalarTower R A V] [IsScalarTower R A' V] in
/-- The action of the second ring, through the inverse isomorphism. -/
theorem symm_smul_eq (a' : A') (v : V) : φ.symm a' • v = a' • v := by
  rw [← h, AlgEquiv.apply_symm_apply]

/-- The submodules over the two rings are the same. -/
def transportEquiv : Submodule A V ≃o Submodule A' V where
  toFun N :=
    { N.toAddSubmonoid with
      smul_mem' := fun a' v hv => by
        rw [← symm_smul_eq φ h]
        exact N.smul_mem _ hv }
  invFun N :=
    { N.toAddSubmonoid with
      smul_mem' := fun a v hv => by
        rw [← h]
        exact N.smul_mem _ hv }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

omit [Module R V] [IsScalarTower R A V] [IsScalarTower R A' V] in
/-- The transported submodule has the same vectors. -/
@[simp]
theorem mem_transportEquiv {N : Submodule A V} {v : V} : v ∈ transportEquiv φ h N ↔ v ∈ N :=
  Iff.rfl

/-- The subquotients over the two rings are the same space, with the same action through the
isomorphism. -/
theorem exists_transportQuotientEquiv (N M : Submodule A V) :
    ∃ e : (M ⧸ N.submoduleOf M) ≃ₗ[R]
        (transportEquiv φ h M ⧸ (transportEquiv φ h N).submoduleOf (transportEquiv φ h M)),
      ∀ (a : A) (x : M ⧸ N.submoduleOf M), e (a • x) = φ a • e x := by
  let f : M →ₗ[R]
      transportEquiv φ h M ⧸ (transportEquiv φ h N).submoduleOf (transportEquiv φ h M) :=
    { toFun := fun v => Submodule.Quotient.mk ⟨v.1, v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun x => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨⟨v, hv⟩, rfl⟩
  have hker : LinearMap.ker f = (N.submoduleOf M).restrictScalars R := by
    ext v
    exact Submodule.Quotient.mk_eq_zero _
  refine ⟨(Quotient.restrictScalarsEquiv R (N.submoduleOf M)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)),
      fun a x => ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg Submodule.Quotient.mk (Subtype.ext (h a v.1).symm)

end Submodule
