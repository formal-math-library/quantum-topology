/-
Bases of weight vectors.
-/
import Canon.ClassicalLanglands.Representation.Regular
import Canon.Lemmas.Comodule.Biproduct
import Canon.Lemmas.Comodule.Exact
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Bases of weight vectors

A basis of a comodule over a group algebra `k[X]` made of weight vectors determines it up to
isomorphism. The dual basis of such a basis has the opposite weights.

## Main results

* `FDComod.nonempty_iso_of_weightBasis`: the criterion.
* `FDComod.coact_dualBasis_of_weightBasis`: the weights of the dual representation.
* `FDComod.coact_prod_of_weightBasis`: the weights of a direct sum.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} [Field k] {X : Type v}

section Monoid

variable [AddCommMonoid X] {M N : FDComod k (AddMonoidAlgebra k X)} {κ κ' : Type*}
  {b : Module.Basis κ k M} {w : κ → X}

omit [AddCommMonoid X] in
/-- Comodules with bases of weight vectors of matching weights are isomorphic. -/
theorem nonempty_iso_of_weightBasis
    (hb : ∀ i, M.coact (b i) = b i ⊗ₜ[k] AddMonoidAlgebra.single (w i) 1)
    (b' : Module.Basis κ' k N) {w' : κ' → X}
    (hb' : ∀ i, N.coact (b' i) = b' i ⊗ₜ[k] AddMonoidAlgebra.single (w' i) 1)
    (e : κ ≃ κ') (he : ∀ i, w' (e i) = w i) : Nonempty (M ≅ N) := by
  refine ⟨isoOfBijective (ofHom (b.equiv b' e).toLinearMap (b.ext fun i ↦ ?_))
    (b.equiv b' e).bijective⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
    hb', he, hb, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, Module.Basis.equiv_apply]

omit [AddCommMonoid X] in
/-- The weights of a direct sum. -/
theorem coact_prod_of_weightBasis
    (hb : ∀ i, M.coact (b i) = b i ⊗ₜ[k] AddMonoidAlgebra.single (w i) 1)
    (b' : Module.Basis κ' k N) {w' : κ' → X}
    (hb' : ∀ i, N.coact (b' i) = b' i ⊗ₜ[k] AddMonoidAlgebra.single (w' i) 1) (i : κ ⊕ κ') :
    (prod M N).coact (b.prod b' i) =
      b.prod b' i ⊗ₜ[k] AddMonoidAlgebra.single (Sum.elim w w' i) 1 := by
  show prodCoact M N _ = _
  cases i with
  | inl i =>
    have h : b.prod b' (Sum.inl i) = LinearMap.inl k M N (b i) :=
      Prod.ext (b.prod_apply_inl_fst b' i) (b.prod_apply_inl_snd b' i)
    rw [h, ← LinearMap.comp_apply, prodCoact_comp_inl, LinearMap.comp_apply, hb,
      LinearMap.rTensor_tmul, Sum.elim_inl]
  | inr i =>
    have h : b.prod b' (Sum.inr i) = LinearMap.inr k M N (b' i) :=
      Prod.ext (b.prod_apply_inr_fst b' i) (b.prod_apply_inr_snd b' i)
    rw [h, ← LinearMap.comp_apply, prodCoact_comp_inr, LinearMap.comp_apply, hb',
      LinearMap.rTensor_tmul, Sum.elim_inr]

end Monoid

variable {X : Type u} [AddCommGroup X] {M : FDComod k (AddMonoidAlgebra k X)}

/-- The dual basis of a basis of weight vectors has the opposite weights. -/
theorem coact_dualBasis_of_weightBasis {d : ℕ} (b : Module.Basis (Fin d) k M) {w : Fin d → X}
    (hb : ∀ i, M.coact (b i) = b i ⊗ₜ[k] AddMonoidAlgebra.single (w i) 1) (j : Fin d) :
    (dual M).coact (b.coord j) = b.coord j ⊗ₜ[k] AddMonoidAlgebra.single (-w j) 1 := by
  have hcoeff : ∀ i l, coeff M b i l =
      if i = l then AddMonoidAlgebra.single (w l) 1 else 0 := fun i l ↦ by
    show coordTensor b _ i (M.coact (b l)) = _
    rw [hb, coordTensor_basis_tmul]
  show dualCoact M (b.coord j) = _
  rw [dualCoact_coord, Finset.sum_eq_single j (fun i _ hi ↦ by
    rw [hcoeff, if_neg (Ne.symm hi), map_zero, TensorProduct.tmul_zero]) (by simp)]
  rw [hcoeff, if_pos rfl, AddMonoidAlgebra.antipode_single]
  simp

end FDComod
