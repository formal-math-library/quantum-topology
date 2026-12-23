/-
The regular comodule of a coalgebra is cofree on the ground ring.
-/
import Canon.RingTheory.Coalgebra.Comodule.Hom

/-!
# The regular comodule

A coalgebra `C` is a left comodule over itself.  A comodule map `M → C` is the same as a linear
form on `M`, namely its composite with the counit.  So the comodule maps `C → C` are the linear
forms on `C`.

* `Checks.RegularComodule.existsUnique_hom_self`: maps into the regular comodule.
-/

open TensorProduct Coalgebra

noncomputable section

namespace Checks.RegularComodule

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M]

/-- The map to `C` given by a linear form: `m ↦ ∑ f (m₀) m₋₁`. -/
def ofForm (P : LeftComodule R C M) (f : M →ₗ[R] R) : M →ₗ[R] C :=
  TensorProduct.rid R C ∘ₗ f.lTensor C ∘ₗ P.coact

/-- A comodule map to the regular comodule is given by its composite with the counit. -/
theorem eq_ofForm {P : LeftComodule R C M} {g : M →ₗ[R] C}
    (hg : g ∈ P.hom (LeftComodule.self R C)) : g = ofForm P (counit ∘ₗ g) := by
  have h : comul ∘ₗ g = g.lTensor C ∘ₗ P.coact := hg
  rw [ofForm, LinearMap.lTensor_comp, LinearMap.comp_assoc, ← h]
  ext m
  simp [lTensor_counit_comul]

/-- The comultiplication of the value of a linear form on the right factor. -/
theorem comul_rid_lTensor (f : M →ₗ[R] R) :
    comul ∘ₗ (TensorProduct.rid R C).toLinearMap ∘ₗ f.lTensor C =
      ((TensorProduct.rid R C).toLinearMap ∘ₗ f.lTensor C).lTensor C ∘ₗ
        (TensorProduct.assoc R C C M).toLinearMap ∘ₗ (comul (R := R) (A := C)).rTensor M := by
  refine TensorProduct.ext' fun c m => ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, rid_tmul, map_smul]
  induction comul (R := R) c with
  | zero => simp
  | add x y hx hy => rw [smul_add, hx, hy, add_tmul, map_add, map_add]
  | tmul x y => simp

/-- The map given by a linear form is a comodule map to the regular comodule. -/
theorem ofForm_mem (P : LeftComodule R C M) (f : M →ₗ[R] R) :
    ofForm P f ∈ P.hom (LeftComodule.self R C) := by
  change comul ∘ₗ ofForm P f = (ofForm P f).lTensor C ∘ₗ P.coact
  have h := congrArg (fun k => k ∘ₗ P.coact) (comul_rid_lTensor (C := C) f)
  simp only [LinearMap.comp_assoc] at h
  rw [ofForm, h, P.coassoc, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp,
    LinearMap.comp_assoc]

/-- For each linear form on a comodule there is exactly one comodule map to the coalgebra whose
composite with the counit is the form. -/
theorem existsUnique_hom_self (P : LeftComodule R C M) (f : M →ₗ[R] R) :
    ∃! g : M →ₗ[R] C, g ∈ P.hom (LeftComodule.self R C) ∧ counit ∘ₗ g = f := by
  refine ⟨ofForm P f, ⟨ofForm_mem P f, ?_⟩, fun g hg => hg.2 ▸ eq_ofForm hg.1⟩
  have h : counit ∘ₗ (TensorProduct.rid R C).toLinearMap ∘ₗ f.lTensor C =
      f ∘ₗ (TensorProduct.lid R M).toLinearMap ∘ₗ (counit (R := R) (A := C)).rTensor M :=
    TensorProduct.ext' fun c m => by simp [mul_comm]
  have h' := congrArg (fun k => k ∘ₗ P.coact) h
  simp only [LinearMap.comp_assoc] at h'
  rw [ofForm, h', P.counit_coact, LinearMap.comp_id]

end Checks.RegularComodule
