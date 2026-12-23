/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.TwoDim.SurfaceOperation

/-!
# Operations of surfaces on a module

When the value of a two-dimensional theory on the circle is identified with a module `A`, a surface
with `p` incoming and `q` outgoing circles acts as a linear map `A^{⊗p} → A^{⊗q}`.

## Main definitions

* `BordismB.TQFT.operationOn`: this linear map.

## Main results

* `BordismB.TQFT.operationOn_trans`: the operations for another module.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace BordismB.TQFT

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k)) {A B : Type*} [AddCommGroup A]
  [Module k A] [AddCommGroup B] [Module k B] (φ : A ≃ₗ[k] Z.obj circle) {p q : ℕ}
  (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q))

/-- The operation of a surface on the tensors over a module `A`, identified with the value on the
circle by `φ`. -/
def operationOn : (⨂[k]^p A) →ₗ[k] (⨂[k]^q A) :=
  (PiTensorProduct.map fun _ => φ.symm.toLinearMap) ∘ₗ Z.surfaceOperation W ∘ₗ
    PiTensorProduct.map fun _ => φ.toLinearMap

/-- The operation of a surface after a change of the module. -/
theorem operationOn_trans (e : B ≃ₗ[k] A) (v : ⨂[k]^p B) :
    Z.operationOn (e.trans φ) W v = PiTensorProduct.map (fun _ => e.symm.toLinearMap)
      (Z.operationOn φ W (PiTensorProduct.map (fun _ => e.toLinearMap) v)) := by
  have h (n : ℕ) (f : A →ₗ[k] Z.obj circle) (x : ⨂[k]^n B) :
      PiTensorProduct.map (fun _ => f) (PiTensorProduct.map (fun _ => e.toLinearMap) x) =
        PiTensorProduct.map (fun _ => f ∘ₗ e.toLinearMap) x := by
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have h' (n : ℕ) (x : ⨂[k]^n (Z.obj circle)) :
      PiTensorProduct.map (fun _ => e.symm.toLinearMap)
        (PiTensorProduct.map (fun _ => φ.symm.toLinearMap) x) =
          PiTensorProduct.map (fun _ => e.symm.toLinearMap ∘ₗ φ.symm.toLinearMap) x := by
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  simp only [operationOn, LinearMap.comp_apply, h, h']
  rfl

end BordismB.TQFT
