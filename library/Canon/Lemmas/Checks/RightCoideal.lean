/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.RingTheory.Bialgebra.RightCoideal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# Right coideal subalgebras over a field

Over a field the tensor product `B ⊗ H` of a subalgebra `B` of a bialgebra `H` is a copy of its
image in `H ⊗ H`.  So `B` is a right coideal subalgebra exactly when the comultiplication restricts
to a map from `B` to `B ⊗ H`, which is then unique and makes `B` a right comodule.
-/

open scoped TensorProduct

namespace Checks.RightCoideal

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]

/-- Over a field the map from `B ⊗ H` to `H ⊗ H` is injective. -/
theorem injective_map_val (B : Subalgebra k H) :
    Function.Injective (Algebra.TensorProduct.map B.val (AlgHom.id k H)) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := H) B.val.toLinearMap
    Subtype.val_injective

/-- **The coaction.**  A subalgebra `B` over a field is a right coideal exactly when the
comultiplication restricts to an algebra homomorphism from `B` to `B ⊗ H`, and there is only one. -/
theorem isRightCoideal_iff_existsUnique (B : Subalgebra k H) :
    Bialgebra.IsRightCoideal B ↔ ∃! δ : B →ₐ[k] B ⊗[k] H,
      (Algebra.TensorProduct.map B.val (AlgHom.id k H)).comp δ =
        (Bialgebra.comulAlgHom k H).comp B.val := by
  refine ⟨fun h => ?_, fun ⟨δ, hδ, _⟩ b hb => ⟨δ ⟨b, hb⟩, DFunLike.congr_fun hδ ⟨b, hb⟩⟩⟩
  let e := AlgEquiv.ofInjective _ (injective_map_val B)
  let δ₀ : B →ₐ[k] B ⊗[k] H := e.symm.toAlgHom.comp
    (((Bialgebra.comulAlgHom k H).comp B.val).codRestrict _ fun b => h b b.2)
  have h₀ : (Algebra.TensorProduct.map B.val (AlgHom.id k H)).comp δ₀ =
      (Bialgebra.comulAlgHom k H).comp B.val :=
    AlgHom.ext fun b => congrArg Subtype.val (e.apply_symm_apply _)
  exact ⟨δ₀, h₀, fun δ hδ => AlgHom.ext fun b =>
    injective_map_val B (DFunLike.congr_fun (hδ.trans h₀.symm) b)⟩

end Checks.RightCoideal
