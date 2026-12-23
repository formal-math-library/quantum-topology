/-
Tensor products of simple modules over a quantum affine algebra with the factors in either order.
-/
import Canon.Lemmas.Checks.QuantumAffine.TensorProduct
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.QuantumGroup.QuantumAffineTransferMatrix

/-!
# The order of the factors

A tensor product for the opposite coproduct is a tensor product with the two factors exchanged.
The tensor products of simple modules built with one coproduct are those built with the other.

## Main results

* `Checks.QuantumAffine.isTensorProduct_assoc`: tensor products of three modules are associative.
* `Checks.QuantumAffine.isTensorOfSimples_iff`: the modules built from simple ones by tensoring with
  a simple module on the right are those built by tensoring on the left.
-/

open QuantumGroup QuantumGroup.QuantumAffine TensorProduct

namespace Checks.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (C q) in
/-- A tensor product of simple modules for the opposite coproduct. -/
inductive IsOppositeTensorOfSimples : TypeOneModule C q → Prop
  | simple (S : TypeOneModule C q) (hS : IsSimpleModule (QuantumAffine C q) S) :
      IsOppositeTensorOfSimples S
  | tensor (W S T : TypeOneModule C q) (hW : IsOppositeTensorOfSimples W)
      (hS : IsSimpleModule (QuantumAffine C q) S) (hT : IsTensorProduct C q S W T) :
      IsOppositeTensorOfSimples T

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **Tensor products are associative**: `(V ⊗ W) ⊗ X` is `V ⊗ (W ⊗ X)`. -/
theorem isTensorProduct_assoc {V W X U Y T : TypeOneModule C q} (hU : IsTensorProduct C q V W U)
    (hY : IsTensorProduct C q W X Y) : IsTensorProduct C q U X T ↔ IsTensorProduct C q V Y T := by
  obtain ⟨l, j, hpath, -⟩ := id hU
  obtain ⟨Ψ, hΨ⟩ := exists_isAffineHom hC hind hq hpath
  rw [isTensorProduct_iff hΨ hq] at hU hY ⊢
  rw [isTensorProduct_iff hΨ hq]
  obtain ⟨φ, hφ⟩ := hU
  obtain ⟨ψ, hψ⟩ := hY
  let e : U ⊗[ℂ] X ≃ₗ[ℂ] V ⊗[ℂ] Y :=
    (TensorProduct.congr φ.symm (.refl ℂ X)).trans
      ((TensorProduct.assoc ℂ V W X).trans (TensorProduct.congr (.refl ℂ V) ψ))
  have he : Hopf.IsRepHom (Hopf.tensorRep (affineRep Ψ U) (affineRep Ψ X))
      (Hopf.tensorRep (affineRep Ψ V) (affineRep Ψ Y)) e.toLinearMap :=
    ((Hopf.IsRepHom.id _).tensor hψ).comp
      ((Hopf.isRepHom_assoc _ _ _).comp (hφ.symm.tensor (Hopf.IsRepHom.id _)))
  exact ⟨fun ⟨f, hf⟩ => ⟨e.symm.trans f, hf.comp he.symm⟩, fun ⟨f, hf⟩ => ⟨e.trans f, hf.comp he⟩⟩

/-- **The order of the factors does no harm**: the tensor products of simple modules are the same
for a coproduct and for the opposite one. -/
theorem isTensorOfSimples_iff (T : TypeOneModule C q) :
    IsTensorOfSimples C q T ↔ IsOppositeTensorOfSimples C q T := by
  constructor
  · intro h
    induction h with
    | simple S hS => exact .simple S hS
    | tensor W S T _ hS hT ih =>
      clear * - hC hind hq hS hT ih
      induction ih generalizing T with
      | simple W hW => exact .tensor S W T (.simple S hS) hW hT
      | tensor V R W hV hR hW ih =>
        obtain ⟨Y, hY⟩ := exists_isTensorProduct hC hind hq V S
        exact .tensor Y R T (ih Y hY) hR ((isTensorProduct_assoc hC hind hq hW hY).1 hT)
  · intro h
    induction h with
    | simple S hS => exact .simple S hS
    | tensor W S T _ hS hT ih =>
      clear * - hC hind hq hS hT ih
      induction ih generalizing T with
      | simple W hW => exact .tensor S W T (.simple S hS) hW hT
      | tensor V R W hV hR hW ih =>
        obtain ⟨Y, hY⟩ := exists_isTensorProduct hC hind hq S V
        exact .tensor Y R T (ih Y hY) hR ((isTensorProduct_assoc hC hind hq hY hW).2 hT)

end Checks.QuantumAffine
