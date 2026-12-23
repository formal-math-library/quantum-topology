/-
The Drinfeld double of a finite-dimensional Hopf algebra: the underlying module, the product,
the coproduct, the counit and the antipode.
-/
import Canon.Hopf.Dual
import Canon.Lemmas.Hopf.LarsonSweedler
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The Drinfeld double of a finite-dimensional Hopf algebra: structure maps

Let `H` be a finite-dimensional Hopf algebra over a field `k`, with antipode `S`, and let
`H* = Hopf.Dual k H` be its dual. The Drinfeld double (quantum double) `D(H)` is a Hopf algebra
on `H* ⊗ H` that contains `H` and the dual with the opposite coproduct as Hopf subalgebras.
This file defines the underlying module and the structure maps; the ring and algebra instances
are in `Canon.Hopf.DrinfeldDoubleAlgebra`, and the Hopf algebra `Hopf.DrinfeldDouble k H` itself
is in `Canon.Hopf.DrinfeldDoubleHopfAlgebra`.

* `Hopf.DrinfeldDouble.Carrier k H`: the module `H* ⊗ H`; the element `f ⊗ h` is the product of
  `f ∈ H*` and `h ∈ H` in the double.
* `Hopf.DrinfeldDouble.mul k H`: the product,
  `(f ⊗ h) (g ⊗ x) = ∑ (f * g (S⁻¹ h₃ * · * h₁)) ⊗ (h₂ * x)`.
* `Hopf.DrinfeldDouble.comul k H`: the coproduct `Δ (f ⊗ h) = ∑ (f₂ ⊗ h₁) ⊗ (f₁ ⊗ h₂)`.
* `Hopf.DrinfeldDouble.counit k H`: the counit `f ⊗ h ↦ f 1 * ε h`.
* `Hopf.DrinfeldDouble.antipode k H`: the antipode `f ⊗ h ↦ (1 ⊗ S h) (f ∘ S⁻¹ ⊗ 1)`.
-/

open TensorProduct

namespace Hopf

namespace DrinfeldDouble

/-- The module that underlies the Drinfeld double of `H`: the tensor product `H* ⊗ H` of the
dual `Hopf.Dual k H` with `H`. The element `f ⊗ h` stands for the product of `f ∈ H*` and
`h ∈ H` in the double. The order is form before element; the source writes elements in the
order `h f`, on `H ⊗ H*`. -/
def Carrier (k H : Type*) [CommSemiring k] [AddCommMonoid H] [Module k H] : Type _ :=
  Dual k H ⊗[k] H

section Module

variable (k H : Type*) [CommSemiring k] [AddCommMonoid H] [Module k H]

deriving instance AddCommMonoid, Module k for Carrier k H

instance instFree [Module.Free k H] [Module.Finite k H] : Module.Free k (Carrier k H) :=
  inferInstanceAs (Module.Free k (Dual k H ⊗[k] H))

instance instFinite [Module.Free k H] [Module.Finite k H] :
    Module.Finite k (Carrier k H) :=
  inferInstanceAs (Module.Finite k (Dual k H ⊗[k] H))

end Module

section AddCommGroup

variable (k H : Type*) [CommRing k] [AddCommMonoid H] [Module k H]

deriving instance AddCommGroup for Carrier k H

end AddCommGroup

noncomputable section Structure

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The inverse `S⁻¹` of the antipode of a finite-dimensional Hopf algebra over a field, as a
linear map; the antipode is bijective by the Larson–Sweedler theorem. -/
def antipodeInv : H →ₗ[k] H :=
  (LinearEquiv.ofBijective (HopfAlgebra.antipode k) (antipode_bijective k H)).symm.toLinearMap

/-- The inclusion `f ↦ f ⊗ 1` of the dual into the Drinfeld double, as a linear map. -/
def inl : Dual k H →ₗ[k] Carrier k H :=
  (TensorProduct.mk k (Dual k H) H).flip 1

/-- The inclusion `h ↦ 1 ⊗ h` of `H` into the Drinfeld double, as a linear map; here `1` is the
unit of the dual, the counit of `H`. -/
def inr : H →ₗ[k] Carrier k H :=
  TensorProduct.mk k (Dual k H) H 1

/-- The two-sided translation of linear forms: `translate k H a c f` is the form
`y ↦ f (S⁻¹ c * y * a)`. -/
def translate : H →ₗ[k] H →ₗ[k] Module.End k (Dual k H) :=
  LinearMap.mk₂ k
    (fun a c => (Dual.linearEquiv k H).symm.toLinearMap ∘ₗ
      (LinearMap.mulLeft k (antipodeInv k H c) ∘ₗ LinearMap.mulRight k a).dualMap ∘ₗ
      (Dual.linearEquiv k H).toLinearMap)
    (fun a a' c => LinearMap.ext fun f => (Dual.linearEquiv k H).injective <|
      LinearMap.ext fun y => by simp [mul_add])
    (fun r a c => LinearMap.ext fun f => (Dual.linearEquiv k H).injective <|
      LinearMap.ext fun y => by simp)
    (fun a c c' => LinearMap.ext fun f => (Dual.linearEquiv k H).injective <|
      LinearMap.ext fun y => by simp [add_mul])
    (fun r a c => LinearMap.ext fun f => (Dual.linearEquiv k H).injective <|
      LinearMap.ext fun y => by simp)

/-- The action of `H` on `H* ⊗ H` that gives the products `(1 ⊗ h) (g ⊗ x)` in the Drinfeld
double: `act k H h (g ⊗ x) = ∑ g (S⁻¹ h₃ * · * h₁) ⊗ (h₂ * x)`, where `∑ h₁ ⊗ h₂ ⊗ h₃` is the
iterated coproduct of `h`. -/
def act : H →ₗ[k] Module.End k (Carrier k H) :=
  TensorProduct.homTensorHomMap (RingHom.id k) (Dual k H) H (Dual k H) H ∘ₗ
    TensorProduct.map (TensorProduct.lift (translate k H)) (LinearMap.mul k H) ∘ₗ
    (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k H H).toLinearMap.lTensor H ∘ₗ
    (Coalgebra.comul (R := k) (A := H)).lTensor H ∘ₗ Coalgebra.comul

/-- The product of the Drinfeld double of a finite-dimensional Hopf algebra `H`, as a bilinear
map: `(f ⊗ h) (g ⊗ x) = ∑ (f * g (S⁻¹ h₃ * · * h₁)) ⊗ (h₂ * x)`, where `∑ h₁ ⊗ h₂ ⊗ h₃` is the
iterated coproduct of `h`, `S⁻¹` is the inverse of the antipode, and the product of forms is
the convolution product of the dual. So forms and elements multiply among themselves as in `H*`
and in `H`, `(f ⊗ 1) (1 ⊗ h) = f ⊗ h`, and `(1 ⊗ h) (g ⊗ 1) = ∑ g (S⁻¹ h₃ * · * h₁) ⊗ h₂`,
which is the commutation relation `h g = ∑ ⟨g₁, h₁⟩ ⟨g₃, S⁻¹ h₃⟩ g₂ h₂` of the double.

See more: egno-tensor-categories p.182
Convention: in the commutation relation `g₁ ⊗ g₂ ⊗ g₃` is the iterated coproduct of the form `g` in the dual with the opposite coproduct, so `⟨g₁, a⟩ ⟨g₂, b⟩ ⟨g₃, c⟩ = g (c * b * a)`. -/
def mul : Carrier k H →ₗ[k] Carrier k H →ₗ[k] Carrier k H :=
  LinearMap.mul' k (Module.End k (Carrier k H)) ∘ₗ
    TensorProduct.map (LinearMap.rTensorHom H ∘ₗ LinearMap.mul k (Dual k H)) (act k H)

/-- The coproduct of the Drinfeld double: `Δ (f ⊗ h) = ∑ (f₂ ⊗ h₁) ⊗ (f₁ ⊗ h₂)`, where
`∑ f₁ ⊗ f₂` is the coproduct `Hopf.Dual.comul` of the dual and `∑ h₁ ⊗ h₂` that of `H`. It is
the coproduct of the tensor product of coalgebras, the dual carrying the opposite of its
coproduct.

See more: egno-tensor-categories p.182 -/
def comul : Carrier k H →ₗ[k] Carrier k H ⊗[k] Carrier k H :=
  (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H).toLinearMap ∘ₗ
    TensorProduct.map
      ((TensorProduct.comm k (Dual k H) (Dual k H)).toLinearMap ∘ₗ Dual.comul k H)
      (Coalgebra.comul (R := k) (A := H))

/-- The counit of the Drinfeld double: `ε (f ⊗ h) = f 1 * ε h`, the product of the counit
`Hopf.Dual.counit` of the dual and the counit of `H`.

See more: egno-tensor-categories p.182 -/
def counit : Carrier k H →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap ∘ₗ
    TensorProduct.map (Dual.counit k H) (Coalgebra.counit (R := k) (A := H))

/-- The antipode of the Drinfeld double: `S (f ⊗ h) = (1 ⊗ S h) (f ∘ S⁻¹ ⊗ 1)`, a product in
the double. It reverses products, restricts to the antipode of `H`, and on the dual it is
`f ↦ f ∘ S⁻¹`, the antipode of the dual with the opposite coproduct.

See more: egno-tensor-categories p.182
See more: egno-tensor-categories p.181 -/
def antipode : Carrier k H →ₗ[k] Carrier k H :=
  TensorProduct.lift (mul k H) ∘ₗ
    (TensorProduct.comm k (Carrier k H) (Carrier k H)).toLinearMap ∘ₗ
    TensorProduct.map
      (inl k H ∘ₗ (Dual.linearEquiv k H).symm.toLinearMap ∘ₗ (antipodeInv k H).dualMap ∘ₗ
        (Dual.linearEquiv k H).toLinearMap)
      (inr k H ∘ₗ HopfAlgebra.antipode k)

end Structure

end DrinfeldDouble

end Hopf
