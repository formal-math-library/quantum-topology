/-
The dual of a finite free bialgebra or Hopf algebra: the dual algebra, and the coproduct,
counit and antipode transposed from the product, unit and antipode.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.LinearAlgebra.Contraction

/-!
# The dual of a finite free Hopf algebra: structure maps

Let `H` be a bialgebra over a commutative (semi)ring `R` which is finite and free as an
`R`-module, for instance a finite-dimensional bialgebra over a field. The linear dual `H*` is
again a bialgebra, and a Hopf algebra when `H` is one; its structure maps are the transposes of
those of `H`. This file defines the carrier and the maps.

* `Hopf.Dual R H`: the linear forms on `H`, as Mathlib's convolution algebra
  `WithConv (H →ₗ[R] R)`. So `(f * g) x = ∑ f x₁ * g x₂` and `1` is the counit of `H`.
* `Hopf.Dual.comul R H`: the coproduct `Δ` of `H*`, the unique linear map with
  `⟨Δ f, x ⊗ y⟩ = f (x * y)`, where `⟨f ⊗ g, x ⊗ y⟩ = f x * g y`.
* `Hopf.Dual.counit R H`: the counit `f ↦ f 1` of `H*`.
* `Hopf.Dual.antipode R H`: the antipode `f ↦ f ∘ S` of `H*`.
-/

open TensorProduct

namespace Hopf

/-- The linear dual `H*` of an `R`-module `H`: the `R`-linear forms on `H`. It is the type
`WithConv (H →ₗ[R] R)`, on which Mathlib puts the convolution product as soon as `H` is a
coalgebra: `(f * g) x = ∑ f x₁ * g x₂` for `Δ x = ∑ x₁ ⊗ x₂`, with unit the counit of `H`.
With this product it is the dual algebra of the coalgebra `H`.

See more: loday-vallette-algebraic-operads p.26 -/
def Dual (R H : Type*) [CommSemiring R] [AddCommMonoid H] [Module R H] : Type _ :=
  WithConv (H →ₗ[R] R)

namespace Dual

section Module

variable (R H : Type*) [CommSemiring R] [AddCommMonoid H] [Module R H]

deriving instance AddCommMonoid, Module R for Dual R H

/-- The elements of the dual are the linear forms on `H`: the identification of `Hopf.Dual R H`
with `H →ₗ[R] R`, as a linear equivalence. Its inverse turns a linear form into an element of the
dual. -/
def linearEquiv : Dual R H ≃ₗ[R] (H →ₗ[R] R) :=
  WithConv.linearEquiv R (H →ₗ[R] R)

instance instFunLike : FunLike (Dual R H) H R where
  coe f := linearEquiv R H f
  coe_injective _ _ h := (linearEquiv R H).injective (DFunLike.coe_injective h)

instance instLinearMapClass : LinearMapClass (Dual R H) R H R where
  map_add f := (linearEquiv R H f).map_add
  map_smulₛₗ f := (linearEquiv R H f).map_smul

instance instFree [Module.Free R H] [Module.Finite R H] : Module.Free R (Dual R H) :=
  Module.Free.of_equiv (linearEquiv R H).symm

instance instFinite [Module.Free R H] [Module.Finite R H] : Module.Finite R (Dual R H) :=
  Module.Finite.equiv (linearEquiv R H).symm

/-- The canonical map `H* ⊗ H* → (H ⊗ H)*`, under which `f ⊗ g` is the linear form
`x ⊗ y ↦ f x * g y`. -/
def dualDistrib : Dual R H ⊗[R] Dual R H →ₗ[R] Module.Dual R (H ⊗[R] H) :=
  TensorProduct.dualDistrib R H H ∘ₗ
    TensorProduct.map (linearEquiv R H).toLinearMap (linearEquiv R H).toLinearMap

/-- For a finite free module `H`, the canonical map `H* ⊗ H* → (H ⊗ H)*` is an isomorphism. -/
noncomputable def dualDistribEquiv [Module.Free R H] [Module.Finite R H] :
    Dual R H ⊗[R] Dual R H ≃ₗ[R] Module.Dual R (H ⊗[R] H) :=
  TensorProduct.congr (linearEquiv R H) (linearEquiv R H) ≪≫ₗ
    TensorProduct.dualDistribEquiv R H H

end Module

noncomputable section Coalgebra

variable (R H : Type*) [CommSemiring R] [AddCommMonoid H] [Module R H] [Coalgebra R H]

deriving instance Semiring, Algebra R for Dual R H

end Coalgebra

section AddCommGroup

variable (R H : Type*) [CommRing R] [AddCommMonoid H] [Module R H]

deriving instance AddCommGroup for Dual R H

end AddCommGroup

noncomputable section Ring

variable (R H : Type*) [CommRing R] [AddCommMonoid H] [Module R H] [Coalgebra R H]

deriving instance Ring for Dual R H

end Ring

variable (R H : Type*) [CommSemiring R]

section Algebra

variable [Semiring H] [Algebra R H]

/-- The counit of the dual of an algebra `H`: evaluation at the unit of `H`, `f ↦ f 1`. It is
the transpose of the unit map `R → H`.

See more: egno-tensor-categories p.110 -/
def counit : Dual R H →ₗ[R] R :=
  LinearMap.applyₗ (1 : H) ∘ₗ (linearEquiv R H).toLinearMap

/-- The coproduct of the dual of a finite free algebra `H`: the transpose
`f ↦ f ∘ (multiplication of H)` of the product, a linear form on `H ⊗ H`, read as an element of
`H* ⊗ H*` through the isomorphism `H* ⊗ H* ≃ (H ⊗ H)*` under which `f ⊗ g` is the form
`x ⊗ y ↦ f x * g y`. So `Δ f = ∑ f₁ ⊗ f₂` is determined by `f (x * y) = ∑ f₁ x * f₂ y`.

See more: loday-vallette-algebraic-operads p.26
See more: egno-tensor-categories p.110 -/
noncomputable def comul [Module.Free R H] [Module.Finite R H] :
    Dual R H →ₗ[R] Dual R H ⊗[R] Dual R H :=
  (dualDistribEquiv R H).symm.toLinearMap ∘ₗ (LinearMap.mul' R H).dualMap ∘ₗ
    (linearEquiv R H).toLinearMap

end Algebra

section HopfAlgebra

variable [Semiring H] [HopfAlgebra R H]

/-- The antipode of the dual of a Hopf algebra `H` with antipode `S`: the transpose
`f ↦ f ∘ S`.

See more: egno-tensor-categories p.111 -/
def antipode : Dual R H →ₗ[R] Dual R H :=
  (linearEquiv R H).symm.toLinearMap ∘ₗ (HopfAlgebra.antipode R (A := H)).dualMap ∘ₗ
    (linearEquiv R H).toLinearMap

end HopfAlgebra

end Dual

end Hopf
