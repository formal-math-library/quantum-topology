/-
Quantum moment maps.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra

/-!
# Quantum moment maps

A quantum moment map makes the action of a Hopf algebra `H` on an algebra inner. It is defined on
an algebra `H'` on which `H` acts and coacts, such as `H` itself or its locally finite part with the
adjoint action and the coproduct.

## Main definitions

* `FurtherTheory.IsQuantumMomentMap`: the quantum moment maps from `H'` to an `H`-module algebra.
-/

universe u v w x

open TensorProduct

namespace FurtherTheory

variable {k : Type u} {H : Type v} {H' : Type w} {A : Type x} [CommRing k] [Ring H]
  [HopfAlgebra k H] [Ring H'] [Algebra k H'] [Ring A] [Algebra k A]

/-- Let `H'` be a module algebra and a comodule algebra over a Hopf algebra `H`. An algebra map `μ`
from `H'` to an `H`-module algebra `A` is a **quantum moment map** if it is a map of `H`-modules and
`μ(x) a = (x₍₁₎ ▷ a) μ(x₍₂₎)` for `x` in `H'` and `a` in `A`, where `x₍₁₎ ⊗ x₍₂₎` in `H ⊗ H'` is the
coaction on `x`.

See more: ganev-jordan-safronov p.23 -/
structure IsQuantumMomentMap (δ : Bialgebra.ComoduleAlgebra k H H')
    (ad : Bialgebra.ModuleAlgebra k H H') (act : Bialgebra.ModuleAlgebra k H A) (μ : H' →ₐ[k] A) :
    Prop where
  /-- `μ` is a map of `H`-modules. -/
  map_act : ∀ (h : H) (x : H'), μ (ad.act h x) = act.act h (μ x)
  /-- `μ(x) a = (x₍₁₎ ▷ a) μ(x₍₂₎)`. -/
  mul_eq : ∀ (x : H') (a : A), μ x * a =
    LinearMap.mul' k A (TensorProduct.map (act.act.toLinearMap.flip a) μ.toLinearMap (δ.coact x))

end FurtherTheory
