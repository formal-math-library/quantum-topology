import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Khovanov's Frobenius algebra

Khovanov's link homology is built from the rank two algebra `A = R[X]/(X²)`, which is Mathlib's
ring of dual numbers `R[ε]` (the generator `X` is `ε`; in Bar-Natan's notation `v₊ = 1` and
`v₋ = ε`).  The product of `R[ε]` is the map `m` of the theory.  This file adds the two maps that
make `A` a Frobenius algebra: the comultiplication `KhovanovB.comul` and the trace
`KhovanovB.counit`.

The coalgebra laws, the Frobenius law and the bundled `Coalgebra` structure are in
`Canon.Lemmas.Khovanov.Frobenius`.

## Main definitions

* `KhovanovB.comul R : R[ε] →ₗ[R] R[ε] ⊗[R] R[ε]`, `1 ↦ 1 ⊗ ε + ε ⊗ 1`, `ε ↦ ε ⊗ ε`.
* `KhovanovB.counit R : R[ε] →ₗ[R] R`, `1 ↦ 0`, `ε ↦ 1`.
-/

open scoped TensorProduct DualNumber

namespace KhovanovB

variable (R : Type*) [CommRing R]

/-- The comultiplication `Δ : A → A ⊗ A` of Khovanov's Frobenius algebra `A = R[ε]`, the `R`-linear
map with `Δ 1 = 1 ⊗ ε + ε ⊗ 1` and `Δ ε = ε ⊗ ε`; on a general element
`Δ (a + b ε) = a (1 ⊗ ε + ε ⊗ 1) + b (ε ⊗ ε)`.

See more: khovanov-functor-valued-tangles p.8
See more: bar-natan-khovanov-2002 p.7 -/
noncomputable def comul : R[ε] →ₗ[R] R[ε] ⊗[R] R[ε] :=
  (TrivSqZeroExt.fstHom R R R).toLinearMap.smulRight ((1 : R[ε]) ⊗ₜ[R] ε + ε ⊗ₜ[R] 1) +
    (TrivSqZeroExt.sndHom R R).smulRight ((ε : R[ε]) ⊗ₜ[R] ε)

/-- The trace (counit) `A → R` of Khovanov's Frobenius algebra `A = R[ε]`: the `R`-linear map
with `1 ↦ 0` and `ε ↦ 1`, that is `a + b ε ↦ b`.

See more: khovanov-functor-valued-tangles p.8
See more: bar-natan-khovanov-2002 p.8 -/
def counit : R[ε] →ₗ[R] R :=
  TrivSqZeroExt.sndHom R R

end KhovanovB
