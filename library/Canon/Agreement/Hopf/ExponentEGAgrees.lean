import Canon.Agreement.Hopf.Integral
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The exponent of Etingof and Gelaki

Let `H` be a Hopf algebra whose antipode `S` is bijective.

* `RefAgreement.Hopf.twistedSweedlerPower R H hS n`: the map
  `h ↦ h₍₁₎ S⁻²(h₍₂₎) ⋯ S^{-2n+2}(h₍ₙ₎)`.
* `RefAgreement.Hopf.exponentEG R H hS`: the least `n > 0` for which that map is `h ↦ ε h • 1`,
  or `0` if there is none.
-/

open Coalgebra
open scoped TensorProduct

namespace RefAgreement.Hopf

variable (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- The `n`-th Sweedler power twisted by the inverse square of a bijective antipode `S`: the
composite `m_n ∘ (id ⊗ S⁻² ⊗ ⋯ ⊗ S^{-2n+2}) ∘ Δ_n` of the iterated coproduct, the tensor product of
the maps `S^{-2i}`, `i < n`, and the product of the `n` factors in their order. For `n = 0` it is
`h ↦ ε h • 1`. -/
noncomputable def twistedSweedlerPower
    (hS : Function.Bijective (HopfAlgebra.antipode R (A := H))) (n : ℕ) : H →ₗ[R] H :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin R n H) ∘ₗ
    PiTensorProduct.map (fun i : Fin n =>
      ((LinearEquiv.ofBijective (HopfAlgebra.antipode R (A := H)) hS).symm.toLinearMap ^
        (2 * (i : ℕ)) : H →ₗ[R] H)) ∘ₗ
    iterComul R H n

/-- The exponent of Etingof and Gelaki of a Hopf algebra with bijective antipode `S`: the least
positive `n` with `∑ h₍₁₎ S⁻²(h₍₂₎) ⋯ S^{-2n+2}(h₍ₙ₎) = ε h • 1` for every `h`. When no such `n`
exists it is `0`, standing for infinity.

See more: etingof-gelaki-exponent-finite-dimensional p.2
Convention: the bijectivity of the antipode, needed to form `S⁻²`, is an argument, so no finite dimension is asked for; any commutative semiring of scalars; infinity is recorded as `0`. -/
noncomputable def exponentEG
    (hS : Function.Bijective (HopfAlgebra.antipode R (A := H))) : ℕ :=
  sInf {n : ℕ | 0 < n ∧
    ∀ h : H, twistedSweedlerPower R H hS n h = counit (R := R) h • (1 : H)}

end RefAgreement.Hopf
