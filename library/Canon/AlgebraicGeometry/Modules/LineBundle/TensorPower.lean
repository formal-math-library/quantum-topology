import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.PicardGroup

universe u v

open scoped TensorProduct

namespace Module.Invertible

variable (R : Type u) (L : Type v) [CommSemiring R] [AddCommMonoid L] [Module R L]

/-- The `n`-th tensor power `L^{⊗n}` of an invertible `R`-module `L`, for `n ∈ ℤ`: the
module `L^{⊗ n⁺} ⊗_R (Lᵛ)^{⊗ n⁻}`, where `n⁺ = max(n, 0)`, `n⁻ = max(-n, 0)` and
`Lᵛ = Hom_R(L, R)` is the dual. It is `L^{⊗n}` (up to the unit isomorphism `– ⊗ R ≅ –`) for
`n ≥ 0` and `(Lᵛ)^{⊗|n|}` (up to `R ⊗ – ≅ –`) for `n < 0`, extending the tensor power to
negative exponents through the dual; `L^{⊗0} = R ⊗ R ≅ R`. This is the invertible sheaf
`L^n` of the source on an affine scheme `Spec R`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques, Bourbaki 355, Notations.
Catalogue: nt-not-tensor-power-of-a-line-bundle. -/
abbrev TensorZPow [Module.Invertible R L] (n : ℤ) : Type (max u v) :=
  TensorProduct R (TensorPower R n.toNat L) (TensorPower R (-n).toNat (Module.Dual R L))

/-- Notation `L ^⊗[R] n` for the `n`-th tensor power `L^{⊗n}`, `n ∈ ℤ`, of an invertible
`R`-module `L` (the source's `L^n`).
See more: Deligne, Formes modulaires et représentations ℓ-adiques, Bourbaki 355, Notations.
Catalogue: nt-not-tensor-power-of-a-line-bundle. -/
scoped notation:75 L:76 " ^⊗[" R "] " n:76 => TensorZPow R L n

end Module.Invertible
