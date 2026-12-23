/-
The Drinfeld element of a quasitriangular Hopf algebra, as multiplication applied to the flipped
R-matrix with the antipode on its first leg.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The Drinfeld element `u = m ∘ (S ⊗ id)(R₂₁)`

For a Hopf algebra `H` over `k` with antipode `S` and a two-tensor `R = ∑ eᵢ ⊗ fᵢ` of `H ⊗ H`,
the element `u = ∑ S(fᵢ) eᵢ` is obtained by flipping `R`, applying `S` to the first leg and
multiplying.  When `R` is a universal R-matrix this is the Drinfeld element of the quasitriangular
Hopf algebra `(H, R)`.

## Main definitions

* `Hopf.drinfeldElementOfFlip k R`: the element `m ((S ⊗ id) R₂₁)` of `H`.
-/

open TensorProduct

namespace Hopf

variable (k : Type*) {H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- The Drinfeld element `u = m ∘ (S ⊗ id)(R₂₁)` of a two-tensor `R` of a Hopf algebra `H`:
flip the two legs of `R`, apply the antipode `S` to the first leg and multiply.  For
`R = ∑ eᵢ ⊗ fᵢ` it is `∑ S(fᵢ) eᵢ`.

See more: muger-subfactors-categories-ii p.55
See more: egno-tensor-categories p.232
Convention: The element is defined for every two-tensor `R` of a Hopf algebra over a commutative semiring, with no finiteness hypothesis. It is the source's Drinfeld element when `R` is the R-matrix of a quasitriangular Hopf algebra. -/
def drinfeldElementOfFlip (R : H ⊗[k] H) : H :=
  LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H (TensorProduct.comm k H H R))

end Hopf
