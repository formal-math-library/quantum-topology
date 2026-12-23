/-
The parabolic inclusion of Khovanov–Lauda–Rouquier algebras.
-/
import Canon.KLR.Juxtaposition

/-!
# The parabolic inclusion of Khovanov–Lauda–Rouquier algebras

For `ν, ν' ∈ ℕ[I]` the parabolic inclusion is the homomorphism
`ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')` of Khovanov–Lauda–Rouquier algebras that is given on
diagrams by juxtaposition.

## Main definitions

* `KLRAlgebra.parabolicInclusion Q ν ν'`: the homomorphism `ι_{ν,ν'}`.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (ν ν' : Multiset I)

/-- The **parabolic inclusion** `ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')` of Khovanov–Lauda–Rouquier
algebras: the homomorphism of algebras, not required to preserve the unit, that is given on
diagrams by juxtaposition, a diagram of `R(ν)` being placed to the left of a diagram of
`R(ν')`. A dot or a crossing of the left factor keeps its position, and a dot or a crossing of
the right factor is moved `|ν|` strands to the right.

See more: khovanov-lauda-i p.31
See more: khovanov-lauda-i p.31
Convention: the ground ring is any commutative ring and `Q` any matrix of polynomials, which is wider than the field and the polynomials of a Cartan datum of the source. -/
noncomputable def parabolicInclusion :
    KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' →ₙₐ[k] KLRAlgebra Q (ν + ν') :=
  juxt Q ν ν'

end KLRAlgebra
