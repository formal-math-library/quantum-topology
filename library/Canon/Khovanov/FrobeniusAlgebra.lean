/-
Khovanov's Frobenius algebra, with its four structure maps.
-/
import Canon.Frobenius.Category
import Canon.Khovanov.Frobenius
import Canon.Lemmas.Khovanov.FrobeniusLaw

/-!
# Khovanov's Frobenius algebra

Khovanov's Frobenius algebra is the rank two algebra `A = R[X]/(X²)` with a comultiplication and a
counit.  The algebra is Mathlib's ring of dual numbers `R[ε]`, with basis `1, ε` and `ε * ε = 0`;
its product and unit are the maps `m` and `ι` of the theory.  Together with the comultiplication
`KhovanovB.comul` and the counit `KhovanovB.counit` it is a commutative Frobenius algebra over
`R`, and this file defines it as such.

## Main definitions

* `KhovanovB.frobeniusAlgebra R`: the commutative Frobenius algebra `(R[ε], m, ι, Δ, ε)`.
-/

open scoped TensorProduct DualNumber

namespace KhovanovB

variable (R : Type*) [CommRing R]

/-- Khovanov's Frobenius algebra `A`, with its four structure maps: the algebra `R[ε]` of dual
numbers, free over `R` on `1` and `ε` with `ε * ε = 0`, whose product and unit are the maps `m`
and `ι`, together with the comultiplication `KhovanovB.comul` (`Δ 1 = 1 ⊗ ε + ε ⊗ 1`,
`Δ ε = ε ⊗ ε`) and the counit `KhovanovB.counit` (`1 ↦ 0`, `ε ↦ 1`).  The four maps satisfy the
laws of a commutative Frobenius algebra, and `A` is given as an object of the category of
commutative Frobenius algebras over `R`.

See more: rasmussen-slice-genus p.3
See more: bar-natan-khovanov-2002 p.8
See more: bar-natan-khovanov-2002 p.7
See more: rasmussen-slice-genus p.3
See more: bar-natan-khovanov-2002 p.8
Convention: the ground ring `R` is any commutative ring, the source's rationals being the case `R = ℚ`; the basis `1, x` of the source is the basis `1, ε` of Mathlib's dual numbers over `R`, whose product and unit are `m` and `ι`. -/
noncomputable def frobeniusAlgebra : CommFrobAlgCat R :=
  letI : Coalgebra R R[ε] :=
    { comul := comul R
      counit := counit R
      coassoc := comul_coassoc R
      rTensor_counit_comp_comul := counit_rTensor_comul R
      lTensor_counit_comp_comul := counit_lTensor_comul R }
  { carrier := R[ε]
    frobenius := frobeniusAlgebra_coalgebra R }

end KhovanovB
