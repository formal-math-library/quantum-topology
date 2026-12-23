import Canon.HandleCalculus.Cosemisimple
import Canon.Hopf.Quasitriangular
import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Canon.RingTheory.HopfAlgebra.TwistedExponent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Statements: the exponent of a semisimple Hopf algebra over any field

Two theorems of Etingof and Gelaki: the exponent of a semisimple and cosemisimple Hopf algebra
divides the cube of the dimension, and that of a semisimple triangular Hopf algebra in
characteristic zero divides the dimension.
-/

open TensorProduct

namespace FurtherTheorems

/-- **The exponent of a semisimple and cosemisimple Hopf algebra.** Let `H` be a Hopf algebra of
finite dimension over a field of any characteristic, both semisimple and cosemisimple. Its antipode
is an involution, in particular bijective; the exponent of `H`, the least `n ≥ 1` for which
`h ↦ ∑ h₁ S⁻²(h₂) ⋯ S⁻²ⁿ⁺²(hₙ)` is `h ↦ ε h • 1`, is finite and is also the least `n ≥ 1` for which
`h ↦ ∑ h₁ h₂ ⋯ hₙ` is that map; and it divides the cube of the dimension of `H`.

Catalogue: qt-thm-w-part-hopf-exponent-conjecture-1
See more: etingof-gelaki-exponent-finite-dimensional p.5
Convention: an infinite exponent is recorded as `0`. -/
theorem exponent_dvd_finrank_cube {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] (hH : HandleCalculus.IsCosemisimple k H) :
    (∀ h : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k h) = h) ∧
      ∃ hS : Function.Bijective (HopfAlgebra.antipode k : H → H),
        0 < Hopf.twistedExponent k H hS ∧
          Hopf.twistedExponent k H hS = Hopf.exponent k H ∧
          Hopf.twistedExponent k H hS ∣ Module.finrank k H ^ 3 := sorry

/-- **The exponent of a semisimple triangular Hopf algebra.** Over a field of characteristic zero,
the exponent of a semisimple triangular Hopf algebra `(H, R)` of finite dimension is finite and
divides the dimension of `H`. As the antipode is an involution, the exponent defined with its
negative powers is the one defined by the Sweedler powers alone.

Catalogue: qt-thm-w-part-hopf-exponent-conjecture-2
See more: etingof-gelaki-exponent-finite-dimensional p.5
Convention: an infinite exponent is recorded as `0`. -/
theorem exponent_dvd_finrank_of_isTriangular {k H : Type*} [Field k] [CharZero k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H] (R : H ⊗[k] H)
    (hR : Hopf.IsTriangular k R) :
    ∃ hS : Function.Bijective (HopfAlgebra.antipode k : H → H),
      0 < Hopf.twistedExponent k H hS ∧
        Hopf.twistedExponent k H hS = Hopf.exponent k H ∧
        Hopf.twistedExponent k H hS ∣ Module.finrank k H := sorry

end FurtherTheorems
