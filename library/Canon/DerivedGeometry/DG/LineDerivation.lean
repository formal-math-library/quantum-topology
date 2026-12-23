import Canon.DerivedGeometry.DG.Connection
import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The vector field `d/dx` of the affine line

A derivation of a commutative algebra gives a derivation of the dg algebra in degree zero; for
`k[x]` and the derivative this is the vector field of the line.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A derivation of a commutative algebra, as a derivation of degree zero of the dg algebra in
degree zero that it gives. -/
noncomputable def DGDerivation.ofDerivation {A : Type u} [CommRing A] [Algebra k A]
    (D : Derivation k A A) : DGDerivation (CommDGAlgCat.ofAlgebra k A) where
  toLinearMap := D.toLinearMap
  map_mem {n a} ha := by
    by_cases hn : n = 0
    · subst hn
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn ha, _root_.map_zero]
      exact zero_mem _
  map_mul a b := by
    show D (a * b) = D a * b + a * D b
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]
  map_d _ := _root_.map_zero _

variable (k) in
/-- The vector field `d/dx` of the affine line, as a derivation of the polynomial algebra in
degree zero.

See more: standard textbooks -/
noncomputable abbrev lineDerivation : DGDerivation (polynomialDGAlgebra k 1).1 :=
  DGDerivation.ofDerivation (MvPolynomial.pderiv 0)

end DerivedGeometry
