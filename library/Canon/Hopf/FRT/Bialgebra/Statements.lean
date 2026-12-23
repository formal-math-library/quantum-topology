/-
Statement on the coquasitriangular structure of an FRT bialgebra.
-/
import Canon.Hopf.FRT.Bialgebra
import Canon.RingTheory.Bialgebra.Coquasitriangular
import Canon.YangBaxter.QuantumEquation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The FRT bialgebra of a Yang–Baxter solution: statement

For an invertible solution of the quantum Yang–Baxter equation on `kⁿ ⊗ kⁿ`, the FRT bialgebra
has exactly one coquasitriangular form whose values on two generators are the matrix entries.
-/

open scoped TensorProduct

universe u

namespace FRTBialgebra

variable {k : Type u} [Field k]

/-- For an invertible solution `R` of the quantum Yang–Baxter equation on `kⁿ ⊗ kⁿ`, with matrix
`M` in the standard basis, the bialgebra `FRTBialgebra M` has exactly one coquasitriangular form
`r` with `r (t i j) (t c d) = M (i, c) (j, d)`.

First proved or stated (we believe): Majid (1990), Quasitriangular Hopf algebras and Yang–Baxter equations; Larson, Towber (1991), Two dual classes of bialgebras related to the concepts of "quantum group" and "quantum Lie algebra".
See more: korinman-stated-skein-survey p.9
Catalogue: qt-thm-w-the-frt-bialgebra-of-an-invertible-yangbaxter-so -/
theorem existsUnique_isCoquasitriangular {n : ℕ} (hn : 1 ≤ n)
    (R : Module.End k ((Fin n → k) ⊗[k] (Fin n → k))) (hR : IsUnit R)
    (hYB : IsQuantumYangBaxter R) :
    let e := (Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n))
    let M : Matrix (Fin n × Fin n) (Fin n × Fin n) k := LinearMap.toMatrix e e R
    ∃! r : FRTBialgebra M →ₗ[k] FRTBialgebra M →ₗ[k] k,
      HopfAlgebra.IsCoquasitriangular r ∧
        ∀ i j c d, r (gen M i j) (gen M c d) = M (i, c) (j, d) := by
  sorry

end FRTBialgebra
