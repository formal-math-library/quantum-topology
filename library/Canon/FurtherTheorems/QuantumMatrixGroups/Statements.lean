/-
Statements: the quantum special linear group is a coquasitriangular Hopf algebra for every
non-zero parameter.
-/
import Canon.Hopf.FRT.Classical.Quotient
import Canon.FurtherTheorems.QuantumMatrixGroups.Convolution
import Canon.RingTheory.Bialgebra.Coquasitriangular
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Coalgebra.Quotient
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# The quantum special linear group at every parameter

The quotient of the quantum matrix bialgebra by the relation that its quantum determinant is `1`
is a Hopf algebra, also at a root of unity, and a root of the parameter gives it a
coquasitriangular form.
-/

open ClassicalSeries TensorProduct

namespace FurtherTheorems

/-- **`SL_n^q` is a Hopf algebra for every non-zero `q`.** Let `n ≥ 2` and let `q` be a non-zero
complex number, possibly a root of unity. The quantum matrix bialgebra `M_n^q` has exactly one
quantum determinant `D`. It is central, and `D - 1` generates a bi-ideal: the two-sided ideal is a
coideal. The quotient `SL_n^q` is a Hopf algebra, for the structure that makes the quotient map
from `M_n^q` a map of bialgebras.

Catalogue: qt-thm-w-part-frt-quantum-matrix-groups-1
See more: douglas-quantum-traces-sl p.48
Convention: `M_n^q` is the FRT bialgebra of the type `A` matrix at `q⁻¹`, which has the relations of the cited page. -/
theorem exists_hopfAlgebra_quantumSL {n : ℕ} (hn : 2 ≤ n) (q : ℂˣ) :
    (∃! D, A.IsQuantumDeterminant n q⁻¹ D) ∧
      (∀ D, A.IsQuantumDeterminant n q⁻¹ D →
        D ∈ Subalgebra.center ℂ (FRTBialgebra (A.rMatrix n q⁻¹)) ∧
          ((TwoSidedIdeal.span {D - 1}).asIdeal.restrictScalars ℂ).IsCoideal) ∧
      ∃ (H : HopfAlgCat.{0} ℂ) (e : A.CoordinateAlgebra n q⁻¹ ≃ₐ[ℂ] H)
        (π : FRTBialgebra (A.rMatrix n q⁻¹) →ₐc[ℂ] H),
        ∀ i j, π (FRTBialgebra.gen (A.rMatrix n q⁻¹) i j) =
          e (CoordinateAlgebra.gen A n q⁻¹ i j) := sorry

/-- **`SL_n^q` is cobraided.** Let `n ≥ 2`, let `q` be a non-zero complex number and let `c` be an
`n`-th root of it. On the Hopf algebra `SL_n^q` there is exactly one pair of bilinear forms `r` and
`r̄` such that `r` is coquasitriangular, `r̄` is its inverse for the convolution product, and the
values on the generators `T k l` (row `k`, column `l`) are

* `r (T k k) (T k k) = c⁻¹ q` and `r̄ (T k k) (T k k) = c q⁻¹`;
* `r (T k k) (T m m) = c⁻¹` and `r̄ (T k k) (T m m) = c` for `k ≠ m`;
* `r (T k l) (T l k) = c⁻¹ (q - q⁻¹)` and `r̄ (T k l) (T l k) = c (q⁻¹ - q)` for `k < l`;
* `0` on all other pairs of generators.

For `n = 2` and `c = A` this is the form of the cited survey, with the matrix `R` of the Kauffman
bracket.

Catalogue: qt-thm-w-part-frt-quantum-matrix-groups-2
See more: korinman-stated-skein-survey p.9
See more: douglas-quantum-traces-sl p.49
Convention: `M_n^q` is the FRT bialgebra of the type `A` matrix at `q⁻¹`, which has the relations of the cited page. -/
theorem existsUnique_isCoquasitriangular_quantumSL {n : ℕ} (hn : 2 ≤ n) (q c : ℂˣ)
    (hc : c ^ n = q) :
    let value := fun (t : ℂˣ) (k l m p : Fin n) =>
      (if k = l ∧ m = p then if k = m then (t : ℂ) else 1 else 0) +
        if k < l ∧ m = l ∧ p = k then (t : ℂ) - ↑t⁻¹ else 0
    ∃ (H : HopfAlgCat.{0} ℂ) (e : A.CoordinateAlgebra n q⁻¹ ≃ₐ[ℂ] H)
      (π : FRTBialgebra (A.rMatrix n q⁻¹) →ₐc[ℂ] H),
      (∀ i j, π (FRTBialgebra.gen (A.rMatrix n q⁻¹) i j) =
        e (CoordinateAlgebra.gen A n q⁻¹ i j)) ∧
      ∃! r : (H →ₗ[ℂ] H →ₗ[ℂ] ℂ) × (H →ₗ[ℂ] H →ₗ[ℂ] ℂ),
        HopfAlgebra.IsCoquasitriangular r.1 ∧
        convolution (lift r.1) (lift r.2) = Coalgebra.counit ∧
        convolution (lift r.2) (lift r.1) = Coalgebra.counit ∧
        ∀ k l m p,
          r.1 (e (CoordinateAlgebra.gen A n q⁻¹ k l)) (e (CoordinateAlgebra.gen A n q⁻¹ m p)) =
              ↑c⁻¹ * value q k l m p ∧
            r.2 (e (CoordinateAlgebra.gen A n q⁻¹ k l)) (e (CoordinateAlgebra.gen A n q⁻¹ m p)) =
              ↑c * value q⁻¹ k l m p := sorry

end FurtherTheorems
