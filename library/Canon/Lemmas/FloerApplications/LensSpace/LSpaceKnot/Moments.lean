/-
Torsion coefficients of an Euler sum read from the generators.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Torsion.Coefficients
import Canon.Lemmas.KnotFloer.PlusCone.TorsionSum
import Canon.Lemmas.FloerAnalysis.ALG.StaircaseCount

/-!
# Torsion coefficients of a knot complex

For the Euler sum of a knot complex the torsion coefficient `tₛ` is `Tₛ = ∑ ± max 0 (A - s)` for
`s ≥ 0`.  The drop `Tₛ - Tₛ₊₁` counts with sign the generators above `s`.

## Main results

* `FarFloer.LensSpace.torsionCoeff_eulerSum`, `FarFloer.LensSpace.torsionSum_sub_succ`.
-/

noncomputable section

open LaurentPolynomial KnotFloer KnotFloer.PlusCone HeegaardFloer

namespace FarFloer.LensSpace

open HeegaardFloer.IsKnotFilteredComplex (eulerSum)

variable {G : Type*} [Fintype G]

/-- The torsion coefficients of `∑ (-1) ^ M x T ^ A x`. -/
theorem torsionCoeff_eulerSum (M A : G → ℤ) (s : ℤ) :
    torsionCoeff (eulerSum M A) s = ∑ x, ((M x).negOnePow : ℤ) * max 0 (A x - |s|) := by
  rw [torsionCoeff, eulerSum, finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum,
    ← Finsupp.sum_finsetSum_index (by simp) (fun a b c => by ring)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [T, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), smul_eq_mul, mul_one, max_comm, mul_comm]

variable {C : KnotComplex G}

/-- From zero on the torsion coefficients are the torsion sums. -/
theorem torsionCoeff_eulerSum_of_nonneg {s : ℤ} (hs : 0 ≤ s) :
    torsionCoeff (eulerSum C.maslov C.alexander) s = torsionSum C s := by
  rw [torsionCoeff_eulerSum, torsionSum, finsum_eq_sum_of_fintype, abs_of_nonneg hs]

open FloerAnalysis in
/-- The drop of the torsion sums counts the generators above the level. -/
theorem torsionSum_sub_succ (h0 : (∑ x, ((C.maslov x).negOnePow : ℤ)) = 1) (s : ℤ) :
    torsionSum C s - torsionSum C (s + 1) =
      1 - levelSum C.maslov C.alexander (· ≤ s) := by
  classical
  rw [torsionSum, torsionSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, levelSum,
    Finset.sum_filter, ← Finset.sum_sub_distrib]
  conv_rhs => rw [← h0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rw [show max 0 (C.alexander x - s) = 0 by omega,
      show max 0 (C.alexander x - (s + 1)) = 0 by omega]
    ring
  · rw [show max 0 (C.alexander x - s) = C.alexander x - s by omega,
      show max 0 (C.alexander x - (s + 1)) = C.alexander x - s - 1 by omega]
    ring

end FarFloer.LensSpace

end
