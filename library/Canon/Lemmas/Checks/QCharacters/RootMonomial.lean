import Canon.QuantumGroup.QuantumAffineQCharacter
import Mathlib.Tactic.IntervalCases

/-!
# The printed formula for the monomial `A`

Frenkel and Mukhin write `A_{i,a}` with one product over the neighbours `j` for each value of the
Cartan integer `C_{ji}`, with powers of `q` and not of `q_j`.  For a diagram whose symmetrisers are
`1` at the nodes with `C_{ji} < -1`, as for coprime symmetrisers in finite type, the monomial
`aExponent` is that one.

## Main statement

* `Checks.aExponent_eq_printed`
-/

open QuantumGroup QuantumGroup.QuantumAffine Finsupp

namespace Checks

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The monomial `A_{i,a}` as printed**: the two variables at the node `i`, over the variable
`Y_{j,a}` for `C_{ji} = -1`, over `Y_{j,aq}`, `Y_{j,aq⁻¹}` for `C_{ji} = -2`, and over `Y_{j,aq²}`,
`Y_{j,a}`, `Y_{j,aq⁻²}` for `C_{ji} = -3`. -/
theorem aExponent_eq_printed (C : CartanDatum I) (q a : ℂˣ) (i : I)
    (h3 : ∀ j, -3 ≤ C.cartan j i) (hd : ∀ j, C.cartan j i < -1 → C.d j = 1) :
    aExponent C q i a =
      single (i, a * qPow C q i) 1 + single (i, a * (qPow C q i)⁻¹) 1 -
        ∑ j with C.cartan j i = -1, single (j, a) 1 -
        ∑ j with C.cartan j i = -2, (single (j, a * q) 1 + single (j, a * q⁻¹) 1) -
        ∑ j with C.cartan j i = -3,
          (single (j, a * q ^ 2) 1 + single (j, a) 1 + single (j, a * (q ^ 2)⁻¹) 1) := by
  have key : ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.range (-C.cartan j i).toNat,
      single (j, a * (q ^ C.d j) ^ (2 * (k : ℤ) + 1 - (-C.cartan j i).toNat)) (1 : ℤ) =
      ∑ j with C.cartan j i = -1, single (j, a) 1 +
        ∑ j with C.cartan j i = -2, (single (j, a * q) 1 + single (j, a * q⁻¹) 1) +
        ∑ j with C.cartan j i = -3,
          (single (j, a * q ^ 2) 1 + single (j, a) 1 + single (j, a * (q ^ 2)⁻¹) 1) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine (Finset.sum_subset (Finset.erase_subset i _) fun j _ hj => ?_).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    · obtain rfl : j = i := by simpa using hj
      simp [C.cartan_diag]
    · rcases eq_or_ne j i with rfl | hji
      · simp [C.cartan_diag]
      · have h0 := C.cartan_nonpos j i hji
        have h3 := h3 j
        have hd := hd j
        generalize C.cartan j i = c at h0 h3 hd
        interval_cases c
        · simp [hd (by norm_num), Finset.sum_range_succ, zpow_neg]
          abel
        · simp [hd (by norm_num), Finset.sum_range_succ, zpow_neg, add_comm]
        · simp
        · simp
  rw [aExponent, QuantumAffine.rootExponent, key]
  simp only [qPow]
  abel

end Checks
