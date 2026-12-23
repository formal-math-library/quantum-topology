import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeA.Normalised
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The diagonal basis of the box in type `A`

In type `A m` the traceless diagonal matrices `diag(1, …, 1, -(j + 1), 0, …)` span a sublattice of
the root lattice of index `m!`, prime to every prime above `m`.

## Main results

* `Canon.CartanDatum.TypeA.det_boxMatrix`
* `Canon.CartanDatum.TypeA.rootHom_boxMatrix_apply`
-/

noncomputable section

namespace Canon.CartanDatum.TypeA

open Matrix

/-- The coefficients at the simple roots of the diagonal matrices with `j + 1` ones and one
`-(j + 1)`, as the columns `j`. -/
def boxMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j => if i ≤ j then (i : ℤ) + 1 else 0

/-- The determinant is `m!`. -/
theorem det_boxMatrix (m : ℕ) : (boxMatrix m).det = (m.factorial : ℤ) := by
  have h : (boxMatrix m).IsUpperTriangular := fun i j (h : j < i) => if_neg (not_le.2 h)
  rw [Matrix.det_of_isUpperTriangular h]
  simp only [boxMatrix, le_refl, if_true]
  rw [Fin.prod_univ_eq_prod_range fun i : ℕ => (i : ℤ) + 1,
    ← Finset.prod_range_add_one_eq_factorial]
  push_cast
  rfl

/-- The determinant is prime to every prime above `m`. -/
theorem isCoprime_det_boxMatrix {m p : ℕ} (hp : p.Prime) (hm : m < p) :
    IsCoprime (boxMatrix m).det (p : ℤ) := by
  rw [det_boxMatrix, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.Prime.dvd_factorial hp]
  omega

/-- The fundamental coordinates of a combination of these diagonal matrices. -/
theorem rootHom_boxMatrix_apply {m : ℕ} (a : Fin m → ℤ) (i : Fin m) :
    (typeA m).weightLattice.rootHom (Finsupp.equivFunOnFinite.symm (boxMatrix m *ᵥ a)) i =
      a i * ((i : ℤ) + 2) -
        if _h : 0 < (i : ℕ) then a ⟨(i : ℕ) - 1, by omega⟩ * (i : ℕ) else 0 := by
  have hroot : ∀ x : Fin m → ℤ,
      (typeA m).weightLattice.rootHom (Finsupp.equivFunOnFinite.symm x) i =
        ∑ k, (typeA m).a i k * x k := fun x => by
    rw [RootDatum.rootHom, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [weightLattice, mul_comm]
  rw [hroot]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have hcol : ∀ j : Fin m, ∑ k, (typeA m).a i k * boxMatrix m k j =
      (if i = j then (i : ℤ) + 2 else 0) - if (j : ℕ) + 1 = i then (i : ℤ) else 0 := fun j => by
    refine (sum_a_mul (fun k => if k ≤ (j : ℕ) then (k : ℤ) + 1 else 0) i).trans ?_
    have := i.isLt
    have := j.isLt
    simp only [Fin.ext_iff]
    split_ifs <;> push_cast <;> omega
  simp only [hcol, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [mul_comm ((i : ℤ) + 2)]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin m)
      (fun b _ hb => if_neg fun e => hb (Fin.ext (by simp only; omega))) (by simp),
      if_pos (by simp only; omega), mul_comm]
  · exact Finset.sum_eq_zero fun b _ => if_neg (by omega)

end Canon.CartanDatum.TypeA

end
