/-
Integer combinations of fixed vectors of a rational vector space, in coordinates.
-/
import Canon.Lemmas.Complexity.NumberField.IntVec
import Canon.Lemmas.Complexity.PolyTime.Nat
import Mathlib.Tactic.LinearCombination

/-!
# Integer combinations of fixed vectors, in coordinates

The coordinates, in a basis of a rational vector space, of finitely many fixed vectors are
rational numbers with a common denominator `d`. So the coordinates of a combination of these
vectors with integer coefficients are integers over `d`, and they are combinations of the
coefficients with fixed integers.

* `Complexity.exists_polyTime_intVec_of_sum_zsmul`: if the coefficients are differences of
  natural numbers computed in polynomial time, the numerators are computed in polynomial time,
  as a family of pairs of natural numbers (`Complexity.IntVec`).
-/

namespace Complexity

variable {α : Type} [PCode α]

/-- **Integer combinations of fixed vectors, in coordinates.** Let `v j`, `j < M`, be vectors of
a rational vector space with a basis `b` of `n` vectors. There is a positive natural number `d`
such that, for natural numbers `P c j`, `Q c j` computed in polynomial time, the coordinates of
the combination of the `v j` with the integer coefficients `P c j - Q c j` are integers over
`d` that are computed, as differences of natural numbers, in polynomial time. -/
theorem exists_polyTime_intVec_of_sum_zsmul {n M : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis (Fin n) ℚ V) (v : Fin M → V) {P Q : α → Fin M → ℕ} (hP : PolyTime P)
    (hQ : PolyTime Q) :
    ∃ (d : ℕ) (a : α → IntVec n), d ≠ 0 ∧ PolyTime a ∧ ∀ c i,
      b.repr (∑ j, ((P c j : ℤ) - (Q c j : ℤ)) • v j) i =
        (((a c i).1 : ℚ) - ((a c i).2 : ℚ)) / d := by
  classical
  let r : Fin n → Fin M → ℚ := fun i j => b.repr (v j) i
  let d : ℕ := ∏ i, ∏ j, (r i j).den
  have hd : 0 < d := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (r i j).den_pos
  have hdvd : ∀ i j, (r i j).den ∣ d := fun i j =>
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (r i j).den) (Finset.mem_univ i))
  let Z : Fin n → Fin M → ℤ := fun i j => (r i j).num * ((d / (r i j).den : ℕ) : ℤ)
  have hZ : ∀ i j, (Z i j : ℚ) = d * r i j := by
    intro i j
    obtain ⟨e, he⟩ := hdvd i j
    have h₁ : d / (r i j).den = e := by
      rw [he]
      exact Nat.mul_div_cancel_left _ (r i j).den_pos
    have h₃ : (d : ℚ) = (r i j).den * e := by rw [he]; push_cast; ring
    simp only [Z, h₁]
    push_cast
    rw [h₃, mul_right_comm, Rat.den_mul_eq_num]
  have hZ' : ∀ i j, (((Z i j).toNat : ℚ) - ((-Z i j).toNat : ℚ)) = d * r i j := by
    intro i j
    have h := congrArg (Int.cast : ℤ → ℚ) (Int.toNat_sub_toNat_neg (Z i j))
    push_cast at h
    rw [h, hZ]
  refine ⟨d, fun c i => (∑ j, (P c j * (Z i j).toNat + Q c j * (-Z i j).toNat),
    ∑ j, (P c j * (-Z i j).toNat + Q c j * (Z i j).toNat)), hd.ne', ?_, fun c i => ?_⟩
  · refine PolyTime.pi fun i => PolyTime.prodMk ?_ ?_
    · exact PolyTime.finsetSum _ fun j _ =>
        ((hP.apply j).mul (polyTime_const _)).add ((hQ.apply j).mul (polyTime_const _))
    · exact PolyTime.finsetSum _ fun j _ =>
        ((hP.apply j).mul (polyTime_const _)).add ((hQ.apply j).mul (polyTime_const _))
  · have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, eq_div_iff hd']
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]
    have h := hZ' i j
    push_cast
    linear_combination (-((P c j : ℚ) - (Q c j : ℚ))) * h

end Complexity
