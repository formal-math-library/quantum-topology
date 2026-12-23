import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# Powers of two lifts that differ by torsion

Two lifts of a power of a classical section differ on an overlap by a class that each of them
kills after enough multiplications.  Then all high powers of the two lifts agree, so that they
glue: this replaces obstruction theory along the Postnikov tower in lifting powers of a section
with affine nonvanishing locus to a derived scheme.
-/

namespace DerivedGeometry.PerfectStacks

variable {R : Type*} [CommRing R]

/-- If powers of `y` and of `u` kill `y - u`, then all high powers of `y` and of `u` agree. -/
lemma exists_forall_pow_eq_pow {y u : R} {r : ℕ} (hy : y ^ r * (y - u) = 0)
    (hu : u ^ r * (y - u) = 0) {n : ℕ} (hn : 2 * r ≤ n) : y ^ n = u ^ n := by
  refine sub_eq_zero.1 ?_
  rw [← geom_sum₂_mul y u n, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases le_or_gt r i with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    linear_combination (y ^ j * u ^ (n - 1 - (r + j))) * hy
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le
      (show r ≤ n - 1 - i by have := Finset.mem_range.1 hi; omega)
    rw [hj]
    linear_combination (y ^ i * u ^ j) * hu

end DerivedGeometry.PerfectStacks
