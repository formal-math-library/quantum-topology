/-
The finiteness condition on scattering diagrams does not depend on the degree function.
-/
import Canon.Cluster.Scattering.Diagram

/-!
# The degree function of a scattering diagram

## Main results

* `Cluster.ScatteringDiagram.exists_walls_eq_iff`: the sets of walls of the scattering diagrams can
  be described with any linear function that is positive on `N⁺`.
-/

namespace Cluster.ScatteringDiagram

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- **Any degree function defines the scattering diagrams.** Let `d` be a linear function that is
positive on `N⁺`. A set of walls is the set of walls of a scattering diagram exactly when, for every
`N`, only finitely many of its wall functions are not `1` modulo the terms of degree greater than
`N`, the monomial `X ^ j` of the wall with normal `n₀` having the degree `j * d(n₀)`. -/
theorem exists_walls_eq_iff (d : (ex →₀ ℕ) →+ ℤ) (hd : ∀ n, n ≠ 0 → 0 < d n)
    {S : Set (Wall B k)} : (∃ D : ScatteringDiagram B k, D.walls = S) ↔
      ∀ N : ℕ, {W | W ∈ S ∧ ∃ j : ℕ, 0 < j ∧ j * d W.normal ≤ N ∧
        PowerSeries.coeff j W.series ≠ 0}.Finite := by
  have hsum : ∀ n : ex →₀ ℕ, d n = ∑ i, (n i : ℤ) * d (Finsupp.single i 1) := fun n => by
    conv_lhs => rw [← Finsupp.univ_sum_single n, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nsmul_eq_mul, ← map_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hdeg : ∀ n : ex →₀ ℕ, (n.degree : ℤ) ≤ d n := fun n => by
    rw [hsum, Finsupp.degree_eq_sum, Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (Nat.cast_nonneg _)
      (hd _ (Finsupp.single_ne_zero.2 one_ne_zero))
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ n : ex →₀ ℕ, d n ≤ C * n.degree := by
    refine ⟨(∑ i, d (Finsupp.single i 1)).toNat, fun n => ?_⟩
    have h0 : ∀ i, 0 ≤ d (Finsupp.single i 1) := fun i =>
      (hd _ (Finsupp.single_ne_zero.2 one_ne_zero)).le
    rw [hsum, Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => h0 i), Finsupp.degree_eq_sum,
      Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i))
      (Nat.cast_nonneg _)
  refine ⟨?_, fun h => ⟨⟨S, fun N => (h (C * N)).subset ?_⟩, rfl⟩⟩
  · rintro ⟨D, rfl⟩ N
    refine (D.finite_nontrivialAt N).subset fun W ⟨hW, j, hj, hN, hc⟩ => ⟨hW, j, hj, ?_, hc⟩
    exact_mod_cast (mul_le_mul_of_nonneg_left (hdeg _) (Nat.cast_nonneg j)).trans hN
  · rintro W ⟨hW, j, hj, hN, hc⟩
    refine ⟨hW, j, hj, ?_, hc⟩
    calc (j : ℤ) * d W.normal ≤ j * (C * W.normal.degree) :=
          mul_le_mul_of_nonneg_left (hC _) (Nat.cast_nonneg j)
      _ = C * (j * W.normal.degree : ℕ) := by push_cast; ring
      _ ≤ (C * N : ℕ) := by exact_mod_cast Nat.mul_le_mul_left C hN

end Cluster.ScatteringDiagram
