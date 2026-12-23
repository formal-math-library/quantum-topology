import Canon.Cluster.Scattering.Diagram

/-!
# The order of the terms in a scattering diagram

In a scattering diagram only finitely many walls are non-trivial to each order, where the order is
measured by the sum of the entries of a vector of `N⁺`.  Any other linear function `d` on the
lattice `N` which is positive on `N⁺` measures it as well: a set of walls satisfies the condition
for `d` exactly when it satisfies it for the sum of the entries, so that the diagrams do not depend
on the choice of `d`.

## Main results

* `Checks.ScatteringOrder.finite_iff`: the conditions for `d` and for the sum of the entries are
  equivalent.
* `Checks.ScatteringOrder.exists_walls_eq_iff`: the sets of walls of scattering diagrams are those
  with the condition for `d`.
-/

namespace Checks.ScatteringOrder

open Cluster

variable {ι : Type*} {ex : Finset ι}

/-- The value of a linear function on the vector of `N` with the entries `n`. -/
theorem apply_wallNormal [DecidableEq ι] (d : (ι → ℤ) →+ ℤ) (n : ex →₀ ℕ) :
    d (wallNormal n) = ∑ j : ex, n j * d (Pi.single (j : ι) 1) := by
  have h : wallNormal n = ∑ j : ex, n j • (Pi.single (j : ι) 1 : ι → ℤ) := by
    ext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ ex
    · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => ?_) (by simp)]
      · simpa [wallNormal] using
          Subtype.val_injective.extend_apply (fun j : ex => (n j : ℤ)) 0 ⟨i, hi⟩
      · have hne : i ≠ (j : ι) := fun h => hj (Subtype.ext h.symm)
        simp [hne]
    · rw [Finset.sum_eq_zero (fun j _ => ?_)]
      · exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ j.2)
      · have hne : i ≠ (j : ι) := fun h => hi (h ▸ j.2)
        simp [hne]
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_nsmul, nsmul_eq_mul]

/-- A linear function which is positive on `N⁺` lies between the sum of the entries and a multiple
of this sum. -/
theorem exists_degree_le_and_le (d : (ι → ℤ) →+ ℤ)
    (hd : ∀ n : ex →₀ ℕ, n ≠ 0 → 0 < d (wallNormal n)) :
    ∃ C : ℕ, ∀ n : ex →₀ ℕ, (n.degree : ℤ) ≤ d (wallNormal n) ∧
      d (wallNormal n) ≤ C * n.degree := by
  classical
  have hone : ∀ j : ex, 1 ≤ d (Pi.single (j : ι) 1) := fun j => by
    have h := hd (Finsupp.single j 1) (by simp)
    rw [apply_wallNormal, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)] at h
    exact Int.add_one_le_iff.2 (by simpa using h)
  refine ⟨(∑ j : ex, d (Pi.single (j : ι) 1)).toNat, fun n => ?_⟩
  have hsum : (n.degree : ℤ) = ∑ j : ex, (n j : ℤ) := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  have hnonneg : 0 ≤ ∑ j : ex, d (Pi.single (j : ι) 1) :=
    Finset.sum_nonneg fun j _ => zero_le_one.trans (hone j)
  rw [apply_wallNormal, hsum, Int.toNat_of_nonneg hnonneg, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun j _ => le_mul_of_one_le_right (by simp) (hone j),
    Finset.sum_le_sum fun j _ => ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j : ex =>
    d (Pi.single (j : ι) 1)) (fun i _ => zero_le_one.trans (hone i)) (Finset.mem_univ j)) (by simp)

variable [Fintype ι] {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The wall function of `W` is not `1` modulo the terms on whose exponent the function `d` is
greater than `N`. -/
def NontrivialFor (d : (ι → ℤ) →+ ℤ) (W : Wall B k) (N : ℕ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ j * d (wallNormal W.normal) ≤ N ∧ PowerSeries.coeff j W.series ≠ 0

/-- Finitely many walls of a set are non-trivial to each order for a linear function `d` which is
positive on `N⁺` exactly when this holds for the sum of the entries. -/
theorem finite_iff (d : (ι → ℤ) →+ ℤ) (hd : ∀ n : ex →₀ ℕ, n ≠ 0 → 0 < d (wallNormal n))
    (S : Set (Wall B k)) :
    (∀ N, {W | W ∈ S ∧ NontrivialFor d W N}.Finite) ↔
      ∀ N, {W | W ∈ S ∧ W.NontrivialAt N}.Finite := by
  obtain ⟨C, hC⟩ := exists_degree_le_and_le d hd
  refine ⟨fun h N => (h (C * N)).subset ?_, fun h N => (h N).subset ?_⟩
  · rintro W ⟨hW, j, hj, hjN, hcoeff⟩
    refine ⟨hW, j, hj, ?_, hcoeff⟩
    calc (j : ℤ) * d (wallNormal W.normal) ≤ j * (C * W.normal.degree) :=
          mul_le_mul_of_nonneg_left (hC _).2 (by simp)
      _ = C * (j * W.normal.degree : ℕ) := by push_cast; ring
      _ ≤ C * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hjN) (by simp)
      _ = (C * N : ℕ) := by push_cast; rfl
  · rintro W ⟨hW, j, hj, hjN, hcoeff⟩
    refine ⟨hW, j, hj, ?_, hcoeff⟩
    have h : (j : ℤ) * W.normal.degree ≤ N :=
      (mul_le_mul_of_nonneg_left (hC W.normal).1 (by simp)).trans hjN
    exact_mod_cast h

/-- The sets of walls of scattering diagrams are those of which finitely many are non-trivial to
each order, for any linear function which is positive on `N⁺`. -/
theorem exists_walls_eq_iff (d : (ι → ℤ) →+ ℤ)
    (hd : ∀ n : ex →₀ ℕ, n ≠ 0 → 0 < d (wallNormal n)) (S : Set (Wall B k)) :
    (∃ 𝔇 : ScatteringDiagram B k, 𝔇.walls = S) ↔
      ∀ N, {W | W ∈ S ∧ NontrivialFor d W N}.Finite := by
  rw [finite_iff d hd]
  exact ⟨fun ⟨𝔇, h⟩ => h ▸ 𝔇.finite_nontrivialAt, fun h => ⟨⟨S, h⟩, rfl⟩⟩

end Checks.ScatteringOrder
