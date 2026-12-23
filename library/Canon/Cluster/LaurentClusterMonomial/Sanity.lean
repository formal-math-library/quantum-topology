import Canon.Cluster.LaurentClusterMonomial
import Canon.Cluster.ReachableClusters.Sanity
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Tests of cluster monomials with invertible frozen variables

They contain the cluster monomials of `Canon.Cluster.ReachableClusters` and are those when no label
is frozen.  In the example of type `A₁` with a frozen variable, at the values `x = 2` and `f = 5`,
they are the numbers `2 ^ a * 5 ^ b` and `3 ^ a * 5 ^ b` with `a` natural and `b` an integer.
On free variables, the seed of type `A₂` with one frozen variable gives monomials in twice-mutated
clusters and the two monomials of each exchange relation.
-/

namespace Cluster.LaurentClusterMonomialTest

open SkewSymmetrizableSeed Cluster.ReachableClustersTest

section General

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}

/-- Every cluster monomial is one. -/
theorem clusterMonomials_subset (S : (Fin m → F) × Matrix (Fin m) ex ℤ) :
    clusterMonomials S ⊆ laurentClusterMonomials S := by
  rintro z ⟨T, hT, a, rfl⟩
  exact ⟨T, hT, fun i => (a i : ℤ), fun i _ => Int.natCast_nonneg _, by simp⟩

/-- Without frozen labels these are the cluster monomials. -/
theorem eq_clusterMonomials_of_all_exchangeable
    (S : (Fin m → F) × Matrix (Fin m) (Finset.univ : Finset (Fin m)) ℤ) :
    laurentClusterMonomials S = clusterMonomials S := by
  refine Set.Subset.antisymm ?_ (clusterMonomials_subset S)
  rintro z ⟨T, hT, a, ha, rfl⟩
  refine ⟨T, hT, fun i => (a i).toNat, Finset.prod_congr rfl fun i _ => ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (ha i (Finset.mem_univ i))]

end General

/-- The values of type `A₁` with a frozen variable: the exponent of `5` is any integer. -/
theorem laurentClusterMonomials_seed :
    laurentClusterMonomials seed =
      {z | ∃ (a : ℕ) (b : ℤ), z = 2 ^ a * 5 ^ b ∨ z = 3 ^ a * 5 ^ b} := by
  ext z
  constructor
  · rintro ⟨T, hT, a, ha, rfl⟩
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (ha 0 (Finset.mem_singleton_self 0))
    refine ⟨c, a 1, ?_⟩
    rcases (reachable_seed_iff T).1 hT with rfl | rfl <;>
      simp [seed, seed', Fin.prod_univ_two, hc]
  · rintro ⟨a, b, rfl | rfl⟩
    · exact ⟨seed, .refl, ![(a : ℤ), b], fun i hi => by simp [Finset.mem_singleton.1 hi],
        by simp [seed, Fin.prod_univ_two]⟩
    · exact ⟨seed', (reachable_seed_iff _).2 (.inr rfl), ![(a : ℤ), b],
        fun i hi => by simp [Finset.mem_singleton.1 hi], by simp [seed', Fin.prod_univ_two]⟩

/-- The inverse of the frozen variable is one, though no cluster monomial. -/
theorem inv_frozen_mem :
    (1 / 5 : ℚ) ∈ laurentClusterMonomials seed ∧ (1 / 5 : ℚ) ∉ clusterMonomials seed := by
  refine ⟨?_, clusterMonomials_values.2.2.2.2⟩
  rw [laurentClusterMonomials_seed]
  exact ⟨0, -1, .inl (by norm_num)⟩

/-- A monomial in the cluster reached by a mutation is one, with the frozen variable inverted. -/
theorem mutated_mem : (3 / 25 : ℚ) ∈ laurentClusterMonomials seed := by
  rw [laurentClusterMonomials_seed]
  exact ⟨1, -2, .inr (by norm_num)⟩

/-- The inverse of an exchangeable variable is none. -/
theorem inv_exchangeable_notMem : (1 / 2 : ℚ) ∉ laurentClusterMonomials seed := by
  rw [laurentClusterMonomials_seed]
  rintro ⟨a, b, h⟩
  obtain ⟨n, rfl | rfl⟩ := b.eq_nat_or_neg
  · rcases h with h | h
    · have : (1 : ℚ) ≤ 2 ^ a * 5 ^ n := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
      rw [zpow_natCast] at h
      linarith
    · have : (1 : ℚ) ≤ 3 ^ a * 5 ^ n := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
      rw [zpow_natCast] at h
      linarith
  · rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv,
      eq_div_iff (by positivity), eq_div_iff (by positivity)] at h
    rcases h with h | h
    · have h' : 5 ^ n = 2 * 2 ^ a := by
        exact_mod_cast (by linarith : (5 : ℚ) ^ n = 2 * 2 ^ a)
      exact absurd (Nat.prime_two.dvd_of_dvd_pow ⟨2 ^ a, h'⟩) (by norm_num)
    · have h' : 5 ^ n = 2 * 3 ^ a := by
        exact_mod_cast (by linarith : (5 : ℚ) ^ n = 2 * 3 ^ a)
      exact absurd (Nat.prime_two.dvd_of_dvd_pow ⟨3 ^ a, h'⟩) (by norm_num)

/-- A product of variables from two clusters is none. -/
theorem two_clusters_notMem : (6 : ℚ) ∉ laurentClusterMonomials seed := by
  rw [laurentClusterMonomials_seed]
  rintro ⟨a, b, h⟩
  obtain ⟨n, rfl | rfl⟩ := b.eq_nat_or_neg
  · exact clusterMonomials_values.2.2.2.1 <| by
      rw [clusterMonomials_seed]
      exact ⟨a, n, by simpa using h⟩
  · rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv,
      eq_div_iff (by positivity), eq_div_iff (by positivity)] at h
    rcases h with h | h
    · have h' : 2 ^ a = 3 * (2 * 5 ^ n) := by
        exact_mod_cast (by linarith : (2 : ℚ) ^ a = 3 * (2 * 5 ^ n))
      exact absurd (Nat.prime_three.dvd_of_dvd_pow ⟨_, h'⟩) (by norm_num)
    · have h' : 3 ^ a = 2 * (3 * 5 ^ n) := by
        exact_mod_cast (by linarith : (3 : ℚ) ^ a = 2 * (3 * 5 ^ n))
      exact absurd (Nat.prime_two.dvd_of_dvd_pow ⟨_, h'⟩) (by norm_num)

noncomputable section Free

open MvPolynomial

/-- The field `ℚ(x₀, x₁, f)`. -/
abbrev FreeField : Type := FractionRing (MvPolynomial (Fin 3) ℚ)

/-- The indeterminates `x₀`, `x₁`, `f`. -/
abbrev freeVars : Fin 3 → FreeField :=
  fun i => algebraMap (MvPolynomial (Fin 3) ℚ) FreeField (X i)

/-- The quiver `A₂` on `x₀`, `x₁`, with an arrow between `x₀` and the frozen `f`. -/
abbrev freeSeed : (Fin 3 → FreeField) × Matrix (Fin 3) ({0, 1} : Finset (Fin 3)) ℤ :=
  (freeVars, Matrix.of fun i j => !![0, -1, 0; 1, 0, 0; 1, 0, 0] i j)

/-- It is a seed: the three variables are algebraically independent. -/
theorem algebraicIndependent_freeSeed : AlgebraicIndependent ℚ freeSeed.1 :=
  (algebraicIndependent_X (Fin 3) ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 3) ℚ) FreeField)
    (IsFractionRing.injective _ _)

/-- The two monomials of the exchange at `x₀` are cluster monomials, and so is the product of the
powers of the two new variables of the seed mutated at `x₀` and then at `x₁` with any power of
`f`. -/
theorem freeSeed_mem (a b : ℕ) (c : ℤ) :
    let x := freeVars 0; let y := freeVars 1; let f := freeVars 2
    y * f ∈ laurentClusterMonomials freeSeed ∧ 1 ∈ laurentClusterMonomials freeSeed ∧
      ((y * f + 1) / x) ^ a * (((y * f + 1) / x + 1) / y) ^ b * f ^ c ∈
        laurentClusterMonomials freeSeed := by
  intro x y f
  refine ⟨⟨freeSeed, .refl, ![0, 1, 1], fun i _ => by fin_cases i <;> decide,
      by simp [Fin.prod_univ_three, y, f]⟩,
    ⟨freeSeed, .refl, 0, fun i _ => le_rfl, by simp⟩, ?_⟩
  let k₀ : ({0, 1} : Finset (Fin 3)) := ⟨0, by decide⟩
  let k₁ : ({0, 1} : Finset (Fin 3)) := ⟨1, by decide⟩
  let U := mutationAt k₀ freeSeed.1 freeSeed.2
  refine ⟨mutationAt k₁ U.1 U.2, (Relation.ReflTransGen.single ⟨k₀, rfl⟩).tail ⟨k₁, rfl⟩,
    ![(a : ℤ), b, c], fun i hi => ?_, ?_⟩
  · fin_cases i <;> simp at hi ⊢
  · simp [U, k₀, k₁, mutationAt, matrixMutation, Fin.prod_univ_three, x, y, f]

end Free

end Cluster.LaurentClusterMonomialTest
