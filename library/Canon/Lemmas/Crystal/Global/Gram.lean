/-
Integrality of the coefficients of a vector from its pairings with an almost orthonormal family.
-/
import Canon.Lemmas.QuantumGroup.IntegerExpansion

/-!
# Solving a Gram system over `ℤ((q))`

Let `M` be a square matrix over `ℚ(q)` whose entries have Laurent expansion at `q = 0` in
`δ + q ℤ[[q]]` (the Gram matrix of a family that is orthonormal at `q = 0`, with integral
expansions).  If the expansions of the entries of a row vector `a * M` have integer coefficients
in all degrees `≤ D`, then so do the expansions of the entries of `a`
(`QuantumGroup.exists_int_coeff_of_gram`): the matrix is unipotent modulo `q`, and the
coefficients of `a` are determined degree by degree.

The step of the recursion is `QuantumGroup.exists_int_coeff_mul_ofPowerSeries_X_mul`: the
coefficient of degree `t` of a product `α * β` with `β ∈ q ℤ[[q]]` only involves the coefficients
of `α` of degree `< t`.  `QuantumGroup.exists_int_coeff_of_gram_evalZero` is the same statement
with the hypothesis on `M` in terms of the values at `q = 0`.
-/

namespace QuantumGroup

open Crystal (regularAtZero evalZero)

open scoped RatFunc

/-- A Laurent series that comes from a power series has no coefficient of negative degree. -/
theorem coeff_ofPowerSeries_of_neg (p : PowerSeries ℚ) {t : ℤ} (ht : t < 0) :
    (HahnSeries.ofPowerSeries ℤ ℚ p).coeff t = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  have h1 : ((n : ℕ) : ℤ) = t := hn
  omega

/-- A Laurent series in `q ℚ[[q]]` has no coefficient of degree `≤ 0`. -/
theorem coeff_ofPowerSeries_X_mul_of_nonpos (p : PowerSeries ℚ) {t : ℤ} (ht : t ≤ 0) :
    (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * p)).coeff t = 0 := by
  rcases ht.lt_or_eq with h | rfl
  · exact coeff_ofPowerSeries_of_neg _ h
  · exact coeff_zero_ofPowerSeries_X_mul p

/-- The coefficient of degree `t` of a product `α * β` with `β ∈ q ℤ[[q]]` is an integer as soon
as the coefficients of `α` of degree `< t` are integers. -/
theorem exists_int_coeff_mul_ofPowerSeries_X_mul {α : LaurentSeries ℚ} {t : ℤ}
    (hα : ∀ u : ℤ, u < t → ∃ z : ℤ, α.coeff u = z) (p : PowerSeries ℤ) :
    ∃ z : ℤ, (α * HahnSeries.ofPowerSeries ℤ ℚ
      (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p)).coeff t = z := by
  rw [exists_int_eq_iff_mem_range, HahnSeries.coeff_mul]
  refine Subring.sum_mem _ fun ij hij => ?_
  obtain ⟨-, h2, h3⟩ := Finset.mem_antidiagonal.mp hij
  have h4 : 0 < ij.2 := by
    by_contra hcon
    exact (HahnSeries.mem_support _ _).mp h2
      (coeff_ofPowerSeries_X_mul_of_nonpos _ (not_lt.mp hcon))
  refine Subring.mul_mem _ ((exists_int_eq_iff_mem_range _).mp (hα _ (by omega))) ?_
  have h5 : (PowerSeries.X : PowerSeries ℚ) * PowerSeries.map (Int.castRingHom ℚ) p =
      PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.X * p) := by
    rw [map_mul, PowerSeries.map_X]
  rw [h5]
  exact (exists_int_eq_iff_mem_range _).mp (exists_int_coeff_ofPowerSeries_map _ _)

/-- Finitely many Laurent series have a common lower bound for the degrees of their
coefficients. -/
theorem exists_forall_coeff_eq_zero_of_lt {J : Type*} (s : Finset J) (A : J → LaurentSeries ℚ) :
    ∃ N : ℤ, ∀ j ∈ s, ∀ t : ℤ, t < N → (A j).coeff t = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert j₀ s _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨min N (A j₀).order, fun j hj t ht => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le ht (min_le_right _ _))
    · exact hN j hj t (lt_of_lt_of_le ht (min_le_left _ _))

/-- **Solving a Gram system over `ℤ((q))`.**  Let the entries `M j j'`, for `j, j'` in a finite
set `s`, have Laurent expansion at `q = 0` in `δ + q ℤ[[q]]`.  If the expansions of the sums
`∑ j ∈ s, a j * M j j'` have integer coefficients in all degrees `≤ D`, then so do the
expansions of the `a j`. -/
theorem exists_int_coeff_of_gram {J : Type*} [DecidableEq J] (s : Finset J)
    (M : J → J → RatFunc ℚ)
    (hM : ∀ j ∈ s, ∀ j' ∈ s, ∃ p : PowerSeries ℤ,
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (M j j') = (if j = j' then 1 else 0) +
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p))
    (a : J → RatFunc ℚ) (D : ℤ)
    (h : ∀ j' ∈ s, ∀ t : ℤ, t ≤ D → ∃ z : ℤ,
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (∑ j ∈ s, a j * M j j')).coeff t = z) :
    ∀ j ∈ s, ∀ t : ℤ, t ≤ D → ∃ z : ℤ,
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (a j)).coeff t = z := by
  obtain ⟨N, hN⟩ := exists_forall_coeff_eq_zero_of_lt s
    fun j => algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (a j)
  have key : ∀ n : ℕ, ∀ j ∈ s, ∀ t : ℤ, t < N + n → t ≤ D → ∃ z : ℤ,
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (a j)).coeff t = z := by
    intro n
    induction n with
    | zero =>
      intro j hj t ht _
      exact ⟨0, by rw [hN j hj t (by simpa using ht), Int.cast_zero]⟩
    | succ n ih =>
      intro j' hj' t ht htD
      have hterm : ∀ j ∈ s,
          (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (a j * M j j')).coeff t -
            (if j = j' then (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (a j)).coeff t else 0) ∈
            (Int.castRingHom ℚ).range := by
        intro j hj
        obtain ⟨p, hp⟩ := hM j hj j' hj'
        have h1 := exists_int_coeff_mul_ofPowerSeries_X_mul
          (α := algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (a j)) (t := t)
          (fun u hu => ih j hj u (by push_cast at ht; omega) (by omega)) p
        rw [exists_int_eq_iff_mem_range] at h1
        rw [map_mul, hp, mul_add, HahnSeries.coeff_add]
        by_cases hjj : j = j'
        · rw [if_pos hjj, if_pos hjj, mul_one, add_sub_cancel_left]
          exact h1
        · rw [if_neg hjj, if_neg hjj, mul_zero, HahnSeries.coeff_zero, zero_add, sub_zero]
          exact h1
      have hsum := Subring.sum_mem _ hterm
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' s j', if_pos hj', ← HahnSeries.coeff_sum,
        ← map_sum] at hsum
      have h2 := (exists_int_eq_iff_mem_range _).mp (h j' hj' t htD)
      have h3 := Subring.sub_mem _ h2 hsum
      rw [sub_sub_cancel] at h3
      exact (exists_int_eq_iff_mem_range _).mpr h3
  intro j hj t htD
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ max (t + 1 - N) 0 from le_max_right _ _)
  exact key n j hj t (by have := le_max_left (t + 1 - N) 0; omega) htD

/-- **Solving a Gram system over `ℤ((q))`, in terms of values at `q = 0`.**  Let the entries
`M j j'`, for `j, j'` in a finite set `s`, have integral Laurent expansion at `q = 0` and be
regular at `0` with value `δ`.  If the expansions of the sums `∑ j ∈ s, a j * M j j'` have integer
coefficients in all degrees `≤ D`, then so do the expansions of the `a j`. -/
theorem exists_int_coeff_of_gram_evalZero {J : Type*} [DecidableEq J] (s : Finset J)
    (M : J → J → RatFunc ℚ) (hMint : ∀ j ∈ s, ∀ j' ∈ s, M j j' ∈ integerExpansion)
    (hM0 : ∀ j ∈ s, ∀ j' ∈ s, M j j' ∈ regularAtZero)
    (hM1 : ∀ j ∈ s, ∀ j' ∈ s, evalZero (M j j') = if j = j' then 1 else 0)
    (a : J → RatFunc ℚ) (D : ℤ)
    (h : ∀ j' ∈ s, ∀ t : ℤ, t ≤ D → ∃ z : ℤ,
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (∑ j ∈ s, a j * M j j')).coeff t = z) :
    ∀ j ∈ s, ∀ t : ℤ, t ≤ D → ∃ z : ℤ,
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (a j)).coeff t = z :=
  exists_int_coeff_of_gram s M
    (fun j hj j' hj' => exists_expansion_eq_ite_add (hMint j hj j' hj') (hM0 j hj j' hj') _
      (hM1 j hj j' hj')) a D h

end QuantumGroup
