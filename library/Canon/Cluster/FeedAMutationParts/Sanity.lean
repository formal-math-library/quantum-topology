import Canon.Cluster.FeedAMutationParts
import Canon.Cluster.FeedAVariety
import Canon.Skein.Cluster.Ensemble.Mutation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Cluster.Feed.aMutationParts`

The values of the monomials `A_k⁺`, `A_k⁻` and of the maps `μ♯_k`, `μ'_k` are computed for the
feeds of types `B₂`, `A₂` and `A₃` at points with rational coordinates, and at the point with all
coordinates `1` for every feed.  In general: the two maps change the coordinate at `k` alone; the
monomials do not involve the coordinate at `k`; `A_k⁺ / A_k⁻` is the monomial
`∏_j A_j ^ ε_kj`, the pullback of `X_k` along the map to the feed `X`-torus, so that the new
coordinate `A_k♯` satisfies `A_k♯ * (1 + ∏_j A_j ^ ε_kj) = A_k`; the new coordinate of `μ'_k`
satisfies `A_k' * A_k = A_k⁻`; both maps carry points of the torus to points of the torus and
are inverted by explicit formulas.  The composite
`μ'_k ∘ μ♯_k` replaces `A_k` by `(A_k⁺ + A_k⁻) / A_k`: it is the mutation of feed `A`-tori,
`Cluster.RationalFeed.mutateA`.  The four components are the values of
`ClusterAlgebra.Feed.monomialPlus`, `monomialMinus`, `mutateASharp` and `mutateAPrime` for a feed
of that kind with the same matrix.
-/

namespace Cluster.Feed

/-- The diagonal of the matrix of a feed vanishes. -/
theorem ε_diag {I : Type*} [Finite I] (f : Feed I) (k : I) : f.ε k k = 0 := by
  have h := f.skew k k
  have hd : (f.d k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.d_pos k).ne'
  have h2 : (f.ε k k : ℚ) / f.d k = 0 := by linarith
  have h3 : (f.ε k k : ℚ) = 0 := by
    rcases div_eq_zero_iff.mp h2 with h | h
    · exact h
    · exact absurd h hd
  exact_mod_cast h3

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- The automorphism `μ♯_k` changes the coordinate at `k` alone. -/
theorem aMutationParts_sharp_apply_of_ne (f : Feed I) (k : I) (a : I → K) {j : I} (hj : j ≠ k) :
    (aMutationParts f k a).2.1 j = a j := by
  simp [aMutationParts, Function.update_of_ne hj]

/-- The mutation isomorphism `μ'_k` changes the coordinate at `k` alone. -/
theorem aMutationParts_prime_apply_of_ne (f : Feed I) (k : I) (a : I → K) {j : I} (hj : j ≠ k) :
    (aMutationParts f k a).2.2 j = a j := by
  simp [aMutationParts, Function.update_of_ne hj]

/-- The monomials `A_k⁺` and `A_k⁻` do not involve the coordinate at `k`. -/
theorem aMutationParts_fst_update (f : Feed I) (k : I) (a : I → K) (c : K) :
    (aMutationParts f k (Function.update a k c)).1 = (aMutationParts f k a).1 := by
  have key : ∀ e : I → ℤ, e k = 0 →
      ∏ j, Function.update a k c j ^ (e j).toNat = ∏ j, a j ^ (e j).toNat := fun e he => by
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = k
    · subst hj
      simp [he]
    · rw [Function.update_of_ne hj]
  simp only [aMutationParts]
  rw [key (fun j => f.ε k j) (f.ε_diag k), key (fun j => -f.ε k j) (by simp [f.ε_diag k])]

/-- At a point of the torus the monomials `A_k⁺` and `A_k⁻` do not vanish. -/
theorem aMutationParts_fst_ne_zero (f : Feed I) (k : I) {a : I → K} (ha : ∀ j, a j ≠ 0) :
    (aMutationParts f k a).1.1 ≠ 0 ∧ (aMutationParts f k a).1.2 ≠ 0 :=
  ⟨Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j),
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j)⟩

/-- The quotient `A_k⁺ / A_k⁻` is the monomial `∏_j A_j ^ ε_kj`, the pullback of the coordinate
`X_k` of the feed `X`-torus. -/
theorem aMutationParts_fst_div (f : Feed I) (k : I) (a : I → K) :
    (aMutationParts f k a).1.1 / (aMutationParts f k a).1.2 = ∏ j, a j ^ f.ε k j := by
  simp only [aMutationParts]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases le_total 0 (f.ε k j) with h | h
  · have h1 : (-f.ε k j).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [h1, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg h]
  · have h1 : (f.ε k j).toNat = 0 := Int.toNat_eq_zero.mpr h
    rw [h1, pow_zero, one_div, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]

/-- The defining property of `μ♯_k`: `A_k♯ * (1 + ∏_j A_j ^ ε_kj) = A_k` where the second factor
does not vanish; the product is the pullback of `X_k`. -/
theorem aMutationParts_sharp_self_mul (f : Feed I) (k : I) (a : I → K)
    (h : 1 + ∏ j, a j ^ f.ε k j ≠ 0) :
    (aMutationParts f k a).2.1 k * (1 + ∏ j, a j ^ f.ε k j) = a k := by
  rw [← aMutationParts_fst_div f k a] at h ⊢
  simp only [aMutationParts, Function.update_self] at h ⊢
  rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- The defining property of `μ'_k`: `A_k' * A_k = A_k⁻` where `A_k` does not vanish. -/
theorem aMutationParts_prime_self_mul (f : Feed I) (k : I) {a : I → K} (ha : a k ≠ 0) :
    (aMutationParts f k a).2.2 k * a k = (aMutationParts f k a).1.2 := by
  simp only [aMutationParts, Function.update_self]
  rw [div_mul_cancel₀ _ ha]

/-- The mutation isomorphism `μ'_k` carries the torus to the torus. -/
theorem aMutationParts_prime_ne_zero (f : Feed I) (k : I) {a : I → K} (ha : ∀ j, a j ≠ 0)
    (j : I) : (aMutationParts f k a).2.2 j ≠ 0 := by
  by_cases hj : j = k
  · subst hj
    have h := aMutationParts_prime_self_mul f j (ha j)
    intro h0
    rw [h0, zero_mul] at h
    exact (aMutationParts_fst_ne_zero f j ha).2 h.symm
  · rw [aMutationParts_prime_apply_of_ne f k a hj]
    exact ha j

/-- The automorphism `μ♯_k` carries the points of the torus where `1 + ∏_j A_j ^ ε_kj` does not
vanish to points of the torus. -/
theorem aMutationParts_sharp_ne_zero (f : Feed I) (k : I) {a : I → K} (ha : ∀ j, a j ≠ 0)
    (h : 1 + ∏ j, a j ^ f.ε k j ≠ 0) (j : I) : (aMutationParts f k a).2.1 j ≠ 0 := by
  by_cases hj : j = k
  · subst hj
    have h1 := aMutationParts_sharp_self_mul f j a h
    intro h0
    rw [h0, zero_mul] at h1
    exact ha j h1.symm
  · rw [aMutationParts_sharp_apply_of_ne f k a hj]
    exact ha j

/-- The automorphism `μ♯_k` is inverted by `A_k ↦ A_k * (1 + A_k⁺ / A_k⁻)`: where
`1 + A_k⁺ / A_k⁻` does not vanish, the point is recovered from its image, and the monomials of
the image are those of the point. -/
theorem aMutationParts_sharp_inverse (f : Feed I) (k : I) (a : I → K)
    (h : 1 + (aMutationParts f k a).1.1 / (aMutationParts f k a).1.2 ≠ 0) :
    Function.update (aMutationParts f k a).2.1 k
      ((aMutationParts f k a).2.1 k *
        (1 + (aMutationParts f k (aMutationParts f k a).2.1).1.1 /
          (aMutationParts f k (aMutationParts f k a).2.1).1.2)) = a := by
  have h1 : (aMutationParts f k (aMutationParts f k a).2.1).1 = (aMutationParts f k a).1 :=
    aMutationParts_fst_update f k a _
  have h3 : (aMutationParts f k a).2.1 = Function.update a k
      (a k * (1 + (aMutationParts f k a).1.1 / (aMutationParts f k a).1.2)⁻¹) := rfl
  rw [h1, h3, Function.update_idem, Function.update_self, mul_assoc, inv_mul_cancel₀ h, mul_one,
    Function.update_eq_self]

/-- The mutation isomorphism `μ'_k` is inverted by the same formula, `A_k = A_k⁻ / A_k'`: at a
point where `A_k⁻` does not vanish, applying the formula twice gives the point back. -/
theorem aMutationParts_prime_prime (f : Feed I) (k : I) (a : I → K)
    (h : (aMutationParts f k a).1.2 ≠ 0) :
    (aMutationParts f k (aMutationParts f k a).2.2).2.2 = a := by
  have h1 : (aMutationParts f k (aMutationParts f k a).2.2).1 = (aMutationParts f k a).1 :=
    aMutationParts_fst_update f k a _
  have h2 : (aMutationParts f k (aMutationParts f k a).2.2).2.2 =
      Function.update (aMutationParts f k a).2.2 k
        ((aMutationParts f k (aMutationParts f k a).2.2).1.2 / (aMutationParts f k a).2.2 k) :=
    rfl
  have h3 : (aMutationParts f k a).2.2 =
      Function.update a k ((aMutationParts f k a).1.2 / a k) := rfl
  rw [h2, h1, h3, Function.update_idem, Function.update_self, div_div_cancel₀ h,
    Function.update_eq_self]

/-- The decomposition of the mutation: where `A_k⁻` does not vanish, `μ'_k ∘ μ♯_k` replaces the
coordinate `A_k` by `(A_k⁺ + A_k⁻) / A_k` and keeps the others. -/
theorem aMutationParts_prime_sharp (f : Feed I) (k : I) (a : I → K)
    (h : (aMutationParts f k a).1.2 ≠ 0) :
    (aMutationParts f k (aMutationParts f k a).2.1).2.2 =
      Function.update a k
        ((a k)⁻¹ * ((aMutationParts f k a).1.1 + (aMutationParts f k a).1.2)) := by
  have h1 : (aMutationParts f k (aMutationParts f k a).2.1).1 = (aMutationParts f k a).1 :=
    aMutationParts_fst_update f k a _
  have h2 : (aMutationParts f k (aMutationParts f k a).2.1).2.2 =
      Function.update (aMutationParts f k a).2.1 k
        ((aMutationParts f k (aMutationParts f k a).2.1).1.2 / (aMutationParts f k a).2.1 k) :=
    rfl
  rw [h2, h1]
  have h3 : (aMutationParts f k a).2.1 = Function.update a k
      (a k * (1 + (aMutationParts f k a).1.1 / (aMutationParts f k a).1.2)⁻¹) := rfl
  rw [h3, Function.update_idem, Function.update_self]
  congr 1
  generalize (aMutationParts f k a).1.1 = p at *
  generalize (aMutationParts f k a).1.2 = m at *
  by_cases ha : a k = 0
  · simp [ha]
  by_cases hs : 1 + p / m = 0
  · have hpm : p + m = 0 := by
      have : (1 + p / m) * m = 0 := by rw [hs, zero_mul]
      rw [add_mul, one_mul, div_mul_cancel₀ _ h] at this
      rw [add_comm]
      exact this
    simp [hs, hpm]
  · field_simp
    ring

/-- The composite `μ'_k ∘ μ♯_k` is the mutation of feed `A`-tori in the direction `k`, where
`A_k⁻` does not vanish. -/
theorem aMutationParts_prime_sharp_eq_mutateA (f : Feed I) (g : RationalFeed I) (hg : g.ε = f.ε)
    (k : I) (a : I → K) (h : (aMutationParts f k a).1.2 ≠ 0) :
    (aMutationParts f k (aMutationParts f k a).2.1).2.2 = g.mutateA k a := by
  rw [aMutationParts_prime_sharp f k a h, RationalFeed.mutateA, hg,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  simp only [aMutationParts]
  congr!

/-- At the point with all coordinates `1`, in a field where `1 + 1` does not vanish or does: the
monomials are `1`, the automorphism `μ♯_k` gives the coordinate `(1 + 1)⁻¹` at `k`, and the
mutation isomorphism `μ'_k` fixes the point. -/
theorem aMutationParts_one (f : Feed I) (k : I) :
    aMutationParts f k (fun _ => (1 : K)) =
      ((1, 1), Function.update (fun _ => (1 : K)) k (1 + 1)⁻¹, fun _ => 1) := by
  simp [aMutationParts]

end General

/-- The four components are the values of the monomials `A_k⁺`, `A_k⁻` and of the maps `μ♯_k`,
`μ'_k` of a feed with integer multipliers and the same matrix. -/
theorem aMutationParts_eq_listed {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (f : Feed I) (g : ClusterAlgebra.Feed I) (hg : g.ε = f.ε) (k : I) (a : I → K) :
    aMutationParts f k a =
      ((g.monomialPlus k a, g.monomialMinus k a), g.mutateASharp k a, g.mutateAPrime k a) := by
  simp only [aMutationParts, ClusterAlgebra.Feed.monomialPlus, ClusterAlgebra.Feed.monomialMinus,
    ClusterAlgebra.Feed.mutateASharp, ClusterAlgebra.Feed.mutateAPrime, hg]

/-- For the feed of type `B₂`, with the matrix of rows `0, 2` and `-1, 0`, in the direction `0`
at the point `(2, 3)`: `A⁺ = 3² = 9`, `A⁻ = 1`, the automorphism `μ♯` gives
`2 * (1 + 9)⁻¹ = 1 / 5` and the isomorphism `μ'` gives `1 / 2` at the index `0`. -/
theorem aMutationParts_b2_zero : ∀ f : Feed (Fin 2), f.ε = !![0, 2; -1, 0] →
    aMutationParts f 0 (![2, 3] : Fin 2 → ℚ) = ((9, 1), ![1 / 5, 3], ![1 / 2, 3]) := by
  intro f hf
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp [aMutationParts, hf, Fin.prod_univ_two]
    norm_num
  · simp [aMutationParts, hf, Fin.prod_univ_two]
  · funext j
    fin_cases j <;> simp [aMutationParts, hf, Fin.prod_univ_two]
    norm_num
  · funext j
    fin_cases j <;> simp [aMutationParts, hf, Fin.prod_univ_two]

/-- For the feed of type `B₂` in the direction `1` at the point `(2, 3)`: `A⁺ = 1`, `A⁻ = 2`,
the automorphism `μ♯` gives `3 * (1 + 1 / 2)⁻¹ = 2` and the isomorphism `μ'` gives `2 / 3` at
the index `1`. -/
theorem aMutationParts_b2_one : ∀ f : Feed (Fin 2), f.ε = !![0, 2; -1, 0] →
    aMutationParts f 1 (![2, 3] : Fin 2 → ℚ) = ((1, 2), ![2, 2], ![2, 2 / 3]) := by
  intro f hf
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp [aMutationParts, hf, Fin.prod_univ_two]
  · simp [aMutationParts, hf, Fin.prod_univ_two]
  · funext j
    fin_cases j <;> simp [aMutationParts, hf, Fin.prod_univ_two]
    norm_num
  · funext j
    fin_cases j <;> simp [aMutationParts, hf, Fin.prod_univ_two]

/-- For the feed of type `A₂`, with the matrix of rows `0, 1` and `-1, 0`, in the direction `0`
at the point `(2, 5)`: `A⁺ = 5`, `A⁻ = 1`, the automorphism `μ♯` gives `2 * (1 + 5)⁻¹ = 1 / 3`
and the isomorphism `μ'` gives `1 / 2` at the index `0`. -/
theorem aMutationParts_a2_zero : ∀ f : Feed (Fin 2), f.ε = !![0, 1; -1, 0] →
    aMutationParts f 0 (![2, 5] : Fin 2 → ℚ) = ((5, 1), ![1 / 3, 5], ![1 / 2, 5]) := by
  intro f hf
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp [aMutationParts, hf, Fin.prod_univ_two]
  · simp [aMutationParts, hf, Fin.prod_univ_two]
  · funext j
    fin_cases j <;> simp [aMutationParts, hf, Fin.prod_univ_two]
    norm_num
  · funext j
    fin_cases j <;> simp [aMutationParts, hf, Fin.prod_univ_two]

/-- For the feed of type `A₃`, with the matrix of rows `0, 1, 0`, `-1, 0, 1` and `0, -1, 0`, in
the direction `1` at the point `(2, 3, 5)`: both monomials are not `1`, `A⁺ = 5` and `A⁻ = 2`;
the automorphism `μ♯` gives `3 * (1 + 5 / 2)⁻¹ = 6 / 7` and the isomorphism `μ'` gives `2 / 3`
at the index `1`. -/
theorem aMutationParts_a3_one : ∀ f : Feed (Fin 3), f.ε = !![0, 1, 0; -1, 0, 1; 0, -1, 0] →
    aMutationParts f 1 (![2, 3, 5] : Fin 3 → ℚ) = ((5, 2), ![2, 6 / 7, 5], ![2, 2 / 3, 5]) := by
  intro f hf
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp [aMutationParts, hf, Fin.prod_univ_three]
  · simp [aMutationParts, hf, Fin.prod_univ_three]
  · funext j
    fin_cases j <;> simp [aMutationParts, hf, Fin.prod_univ_three]
    norm_num
  · funext j
    fin_cases j <;> simp [aMutationParts, hf, Fin.prod_univ_three]

end Cluster.Feed
