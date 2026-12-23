/-
Vectors of norm one in a lattice with an almost orthonormal basis.
-/
import Canon.Lemmas.QuantumGroup.IntegerExpansion
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.Loop.Lattice

/-!
# The norm-one lemma

Let `V` be a vector space over `ℚ(q)` with a bilinear form `B` and a semilinear bar involution,
and let `G j` be bar-invariant vectors, linearly independent, that are almost orthonormal at
`q = 0`: the values `B (G j) (G j')` are regular at `0` with value `δ_{j,j'}`.  A bar-invariant
combination `x` of the `G j` with coefficients in `ℤ[q, q⁻¹]` such that `B x x` is regular at `0`
with value `1` is `± G j` for some `j`.  This is the step of Lusztig's characterisation of the
canonical basis up to signs.

* `Crystal.evalZero_bilin_sum_smul_self`: the value at `q = 0` of `B y y` for a combination `y` of
  the `G j` with coefficients regular at `0` is the sum of the squares of the values of the
  coefficients.
* `Crystal.exists_eq_or_eq_neg_of_norm_one`: the norm-one lemma.
-/

namespace Crystal

open QuantumGroup

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- For vectors `G j` that are almost orthonormal at `q = 0` for a bilinear form `B`, and a
combination `y` of the `G j` with coefficients regular at `0`: `B y y` is regular at `0` and its
value at `0` is the sum of the squares of the values of the coefficients. -/
theorem evalZero_bilin_sum_smul_self (B : V →ₗ[RatFunc ℚ] V →ₗ[RatFunc ℚ] RatFunc ℚ) {J : Type*}
    [DecidableEq J] (G : J → V) (hG0 : ∀ j j', B (G j) (G j') ∈ regularAtZero)
    (hG1 : ∀ j j', evalZero (B (G j) (G j')) = if j = j' then 1 else 0) (s : Finset J)
    (b : J → RatFunc ℚ) (hb : ∀ j ∈ s, b j ∈ regularAtZero) :
    B (∑ j ∈ s, b j • G j) (∑ j ∈ s, b j • G j) ∈ regularAtZero ∧
      evalZero (B (∑ j ∈ s, b j • G j) (∑ j ∈ s, b j • G j)) = ∑ j ∈ s, evalZero (b j) ^ 2 := by
  have h1 : B (∑ j ∈ s, b j • G j) (∑ j ∈ s, b j • G j) =
      ∑ j ∈ s, ∑ j' ∈ s, b j * (b j' * B (G j) (G j')) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    ring
  have h2 : ∀ j ∈ s, ∀ j' ∈ s, b j * (b j' * B (G j) (G j')) ∈ regularAtZero :=
    fun j hj j' hj' => mul_mem (hb j hj) (mul_mem (hb j' hj') (hG0 j j'))
  rw [h1]
  refine ⟨sum_mem fun j hj => sum_mem fun j' hj' => h2 j hj j' hj', ?_⟩
  rw [evalZero_sum s _ fun j hj => sum_mem fun j' hj' => h2 j hj j' hj']
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [evalZero_sum s _ fun j' hj' => h2 j hj j' hj', Finset.sum_eq_single j]
  · rw [evalZero_mul (hb j hj) (mul_mem (hb j hj) (hG0 j j)),
      evalZero_mul (hb j hj) (hG0 j j), hG1, if_pos rfl, mul_one, sq]
  · intro j' hj' hne
    rw [evalZero_mul (hb j hj) (mul_mem (hb j' hj') (hG0 j j')),
      evalZero_mul (hb j' hj') (hG0 j j'), hG1, if_neg (Ne.symm hne), mul_zero, mul_zero]
  · intro h
    exact absurd hj h

/-- **The norm-one lemma.**  Let the `G j` be bar-invariant, linearly independent over `ℚ(q)`
and almost orthonormal at `q = 0` for the bilinear form `B`.  A bar-invariant combination `x` of
the `G j` with coefficients in `ℤ[q, q⁻¹]` such that `B x x` is regular at `0` with value `1`
is one of the `G j` or the opposite of one of them. -/
theorem exists_eq_or_eq_neg_of_norm_one (B : V →ₗ[RatFunc ℚ] V →ₗ[RatFunc ℚ] RatFunc ℚ)
    (bar : V →+ V)
    (hbar : ∀ (a : RatFunc ℚ) (v : V), bar (a • v) = ratFuncBar a • bar v)
    {J : Type*} (G : J → V) (hGbar : ∀ j, bar (G j) = G j)
    (hind : LinearIndependent (RatFunc ℚ) G)
    (hG0 : ∀ j j', B (G j) (G j') ∈ regularAtZero)
    (hG1 : ∀ j j', evalZero (B (G j) (G j')) = open Classical in if j = j' then 1 else 0)
    {x : V} (hx : x ∈ Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range G))
    (hxbar : bar x = x) (hx0 : B x x ∈ regularAtZero) (hx1 : evalZero (B x x) = 1) :
    ∃ j, x = G j ∨ x = -G j := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have hsum : (c.sum fun j a => a • G j) = ∑ j ∈ c.support, (c j : RatFunc ℚ) • G j := rfl
  rw [hsum] at hxbar hx0 hx1 ⊢
  -- the coefficients are bar-invariant
  have hcbar : ∀ j ∈ c.support, ratFuncBar (c j : RatFunc ℚ) = c j := by
    have h1 : ∑ j ∈ c.support, (ratFuncBar (c j : RatFunc ℚ) - c j) • G j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      conv_rhs => rw [← hxbar]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hbar, hGbar]
    intro j hj
    exact sub_eq_zero.mp (linearIndependent_iff'.mp hind c.support _ h1 j hj)
  -- the coefficients are regular at `0`
  have hc0 : ∀ j ∈ c.support, (c j : RatFunc ℚ) ∈ regularAtZero := by
    by_cases hall : ∃ j ∈ c.support, (c j : RatFunc ℚ) ≠ 0
    · obtain ⟨k, hk, j₀, hj₀, hne⟩ :=
        exists_X_zpow_mul_mem_regularAtZero c.support (fun j => (c j : RatFunc ℚ)) hall
      have hk0 : k ≤ 0 := by
        by_contra hpos
        have hpos : 0 < k := not_le.mp hpos
        obtain ⟨h2, h3⟩ := evalZero_bilin_sum_smul_self B G hG0 hG1 c.support
          (fun j => RatFunc.X ^ k * (c j : RatFunc ℚ)) hk
        have h4 : ∑ j ∈ c.support, (RatFunc.X ^ k * (c j : RatFunc ℚ)) • G j =
            (RatFunc.X : RatFunc ℚ) ^ k • ∑ j ∈ c.support, (c j : RatFunc ℚ) • G j := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
        rw [h4] at h3
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
        have h5 : (RatFunc.X : RatFunc ℚ) ^ k = RatFunc.X * RatFunc.X ^ (k - 1) := by
          rw [← zpow_one_add₀ RatFunc.X_ne_zero]
          congr 1
          ring
        have h6 : ∀ z : RatFunc ℚ, (RatFunc.X : RatFunc ℚ) ^ k * (RatFunc.X ^ k * z) =
            RatFunc.X * (RatFunc.X ^ (k - 1) * (RatFunc.X ^ k * z)) := fun z => by
          rw [← mul_assoc RatFunc.X, ← h5]
        rw [h6, evalZero_X_mul (mul_mem (X_zpow_mem_regularAtZero (by omega))
          (mul_mem (X_zpow_mem_regularAtZero hpos.le) hx0))] at h3
        have h7 : 0 < ∑ j ∈ c.support, evalZero (RatFunc.X ^ k * (c j : RatFunc ℚ)) ^ 2 :=
          Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, hj₀, by positivity⟩
        exact h7.ne h3
      intro j hj
      have h8 : (c j : RatFunc ℚ) = RatFunc.X ^ (-k) * (RatFunc.X ^ k * (c j : RatFunc ℚ)) := by
        rw [← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_mul]
      rw [h8]
      exact mul_mem (X_zpow_mem_regularAtZero (by omega)) (hk j hj)
    · intro j hj
      have h0 : (c j : RatFunc ℚ) = 0 := by
        by_contra hne
        exact hall ⟨j, hj, hne⟩
      rw [h0]
      exact zero_mem _
  -- the coefficients are integers
  have hcint : ∀ j ∈ c.support, ∃ m : ℤ, (c j : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) m := by
    intro j hj
    obtain ⟨r, hr⟩ := exists_rat_eq_of_mem_laurentSubalgebra
      (mem_laurentSubalgebra_rat_of_mem_int (c j).2) (hcbar j hj) (hc0 j hj)
    have h1 := mem_integerExpansion_of_mem_laurentSubalgebra (c j).2
    rw [hr] at h1
    obtain ⟨m, hm⟩ := (algebraMap_mem_integerExpansion_iff r).mp h1
    exact ⟨m, by rw [hr, hm]⟩
  choose! m hm using hcint
  -- the sum of their squares is one
  obtain ⟨-, h3⟩ := evalZero_bilin_sum_smul_self B G hG0 hG1 c.support
    (fun j => (c j : RatFunc ℚ)) hc0
  rw [hx1] at h3
  have h4 : ∑ j ∈ c.support, (m j) ^ 2 = 1 := by
    have h5 : ((∑ j ∈ c.support, (m j) ^ 2 : ℤ) : ℚ) = 1 := by
      rw [h3]
      push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hm j hj, evalZero_algebraMap]
    exact_mod_cast h5
  have hm0 : ∀ j ∈ c.support, m j ≠ 0 := by
    intro j hj h0
    have h6 := hm j hj
    rw [h0, Int.cast_zero, map_zero] at h6
    exact (Finsupp.mem_support_iff.mp hj) (Subtype.ext h6)
  have hcard : c.support.card = 1 := by
    have h7 : (c.support.card : ℤ) ≤ ∑ j ∈ c.support, (m j) ^ 2 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have h8 := hm0 j hj
      have h9 : 0 < (m j) ^ 2 := by positivity
      push_cast
      omega
    have h10 : c.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at h4
      exact zero_ne_one h4
    have h11 := Finset.card_pos.mpr h10
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
  rw [hj₀, Finset.sum_singleton] at h4 ⊢
  have hj₀' : j₀ ∈ c.support := by rw [hj₀]; exact Finset.mem_singleton_self j₀
  refine ⟨j₀, ?_⟩
  rw [hm j₀ hj₀']
  rw [sq] at h4
  rcases mul_self_eq_one_iff.mp h4 with h1 | h1
  · left
    rw [h1, Int.cast_one, map_one, one_smul]
  · right
    rw [h1, Int.cast_neg, Int.cast_one, map_neg, map_one, neg_smul, one_smul]

end Crystal
