import Canon.Cluster.SemifieldSeed
import Canon.Lemmas.FurtherTheorems.ExchangePatterns.PositiveClusters
import Canon.FurtherTheorems.ExchangePatterns

/-!
# Tests of Laurent polynomials in the clusters of an exchange pattern
-/

namespace FurtherTheorems.ExchangePatternsTest

open ClusterAlgebra ExchangePatterns ExchangePatternsModel GeometricA2Example MvPolynomial

variable {P I : Type*} [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I]

/-- The elements of the group ring are Laurent polynomials in every cluster. -/
theorem isLaurentPolynomial_algebraMap (M : ExchangePattern P I) (t : RegularTree I)
    (a : MonoidAlgebra ℤ P) : IsLaurentPolynomial M t (algebraMap _ (AmbientField P I) a) :=
  Subalgebra.algebraMap_mem _ a

/-- The variables `x_i(t)` and their inverses are Laurent polynomials in the cluster `x(t)`. -/
theorem isLaurentPolynomial_generators (M : ExchangePattern P I) (t : RegularTree I) (i : I) :
    IsLaurentPolynomial M t (M.cluster t i) ∧ IsLaurentPolynomial M t (M.cluster t i)⁻¹ :=
  ⟨Algebra.subset_adjoin (.inl ⟨i, rfl⟩), Algebra.subset_adjoin (.inr ⟨i, rfl⟩)⟩

/-- Sums and products of Laurent polynomials in a cluster are Laurent polynomials in it. -/
theorem isLaurentPolynomial_add_mul (M : ExchangePattern P I) (t : RegularTree I)
    {z w : AmbientField P I} (hz : IsLaurentPolynomial M t z) (hw : IsLaurentPolynomial M t w) :
    IsLaurentPolynomial M t (z + w) ∧ IsLaurentPolynomial M t (z * w) :=
  ⟨add_mem hz hw, mul_mem hz hw⟩

/-- The Laurent polynomials in a cluster are the quotients of a polynomial in its variables, with
coefficients in the group ring, by a power of their product. -/
theorem isLaurentPolynomial_iff [Fintype I] (M : ExchangePattern P I) (t : RegularTree I)
    (z : AmbientField P I) :
    IsLaurentPolynomial M t z ↔ ∃ (N : ℕ) (p : MvPolynomial I (MonoidAlgebra ℤ P)),
      z = aeval (M.cluster t) p / (∏ i, M.cluster t i) ^ N :=
  mem_adjoin_iff (cluster_ne_zero M t) z

/-- For a seed with coefficients in a semifield whose cluster is the cluster `x(t)` of the pattern,
the Laurent polynomials in `x(t)` are the elements of the Laurent ring of the seed. -/
theorem isLaurentPolynomial_iff_mem_laurentRing {P I : Type*} [CoefficientSemifield P]
    [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I] (M : ExchangePattern P I) (t : RegularTree I)
    (S : Cluster.SemifieldSeed P (AmbientField P I) I) (hS : S.x = M.cluster t)
    (z : AmbientField P I) : IsLaurentPolynomial M t z ↔ z ∈ S.laurentRing := by
  rw [IsLaurentPolynomial, Cluster.SemifieldSeed.laurentRing, hS]

/-- The value of a polynomial at a cluster is a Laurent polynomial in the cluster. -/
theorem isLaurentPolynomial_aeval (M : ExchangePattern P I) (t : RegularTree I)
    (p : MvPolynomial I (MonoidAlgebra ℤ P)) : IsLaurentPolynomial M t (aeval (M.cluster t) p) := by
  have h : aeval (M.cluster t) p ∈
      Algebra.adjoin (MonoidAlgebra ℤ P) (Set.range (M.cluster t)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  exact Algebra.adjoin_mono Set.subset_union_left h

/-- The variables of a neighbouring cluster are Laurent polynomials in the cluster: the Laurent
phenomenon for one edge. -/
theorem isLaurentPolynomial_cluster_step (M : ExchangePattern P I) (t : RegularTree I) (k i : I) :
    IsLaurentPolynomial M t (M.cluster (t.step k) i) := by
  have hstep : ∀ (w : List I) (hw : w.IsChain (· ≠ ·)) (h : (k :: w).IsChain (· ≠ ·)),
      IsLaurentPolynomial M ⟨w, hw⟩ (M.cluster ⟨k :: w, h⟩ i) ∧
        IsLaurentPolynomial M ⟨k :: w, h⟩ (M.cluster ⟨w, hw⟩ i) := by
    intro w hw h
    let t : RegularTree I := ⟨w, hw⟩
    let t' : RegularTree I := ⟨k :: w, h⟩
    let y := aeval (M.cluster t) (M.exchangePolynomial t k) / M.cluster t k
    have htt' : M.cluster t' = Function.update (M.cluster t) k y := rfl
    have hpoly : aeval (M.cluster t') (M.exchangePolynomial t k) =
        aeval (M.cluster t) (M.exchangePolynomial t k) := by
      have h3 := congrArg₂ (· + ·) (aeval_update (M.cluster t) k y (M.exp_self t k))
        (aeval_update (M.cluster t) k y (M.exp_self (t.step k) k))
      simp only [← map_add] at h3
      exact htt' ▸ h3
    rcases eq_or_ne i k with rfl | hi
    · have h0 := cluster_ne_zero M t i
      have h0' := cluster_ne_zero M t' i
      have hnew : M.cluster t' i =
          aeval (M.cluster t) (M.exchangePolynomial t i) * (M.cluster t i)⁻¹ := by
        rw [htt', Function.update_self]
        exact div_eq_mul_inv _ _
      have hold : M.cluster t i =
          aeval (M.cluster t') (M.exchangePolynomial t i) * (M.cluster t' i)⁻¹ := by
        rw [hpoly, eq_mul_inv_iff_mul_eq₀ h0', hnew]
        field_simp
      exact ⟨hnew ▸ mul_mem (isLaurentPolynomial_aeval M t _)
          (isLaurentPolynomial_generators M t i).2,
        hold ▸ mul_mem (isLaurentPolynomial_aeval M t' _)
          (isLaurentPolynomial_generators M t' i).2⟩
    · have h1 : M.cluster t' i = M.cluster t i := by rw [htt', Function.update_of_ne hi]
      exact ⟨h1 ▸ (isLaurentPolynomial_generators M t i).1,
        h1 ▸ (isLaurentPolynomial_generators M t' i).1⟩
  obtain ⟨_ | ⟨j, w⟩, hw⟩ := t
  · exact (hstep [] hw (List.isChain_singleton k)).1
  · by_cases hj : j = k
    · subst hj
      have : RegularTree.step j ⟨j :: w, hw⟩ = ⟨w, hw.tail⟩ := dif_pos rfl
      rw [this]
      exact (hstep w hw.tail hw).2
    · have h : (k :: j :: w).IsChain (· ≠ ·) := List.isChain_cons_cons.2 ⟨Ne.symm hj, hw⟩
      have : RegularTree.step k ⟨j :: w, hw⟩ = ⟨k :: j :: w, h⟩ := dif_neg hj
      rw [this]
      exact (hstep _ hw h).1

/-- In type `A₂`, three edges away from the initial cluster, the exchange relation divides by
`(1 + x₁) / x₀`; the factor `1 + x₁` cancels and the new variable is the Laurent polynomial
`(1 + x₀) / x₁`. -/
theorem isLaurentPolynomial_a₂Pattern (P : Type*) [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)] :
    let z := (a₂Pattern P).cluster (((RegularTree.root.step 0).step 1).step 0) 0
    z = (1 + AmbientField.var 0) / AmbientField.var 1 ∧
      IsLaurentPolynomial (a₂Pattern P) .root z := by
  refine ⟨a₂Pattern_cluster_three P, ?_⟩
  rw [a₂Pattern_cluster_three, div_eq_mul_inv]
  exact mul_mem (add_mem (one_mem _) (isLaurentPolynomial_generators _ .root 0).1)
    (isLaurentPolynomial_generators _ .root 1).2

/-- Neither `1 / (1 + x_i)` nor `1 / 2` is a Laurent polynomial in the initial cluster: only
monomials are inverted, and the coefficients are integral. -/
theorem not_isLaurentPolynomial [Fintype I] (M : ExchangePattern P I) (i : I) :
    ¬ IsLaurentPolynomial M .root (1 + M.cluster .root i)⁻¹ ∧
      ¬ IsLaurentPolynomial M .root (2 : AmbientField P I)⁻¹ :=
  ⟨inv_one_add_var_notMem i, inv_two_notMem⟩

end FurtherTheorems.ExchangePatternsTest
