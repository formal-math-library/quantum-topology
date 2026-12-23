import Canon.Cluster.ToricSeedCluster
import Canon.Lemmas.Cluster.ToricSeedMutation

/-!
# Tests for the cluster and the coefficients of a quantum seed

The elements `X_i` of a pair that gives a quantum seed are pairwise distinct, so the free
generating set has as many elements as there are indices, the cluster as many as there are
exchangeable indices, and the coefficients are exactly the `X_i` at the indices that are not
exchangeable.  The cluster and the coefficients are disjoint and make up the free generating
set, whose elements quasi-commute.  The cluster does not depend on the pair that gives the seed.
A mutation in the direction of an exchangeable index changes the element of the cluster at that
index only, replacing it by the sum of two monomials of the quantum exchange relation, which is
not in the old cluster, and keeps the coefficients.  The inverse of an element of the cluster
is not in the cluster.  For the seed of rank two with one exchangeable index the cluster is
`{X₀}` and the coefficients are `{X₁}`; for a seed of type `B₂`, whose exchange matrix is not
skew-symmetric, the cluster is `{X₀, X₁}` and there are no coefficients.
-/

namespace Cluster

namespace ToricSeedClusterSanity

open Skein Matrix ToricSeed

section General

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The elements `X_i` of a pair at distinct indices are distinct. -/
theorem var_injective (S : Labelling ω ι) : Function.Injective S.var := by
  intro i j h
  by_contra hij
  have h1 := congrFun (S.isToricFrame.linearIndependent.injective h) i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
  exact one_ne_zero h1

/-- The cluster of the quantum seed of a pair `(M, B̃)` is the set of the `X_j = M(e_j)` at the
exchangeable indices `j`. -/
theorem cluster_toSeed (S : Labelling ω ι) :
    cluster S.toSeed = {x | ∃ j ∈ S.ex, x = S.M (Pi.single j 1)} := by
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

/-- `X_i` lies in the cluster exactly when `i` is exchangeable. -/
theorem var_mem_cluster_iff (S : Labelling ω ι) (i : ι) :
    S.var i ∈ cluster S.toSeed ↔ i ∈ S.ex :=
  (var_injective S).mem_set_image

/-- Pairs that differ by a relabelling of the indices have the same cluster, although their
elements `X_i` are numbered in another way. -/
theorem cluster_eq_of_isRelabelling {σ : Equiv.Perm ι} {S S' : Labelling ω ι}
    (h : S.IsRelabelling σ S') :
    cluster S'.toSeed = cluster S.toSeed ∧ ∀ i, S'.var (σ i) = S.var i :=
  ⟨congrArg cluster (Labelling.toSeed_eq_iff.2 ⟨σ, h⟩).symm, h.var_apply⟩

/-- The cluster is a subset of the free generating set. -/
theorem cluster_subset_freeGeneratingSet (s : ToricSeed ω ι) :
    cluster s ⊆ freeGeneratingSet s := by
  induction s using Quot.ind
  exact Set.image_subset_range _ _

/-- The coefficients are the elements `X_i` at the indices `i` that are not exchangeable: what
is left of the free generating set when the cluster is taken away. -/
theorem coefficients_toSeed (S : Labelling ω ι) :
    freeGeneratingSet S.toSeed \ cluster S.toSeed = S.var '' {i | i ∉ S.ex} ∧
      coefficients S.toSeed = S.var '' {i | i ∉ S.ex} := by
  have h : freeGeneratingSet S.toSeed \ cluster S.toSeed = S.var '' {i | i ∉ S.ex} := by
    change Set.range S.var \ S.var '' ↑S.ex = _
    rw [← Set.image_univ, ← Set.image_sdiff (var_injective S)]
    congr 1
    ext i
    simp
  exact ⟨h, h⟩

/-- `X_i` is a coefficient exactly when it is not in the cluster, that is, when `i` is not
exchangeable. -/
theorem var_mem_coefficients_iff (S : Labelling ω ι) (i : ι) :
    (S.var i ∈ coefficients S.toSeed ↔ S.var i ∉ cluster S.toSeed) ∧
      (S.var i ∈ coefficients S.toSeed ↔ i ∉ S.ex) := by
  have h : S.var i ∈ coefficients S.toSeed ↔ i ∉ S.ex := by
    rw [(coefficients_toSeed S).2]
    exact (var_injective S).mem_set_image
  exact ⟨h.trans (not_congr (var_mem_cluster_iff S i)).symm, h⟩

/-- The cluster and the coefficients make up the free generating set. -/
theorem cluster_union_coefficients (s : ToricSeed ω ι) :
    cluster s ∪ coefficients s = freeGeneratingSet s :=
  Set.union_sdiff_cancel (cluster_subset_freeGeneratingSet s)

/-- No element is both in the cluster and a coefficient. -/
theorem disjoint_cluster_coefficients (s : ToricSeed ω ι) :
    Disjoint (cluster s) (coefficients s) :=
  Set.disjoint_sdiff_right

/-- The cluster of the quantum seed of a pair has as many elements as the pair has exchangeable
indices. -/
theorem ncard_cluster (S : Labelling ω ι) : (cluster S.toSeed).ncard = S.ex.card := by
  change (S.var '' ↑S.ex).ncard = _
  rw [Set.ncard_image_of_injective _ (var_injective S), Set.ncard_coe_finset]

/-- The cluster and the coefficients have together as many elements as there are indices. -/
theorem ncard_cluster_add_ncard_coefficients (s : ToricSeed ω ι) :
    (cluster s).ncard + (coefficients s).ncard = Fintype.card ι := by
  induction s using Quot.ind with
  | mk S =>
    have hfin : (S.var '' (S.ex : Set ι)).Finite := (Finset.finite_toSet S.ex).image S.var
    have h1 : (Set.range S.var).ncard = Fintype.card ι := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ (var_injective S), Set.ncard_univ,
        Nat.card_eq_fintype_card]
    change (S.var '' ↑S.ex).ncard + (Set.range S.var \ S.var '' ↑S.ex).ncard = _
    rw [Set.ncard_sdiff (Set.image_subset_range _ _) hfin, h1]
    have h2 : (S.var '' (S.ex : Set ι)).ncard ≤ (Set.range S.var).ncard :=
      Set.ncard_le_ncard (Set.image_subset_range _ _) (Set.finite_range _)
    rw [h1] at h2
    omega

/-- Any two elements of the cluster or of the coefficients quasi-commute. -/
theorem quasi_commute (s : ToricSeed ω ι)
    {x y : QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω}
    (hx : x ∈ cluster s ∪ coefficients s) (hy : y ∈ cluster s ∪ coefficients s) :
    ∃ n : ℤ, x * y = qHalf ^ n • (y * x) := by
  rw [cluster_union_coefficients] at hx hy
  induction s using Quot.ind with
  | mk S =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    refine ⟨2 * S.frameMatrix i j, ?_⟩
    have h := S.isFrameMatrix_frameMatrix.2 (Pi.single i 1) (Pi.single j 1)
    have h' : S.M (Pi.single i 1) * S.M (Pi.single j 1) =
        qHalf ^ (2 * S.frameMatrix i j) • (S.M (Pi.single j 1) * S.M (Pi.single i 1)) := by
      simpa only [mulVec_single_one, single_one_dotProduct, col_apply] using h
    exact h'

/-! ### Mutations -/

/-- A mutation in the direction of the exchangeable index `k` keeps the elements `X_j` with
`j ≠ k`. -/
theorem var_mutate_of_ne (S : Labelling ω ι) (k : S.ex) (j : ι) (hj : j ≠ k) :
    (S.mutate k).var j = S.var j := by
  change S.mutationFrame k 1 (Pi.single j 1) = S.M (Pi.single j 1)
  rw [S.mutationFrame_eq]
  exact (S.seedAt k).mutM_of_eq_zero (S.idx k) (Pi.single_eq_of_ne (Ne.symm hj) 1)

/-- A mutation in the direction of the exchangeable index `k` replaces the element `X_k` by the
sum of two monomials of the quantum exchange relation. -/
theorem var_mutate_self (S : Labelling ω ι) (k : S.ex) :
    (S.mutate k).var k =
      S.M (fun i => max 0 (S.B i k) - (Pi.single (k : ι) 1 : ι → ℤ) i) +
        S.M fun i => max 0 (-S.B i k) - (Pi.single (k : ι) 1 : ι → ℤ) i := by
  change S.mutationFrame k 1 (Pi.single (k : ι) 1) = _
  rw [S.mutationFrame_eq, add_comm]
  have h := (S.seedAt k).mutM_single (S.idx k)
  rw [QuantumSeed.exch, S.seedAt_ePlus, S.seedAt_eMinus] at h
  exact h

/-- The sum of the two monomials of the quantum exchange relation at the exchangeable index `k`
is an element of the cluster of the seed mutated in the direction `k`. -/
theorem exchange_mem_cluster_mutate (S : Labelling ω ι) (k : S.ex) :
    S.M (fun i => max 0 (S.B i k) - (Pi.single (k : ι) 1 : ι → ℤ) i) +
      S.M (fun i => max 0 (-S.B i k) - (Pi.single (k : ι) 1 : ι → ℤ) i) ∈
      cluster (S.mutate k).toSeed := by
  rw [← var_mutate_self]
  exact (var_mem_cluster_iff (S.mutate k) k).2 k.2

/-- A mutation in the direction of the exchangeable index `k` changes the element of the cluster
at `k` only: the other elements of the two clusters are the same. -/
theorem cluster_mutate_diff (S : Labelling ω ι) (k : S.ex) :
    cluster (S.mutate k).toSeed \ {(S.mutate k).var k} = cluster S.toSeed \ {S.var k} := by
  have h1 : ∀ T : Labelling ω ι, T.ex = S.ex →
      cluster T.toSeed \ {T.var k} = T.var '' (↑S.ex \ {(k : ι)}) := fun T hT => by
    change T.var '' ↑T.ex \ {T.var k} = _
    rw [hT, Set.image_sdiff (var_injective T), Set.image_singleton]
  rw [h1 (S.mutate k) rfl, h1 S rfl]
  exact Set.image_congr fun j hj => var_mutate_of_ne S k j hj.2

/-- The new element of the cluster is not in the cluster of the seed that is mutated, so that
the two clusters are different. -/
theorem var_mutate_not_mem_cluster (S : Labelling ω ι) (k : S.ex) :
    (S.mutate k).var k ∉ cluster S.toSeed ∧ cluster (S.mutate k).toSeed ≠ cluster S.toSeed := by
  have h1 : (S.mutate k).var k ∉ cluster S.toSeed := by
    rintro ⟨j, -, hj⟩
    rw [var_mutate_self] at hj
    refine S.isToricFrame.add_ne ?_ (Pi.single j 1) hj.symm
    have h := (S.seedAt k).ePlus_ne_eMinus (S.idx k)
    rw [S.seedAt_ePlus, S.seedAt_eMinus] at h
    exact fun h' => h h'.symm
  refine ⟨h1, fun h => h1 ?_⟩
  rw [← h]
  exact (var_mem_cluster_iff (S.mutate k) k).2 k.2

/-- A mutation keeps the coefficients. -/
theorem coefficients_mutate (S : Labelling ω ι) (k : S.ex) :
    coefficients (S.mutate k).toSeed = coefficients S.toSeed := by
  rw [(coefficients_toSeed _).2, (coefficients_toSeed _).2]
  refine Set.image_congr fun j hj => var_mutate_of_ne S k j fun hjk => hj ?_
  rw [hjk]
  exact k.2

/-- The inverse of an element of the cluster is not in the cluster. -/
theorem inv_not_mem_cluster (s : ToricSeed ω ι)
    {x : QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω} (hx : x ∈ cluster s) :
    x⁻¹ ∉ cluster s := by
  induction s using Quot.ind with
  | mk S =>
    obtain ⟨i, hi, rfl⟩ := hx
    rintro ⟨j, -, hj⟩
    have h1 : S.M (Pi.single j 1) = S.M (-Pi.single i 1) :=
      hj.trans ((S.seedAt ⟨i, hi⟩).M_neg (Pi.single i 1)).symm
    have h2 := congrFun (S.isToricFrame.linearIndependent.injective h1) i
    rw [Pi.neg_apply, Pi.single_eq_same] at h2
    by_cases h : i = j
    · rw [h, Pi.single_eq_same] at h2
      exact absurd h2 (by decide)
    · rw [Pi.single_eq_of_ne h] at h2
      exact absurd h2 (by decide)

end General

/-! ### Examples -/

/-- The cluster of the seed of rank two with the exchangeable index `0` is `{X₀}`, its
coefficients are `{X₁}`, and the coefficient `X₁` is not in the cluster. -/
theorem cluster_rankTwo (n : ℤ) (hn : 0 < n) :
    cluster (Labelling.rankTwo n hn).toSeed =
        {TorusModel.monomial qHalf !![0, -1; 1, 0] (Pi.single 0 1)} ∧
      coefficients (Labelling.rankTwo n hn).toSeed =
        {TorusModel.monomial qHalf !![0, -1; 1, 0] (Pi.single 1 1)} ∧
      TorusModel.monomial qHalf !![0, -1; 1, 0] (Pi.single 1 1) ∉
        cluster (Labelling.rankTwo n hn).toSeed := by
  have h0 : cluster (Labelling.rankTwo n hn).toSeed =
      {TorusModel.monomial qHalf !![0, -1; 1, 0] (Pi.single 0 1)} := by
    change (Labelling.rankTwo n hn).var '' ↑({0} : Finset (Fin 2)) = _
    rw [Finset.coe_singleton, Set.image_singleton]
    rfl
  refine ⟨h0, ?_, ?_⟩
  · rw [(coefficients_toSeed _).2]
    have h : {i : Fin 2 | i ∉ (Labelling.rankTwo n hn).ex} = {1} := by
      ext i
      change i ∉ ({0} : Finset (Fin 2)) ↔ i ∈ ({1} : Set (Fin 2))
      fin_cases i <;> simp
    rw [h, Set.image_singleton]
    rfl
  · rw [h0]
    intro h
    have h1 := congrFun ((TorusModel.linearIndependent_monomial qHalf _).injective
      (Set.mem_singleton_iff.1 h)) 0
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h1
    exact zero_ne_one h1

/-- The skew-symmetric matrix of the toric frame of the seed of type `B₂`. -/
def ΛB₂ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- The matrix `ΛB₂` is skew-symmetric. -/
theorem ΛB₂_skew : ∀ i j, ΛB₂ i j = -ΛB₂ j i := fun i j => by
  fin_cases i <;> fin_cases j <;> rfl

/-- A pair of type `B₂`, with both indices exchangeable: the exchange matrix `!![0, 1; -2, 0]`
is skew-symmetrizable and not skew-symmetric, and `Bᵀ * Λ` is the diagonal matrix with the
entries `2` and `1`. -/
noncomputable def typeB₂ : Labelling (TorusModel.form ΛB₂) (Fin 2) :=
  Labelling.standard ΛB₂ ΛB₂_skew Finset.univ
    (Matrix.of fun i j => (!![0, 1; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j)
    (fun j => ![2, 1] j) (fun j => by
      obtain ⟨j, hj⟩ := j
      fin_cases j <;> simp) (fun j i => by
      obtain ⟨j, hj⟩ := j
      fin_cases j <;> fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ΛB₂])

/-- The exchange matrix of the pair of type `B₂` is not skew-symmetric; its cluster is
`{X₀, X₁}`, the whole free generating set, and it has no coefficients. -/
theorem cluster_typeB₂ :
    typeB₂.B 1 ⟨0, Finset.mem_univ _⟩ ≠ -typeB₂.B 0 ⟨1, Finset.mem_univ _⟩ ∧
      cluster typeB₂.toSeed = {TorusModel.monomial qHalf ΛB₂ (Pi.single 0 1),
        TorusModel.monomial qHalf ΛB₂ (Pi.single 1 1)} ∧
      coefficients typeB₂.toSeed = ∅ := by
  refine ⟨by decide, ?_, ?_⟩
  · change typeB₂.var '' ↑(Finset.univ : Finset (Fin 2)) = _
    rw [Finset.coe_univ, Set.image_univ]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  · rw [(coefficients_toSeed _).2]
    have h : {i : Fin 2 | i ∉ typeB₂.ex} = ∅ := by
      ext i
      change i ∉ (Finset.univ : Finset (Fin 2)) ↔ i ∈ (∅ : Set (Fin 2))
      simp
    rw [h, Set.image_empty]

end ToricSeedClusterSanity

end Cluster
