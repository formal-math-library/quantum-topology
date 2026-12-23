import Canon.Cluster.FieldSeedCluster.Sanity
import Canon.Cluster.FieldSeedMutationAt
import Canon.Lemmas.Cluster.Bipartite.SeedBridge
import Mathlib.Tactic

/-!
# Tests for seed mutation in a field of rational functions

The mutation at a label keeps the other elements and puts at the label the one element that
satisfies the exchange relation of the source, the two products running over the positive and
over the negative entries of the column; its matrix is the mutated one. It is the map whose graph
is the relation of the mutation equivalence of seeds, and it gives the mutation of seeds with
coefficients in a tropical semifield.

On a seed the mutation gives a seed, which does not depend on the labels, it is undone by the
mutation at the same label, the new family is the old one with one element exchanged for an
element that is not in it, and the mutations of a seed are the seeds so obtained. Values: the
mutation of `1` with the zero matrix is `2`; in type `A₂` the family `(1, 3)` becomes `(4, 3)`
or `(1, 2 / 3)`; with the column `(0, 2, -3)` the family `(2, 3, 5)` becomes `(67, 3, 5)`; in
the field of rational functions in two indeterminates `(u₀, u₁)` becomes `((1 + u₁) / u₀, u₁)`.
-/

namespace Cluster.SkewSymmetrizableSeed

open ExchangeMatrixSanity

section Labelled

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}

/-! ### The new family and the new matrix -/

/-- The mutation at `k` keeps the elements at the other labels. -/
theorem mutationAt_fst_apply_of_ne (k : ex) (x : Fin m → F) (B : Matrix (Fin m) ex ℤ) {i : Fin m}
    (hi : i ≠ k) : (mutationAt k x B).1 i = x i :=
  Function.update_of_ne hi _ _

/-- The exchange relation as the source prints it, and the uniqueness of its solution: when the
element at `k` is not zero, the new element at `k` is the one element `y` for which the product
of the old element with `y` is the sum of two products of powers, over the labels `i` with
`b_ik > 0` with the exponents `b_ik`, and over the labels with `b_ik < 0` with the exponents
`-b_ik`. -/
theorem mul_eq_iff_eq_mutationAt_fst_apply (k : ex) (x : Fin m → F) (B : Matrix (Fin m) ex ℤ)
    (hk : x k ≠ 0) (y : F) :
    x k * y = ∏ i ∈ Finset.univ.filter (fun i => 0 < B i k), x i ^ B i k +
        ∏ i ∈ Finset.univ.filter (fun i => B i k < 0), x i ^ (-B i k) ↔
      y = (mutationAt k x B).1 k := by
  have e1 : ∏ i ∈ Finset.univ.filter (fun i => 0 < B i k), x i ^ B i k =
      ∏ i, x i ^ (B i k).toNat := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [← zpow_natCast, Int.toNat_of_nonneg h.le]
    · rw [Int.toNat_of_nonpos (not_lt.1 h), pow_zero]
  have e2 : ∏ i ∈ Finset.univ.filter (fun i => B i k < 0), x i ^ (-B i k) =
      ∏ i, x i ^ (-B i k).toNat := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    · rw [Int.toNat_of_nonpos (by omega), pow_zero]
  have e3 : (mutationAt k x B).1 k =
      (∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) / x k :=
    Function.update_self _ _ _
  rw [e1, e2, e3, eq_div_iff hk, mul_comm]

/-- The column of the label `k` of the matrix changes sign. -/
theorem mutationAt_snd_apply_col (k : ex) (x : Fin m → F) (B : Matrix (Fin m) ex ℤ) (i : Fin m) :
    (mutationAt k x B).2 i k = -B i k :=
  matrixMutation_apply_col _ B k i

/-- The row of the label `k` of the matrix changes sign. -/
theorem mutationAt_snd_apply_row (k : ex) (x : Fin m → F) (B : Matrix (Fin m) ex ℤ) (j : ex) :
    (mutationAt k x B).2 k j = -B k j :=
  matrixMutation_apply_row _ B k j

/-- The other entries of the matrix follow the exchange relation of matrices: `b_ij` becomes
`b_ij + (|b_ik| b_kj + b_ik |b_kj|) / 2`. -/
theorem mutationAt_snd_apply_of_ne (k : ex) (x : Fin m → F) (B : Matrix (Fin m) ex ℤ) (i : Fin m)
    (j : ex) (hi : i ≠ k) (hj : j ≠ k) :
    (mutationAt k x B).2 i j = B i j + (|B i k| * B k j + B i k * |B k j|) / 2 := by
  have h := matrixMutation_val B k j i
  rw [if_neg (by
    rintro (e | e)
    · exact hi e.symm
    · exact hj e.symm)] at h
  exact h

/-- Where the element at `k` is zero, which does not happen for a seed, the new element at `k`
is zero. -/
theorem mutationAt_fst_apply_of_eq_zero (k : ex) (x : Fin m → F) (B : Matrix (Fin m) ex ℤ)
    (hk : x k = 0) : (mutationAt k x B).1 k = 0 := by
  simp [mutationAt, hk]

/-! ### Links -/

/-- Link with the relation from which the mutation equivalence of seeds is made: when the
element at `k` is not zero, a pair is the mutation of `(x, B)` in the direction `k` exactly when
it is the value of the map. -/
theorem isMutationAt_iff_eq_mutationAt (k : ex) (x x' : Fin m → F) (B B' : Matrix (Fin m) ex ℤ)
    (hk : x k ≠ 0) : IsMutationAt k x B x' B' ↔ (x', B') = mutationAt k x B := by
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := h.unique hk (exists_isMutationAt k x B hk)
    rfl
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact exists_isMutationAt k x B hk

/-! ### Values -/

/-- With the zero matrix and one exchangeable label, both monomials are `1`: over the rationals
the mutation of the family `(1, 5)` at the first label is `(2, 5)`. -/
theorem mutationAt_one_five :
    mutationAt (F := ℚ) (ex := {0}) ⟨0, by simp⟩ ![1, 5] 0 = (![2, 5], 0) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i
    · simp [mutationAt]
      norm_num
    · simp [mutationAt]
  · ext i j
    simp [mutationAt, matrixMutation]

/-- Type `A₂` over the rationals: the mutation of the family `(1, 3)` at the first label is
`(4, 3)`, as `1 * 4 = 1 + 3`, and the one at the second label is `(1, 2 / 3)`, as
`3 * (2 / 3) = 1 + 1`; both have the opposite matrix. -/
theorem mutationAt_a2_rat :
    mutationAt (F := ℚ) ⟨0, Finset.mem_univ _⟩ ![1, 3] a2 = (![4, 3], -a2) ∧
      mutationAt (F := ℚ) ⟨1, Finset.mem_univ _⟩ ![1, 3] a2 = (![1, 2 / 3], -a2) := by
  refine ⟨Prod.ext (funext fun i => ?_) (by decide), Prod.ext (funext fun i => ?_) (by decide)⟩
  · fin_cases i
    · simp [mutationAt, a2, Fin.prod_univ_two]
      norm_num
    · simp [mutationAt]
  · fin_cases i
    · simp [mutationAt]
    · simp [mutationAt, a2, Fin.prod_univ_two]
      norm_num

/-- A column with the entries `2` and `-3` in two rows that are not exchangeable. -/
def column : Matrix (Fin 3) ({0} : Finset (Fin 3)) ℤ :=
  Matrix.of fun i _ => ![0, 2, -3] i

/-- The entries of the column are the exponents of the two monomials: over the rationals the
mutation of the family `(2, 3, 5)` at the first label is `(67, 3, 5)`, as
`2 * 67 = 3 ^ 2 + 5 ^ 3`, and the column changes sign. -/
theorem mutationAt_two_three_five :
    mutationAt (F := ℚ) ⟨0, by simp⟩ ![2, 3, 5] column =
      (![67, 3, 5], Matrix.of fun i _ => ![0, -2, 3] i) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i
    · simp [mutationAt, column, Fin.prod_univ_three]
      norm_num
    · simp [mutationAt]
    · simp [mutationAt]
  · ext i j
    have hj : j = ⟨0, by simp⟩ := Subtype.ext (Finset.mem_singleton.1 j.2)
    subst hj
    fin_cases i <;> simp [mutationAt, matrixMutation, column]

end Labelled

section Seeds

variable {F : Type*} [Field F] [Algebra ℚ F] {m n : ℕ} {ex : Finset (Fin m)}

/-! ### Mutation of seeds -/

/-- The mutation of a seed is a seed: the map carries a family, a set of labels and a matrix
that make a seed to a family and a matrix that make a seed with the same set of labels. -/
theorem isLabelling_mutationAt {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) (k : ex) :
    IsLabelling n (mutationAt k x B).1 ex (mutationAt k x B).2 :=
  h.of_isMutationAt (exists_isMutationAt k x B (h.1.1.ne_zero k))

/-- Seed mutation is an involution: mutating a seed twice at the same label gives it back. -/
theorem mutationAt_mutationAt {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) (k : ex) :
    mutationAt k (mutationAt k x B).1 (mutationAt k x B).2 = (x, B) := by
  have hm := exists_isMutationAt k x B (h.1.1.ne_zero k)
  exact ((isMutationAt_iff_eq_mutationAt k _ x _ B
    ((isLabelling_mutationAt h k).1.1.ne_zero k)).1 (hm.symm (h.apply_self_eq_zero k))).symm

/-- The mutations of a seed, in the sense of the mutation equivalence of seeds, are the seeds
given by the values of the map at the exchangeable labels, on any one family, set of labels and
matrix that give the seed. -/
theorem isMutation_mk_iff_exists_mutationAt {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) (S' : SkewSymmetrizableSeed F m n) :
    IsMutation (mk x ex B h) S' ↔
      ∃ k : ex, S' = mk (mutationAt k x B).1 ex (mutationAt k x B).2
        (isLabelling_mutationAt h k) := by
  rw [isMutation_mk_iff h]
  constructor
  · rintro ⟨k, x', B', h', hm, rfl⟩
    refine ⟨k, ?_⟩
    obtain ⟨rfl, rfl⟩ := hm.unique (h.1.1.ne_zero k) (exists_isMutationAt k x B (h.1.1.ne_zero k))
    rfl
  · rintro ⟨k, rfl⟩
    exact ⟨k, _, _, isLabelling_mutationAt h k, exists_isMutationAt k x B (h.1.1.ne_zero k), rfl⟩

/-- The mutated seed does not depend on the labels: when a second family, set of labels and
matrix are the first relabelled by `σ`, the mutation of the second at the label `σ k` gives the
same seed as the mutation of the first at `k`. -/
theorem mk_mutationAt_of_isRelabelling {σ : Equiv.Perm (Fin m)} {x y : Fin m → F}
    {ey : Finset (Fin m)} {B : Matrix (Fin m) ex ℤ} {By : Matrix (Fin m) ey ℤ}
    (h : IsLabelling n x ex B) (hy : IsLabelling n y ey By)
    (r : IsRelabelling σ x ex B y ey By) (k : ex) :
    mk (mutationAt ⟨σ k, (r.2.1 k).2 k.2⟩ y By).1 ey (mutationAt ⟨σ k, (r.2.1 k).2 k.2⟩ y By).2
        (isLabelling_mutationAt hy _) =
      mk (mutationAt k x B).1 ex (mutationAt k x B).2 (isLabelling_mutationAt h k) := by
  obtain ⟨y', By', hm', r'⟩ := (exists_isMutationAt k x B (h.1.1.ne_zero k)).relabel r
  obtain ⟨rfl, rfl⟩ := hm'.unique (hy.1.1.ne_zero _)
    (exists_isMutationAt _ y By (hy.1.1.ne_zero _))
  exact ((mk_eq_mk_iff (isLabelling_mutationAt h k) (isLabelling_mutationAt hy _)).2 ⟨σ, r'⟩).symm

/-- The new family of a seed, as a set: the old one with the element at `k` taken away and the
new element put in. -/
theorem range_mutationAt_fst {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) (k : ex) :
    Set.range (mutationAt k x B).1 = insert ((mutationAt k x B).1 k) (Set.range x \ {x k}) := by
  ext a
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = k
    · exact Or.inl (by rw [hi])
    · refine Or.inr ⟨⟨i, (mutationAt_fst_apply_of_ne k x B hi).symm⟩, ?_⟩
      rw [mutationAt_fst_apply_of_ne k x B hi]
      exact fun e => hi (h.injective e)
  · rintro (rfl | ⟨⟨i, rfl⟩, hne⟩)
    · exact ⟨k, rfl⟩
    · exact ⟨i, mutationAt_fst_apply_of_ne k x B fun e => hne (by rw [e])⟩

/-- The mutation of a seed keeps its coefficients and exchanges the element at `k` of its cluster
for the new element. -/
theorem cluster_coefficients_mk_mutationAt {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) (k : ex) :
    (mk (mutationAt k x B).1 ex (mutationAt k x B).2 (isLabelling_mutationAt h k)).coefficients =
        (mk x ex B h).coefficients ∧
      (mk (mutationAt k x B).1 ex (mutationAt k x B).2 (isLabelling_mutationAt h k)).cluster =
        insert ((mutationAt k x B).1 k) ((mk x ex B h).cluster \ {x k}) :=
  IsMutationAt.cluster_coefficients h (isLabelling_mutationAt h k)
    (exists_isMutationAt k x B (h.1.1.ne_zero k))

/-- The new element of a mutated seed is not an element of the seed that is mutated. -/
theorem mutationAt_fst_apply_notMem_range {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) (k : ex) : (mutationAt k x B).1 k ∉ Set.range x := by
  have hm := exists_isMutationAt k x B (h.1.1.ne_zero k)
  rw [← cluster_union_coefficients h]
  rintro (hc | hc)
  · exact IsMutationAt.notMem_cluster h (isLabelling_mutationAt h k) hm hc
  · rw [← (cluster_coefficients_mk_mutationAt h k).1] at hc
    exact Set.disjoint_left.1 (disjoint_cluster_coefficients _)
      ((mem_cluster_mk (isLabelling_mutationAt h k) _).2 ⟨k, k.2, rfl⟩) hc

/-- A seed is never its own mutation. -/
theorem mutationAt_ne {x : Fin m → F} {B : Matrix (Fin m) ex ℤ} (h : IsLabelling n x ex B)
    (k : ex) : mutationAt k x B ≠ (x, B) := fun e =>
  mutationAt_fst_apply_notMem_range h k ⟨k, by rw [e]⟩

end Seeds

/-! ### Seeds with tropical coefficients -/

section Tropical

open ClusterAlgebra

variable {n : ℕ} (S : SemifieldSeed (FreeTropicalSemifield (Fin n))
  (AmbientField (FreeTropicalSemifield (Fin n)) (Fin n)) (Fin n))

/-- The extended family and matrix of a seed with coefficients in the tropical semifield of `n`
generators: the cluster followed by the generators, and the exchange matrix above the exponents of
the coefficients. -/
noncomputable def extended :
    (Fin (n + n) → AmbientField (FreeTropicalSemifield (Fin n)) (Fin n)) ×
      Matrix (Fin (n + n)) (mutableLabels n) ℤ :=
  (Fin.append S.x fun s => SemifieldSeed.coeff (FreeTropicalSemifield.generator s),
    Matrix.of fun i j => Fin.append (fun i => S.B i (mutableVertex j))
      (fun s => (S.y (mutableVertex j)).toAdd s) i)

/-- Link with the mutation of seeds with coefficients in a semifield: for tropical coefficients
that is the mutation of the extended family and matrix. -/
theorem mutationAt_extended (k : Fin n) :
    mutationAt (mutableEquiv n k) (extended S).1 (extended S).2 = extended (S.mutate k) := by
  have h : IsCoefficientImage S (RingHom.id _)
      (fun s => SemifieldSeed.coeff (FreeTropicalSemifield.generator s)) (extended S) := by
    constructor <;> intros <;> simp [extended, -Fin.natAdd_eq_addNat]
  have h' := h.mutationAt (fun p => ?_) (fun s => ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero)
    k
  · refine Prod.ext (funext fun u => ?_) (Matrix.ext fun u j => ?_)
    · refine Fin.addCases (fun i => ?_) (fun s => ?_) u
      · simpa [extended] using h'.cluster i
      · simpa [extended, -Fin.natAdd_eq_addNat] using h'.frozen s
    · obtain ⟨j, rfl⟩ := (mutableEquiv n).surjective j
      refine Fin.addCases (fun i => ?_) (fun s => ?_) u
      · simpa [extended] using h'.principal i j
      · simpa [extended, -Fin.natAdd_eq_addNat] using (h'.exponent s j).symm
  · have hp : p = ∏ s, FreeTropicalSemifield.generator s ^ p.toAdd s := by
      refine Multiplicative.toAdd.injective (Finsupp.ext fun s => ?_)
      rw [toAdd_prod, Finsupp.finsetSum_apply, Finset.sum_eq_single s]
      · simp [FreeTropicalSemifield.generator]
      · intro t _ ht
        simp [FreeTropicalSemifield.generator, Finsupp.single_eq_of_ne (Ne.symm ht)]
      · exact fun h => absurd (Finset.mem_univ s) h
    have := congrArg (fun p => ((SemifieldSeed.coeff (F := AmbientField
      (FreeTropicalSemifield (Fin n)) (Fin n))).toHomUnits p).val) hp
    simpa [map_prod, map_zpow] using this

end Tropical

/-! ### In a field of rational functions -/

/-- Type `A₂` in the field of rational functions in two indeterminates `u₀`, `u₁`: the mutation
of the family `(u₀, u₁)` at the first label is `((1 + u₁) / u₀, u₁)`, with the opposite
matrix. -/
theorem mutationAt_indeterminates_a2 :
    mutationAt ⟨0, Finset.mem_univ _⟩ (indeterminates 2) a2 =
      (![(1 + indeterminates 2 1) / indeterminates 2 0, indeterminates 2 1], -a2) := by
  refine Prod.ext (funext fun i => ?_) (by decide)
  fin_cases i
  · simp [mutationAt, a2, Fin.prod_univ_two]
  · simp [mutationAt]

end Cluster.SkewSymmetrizableSeed
