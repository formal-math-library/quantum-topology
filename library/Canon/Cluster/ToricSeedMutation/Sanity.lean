import Canon.Cluster.ToricSeedMutation
import Canon.Lemmas.Cluster.ToricSeedMutation

/-!
# Tests for the mutation of quantum seeds given by a toric frame and an exchange matrix

The mutation of a quantum seed of Berenstein and Zelevinsky in a direction `k`: the new map
is a toric frame that does not depend on the sign, it agrees with the old frame on the vectors
vanishing at `k`, it sends the basis vector of `k` to the sum of two values of the old frame
(the quantum exchange relation), opposite vectors to inverse elements and multiples of that
basis vector to powers. Together with the mutated exchange matrix it is again a pair, with the
matrix `E_εᵀ * Λ_M * E_ε` of its form and the same integers in its compatibility condition;
mutating twice in the same direction gives the pair back, and relabelled pairs have relabelled
mutations. For pairs with a skew-symmetric principal part the mutation is the mutation of
quantum seeds of skew-symmetric type `Cluster.QuantumSeed.IsMutation`. The examples are the
seed of type `A₁` with one frozen index, and the same frame with a doubled exchange matrix,
which shows the Gaussian binomial coefficient in `q ^ (d k / 2)`.
-/

namespace Cluster

namespace ToricSeedMutationSanity

open Skein Matrix ToricSeed QuantumGroup

section General

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-! ### The matrix `E_ε` -/

/-- The entries of the image of a vector `c` under the matrix `E_ε`: the entry at `k` changes
sign, and the entry at any other index `i` grows by `max 0 (-ε * B i k) * c k`. -/
theorem signedE_mulVec_apply {ex : Finset ι} (B : Matrix ι ex ℤ) (k : ex) (ε : ℤˣ) (c : ι → ℤ)
    (i : ι) : (signedE B k ε *ᵥ c) i =
      if i = (k : ι) then -c k else c i + max 0 (-(ε : ℤ) * B i k) * c k :=
  ToricSeed.signedE_mulVec_apply B k ε c i

omit [Fintype ι] in
/-- The matrix `E_ε` is the matrix of Berenstein and Zelevinsky used in the mutation of quantum
seeds of skew-symmetric type, for the exchange matrix multiplied by `-ε`. -/
theorem signedE_eq_mutationE {ex : Finset ι} (B : Matrix ι ex ℤ) (k : ex) (ε : ℤˣ) :
    signedE B k ε = QuantumSeed.mutationE (-(ε : ℤ) • B) k := by
  ext i j
  simp [signedE, QuantumSeed.mutationE, max_comm]

/-- The matrix `E_ε` is an involution. -/
theorem signedE_mul_self {ex : Finset ι} (B : Matrix ι ex ℤ) (k : ex) (ε : ℤˣ) :
    signedE B k ε * signedE B k ε = 1 := by
  rw [signedE_eq_mutationE]
  exact QuantumSeed.mutationE_mul_self _ _

/-- The matrix `E_εᵀ * Λ_M * E_ε` of a pair does not depend on the sign `ε`. -/
theorem signedE_transpose_mul_mul_neg_one (S : Labelling ω ι) (k : S.ex) :
    (signedE S.B k (-1))ᵀ * S.frameMatrix * signedE S.B k (-1) =
      (signedE S.B k 1)ᵀ * S.frameMatrix * signedE S.B k 1 := by
  have h1 : signedE S.B k 1 = QuantumSeed.mutationE (S.seedAt k).B (S.idx k) := by
    ext i j
    simp [signedE, QuantumSeed.mutationE, Labelling.seedAt, Labelling.idx, max_comm]
  have h2 : signedE S.B k (-1) = QuantumSeed.mutationE (-(S.seedAt k).B) (S.idx k) := by
    ext i j
    simp [signedE, QuantumSeed.mutationE, Labelling.seedAt, Labelling.idx, max_comm]
  rw [h1, h2]
  exact (S.seedAt k).mutationE_neg_transpose_mul_mul (S.idx k)

/-! ### The integers of the compatibility condition -/

/-- The integers `d j` of the formula do not depend on the choice of the matrix of the form of
the toric frame: that matrix is unique, so that every integer matrix `Λ'` with the commutation
rule `M c * M d = q ^ Λ'(c, d) • (M d * M c)` gives the same entries of `Bᵀ * Λ'`. -/
theorem d_eq_of_isFrameMatrix (S : Labelling ω ι) {Λ' : Matrix ι ι ℤ}
    (h : IsFrameMatrix S.M Λ') (j : S.ex) : S.d j = (S.Bᵀ * Λ') j j := by
  rw [S.frameMatrix_eq h]
  rfl

/-- The integers `d j` of the formula are positive. -/
theorem d_pos (S : Labelling ω ι) (j : S.ex) : 0 < S.d j :=
  S.d_pos j

/-! ### The new toric frame -/

/-- The new map of a mutation sends the zero vector to `1`. -/
theorem mutation_fst_zero (S : Labelling ω ι) (k : S.ex) : (S.mutation k).1 0 = 1 := by
  change S.mutationFrame k 1 0 = 1
  rw [S.mutationFrame_eq]
  exact ((S.seedAt k).mutM_of_eq_zero (S.idx k) rfl).trans (S.seedAt k).M_zero

/-- The new map of a mutation in the direction `k` agrees with the old toric frame on the
vectors with entry `0` at `k`: the cluster variables other than that of `k` and the frozen
variables are unchanged. -/
theorem mutation_fst_of_apply_eq_zero (S : Labelling ω ι) (k : S.ex) (c : ι → ℤ)
    (hc : c k = 0) : (S.mutation k).1 c = S.M c := by
  change S.mutationFrame k 1 c = S.M c
  rw [S.mutationFrame_eq]
  exact (S.seedAt k).mutM_of_eq_zero (S.idx k) hc

/-- The quantum exchange relation: the new map of a mutation in the direction `k` sends the
basis vector of `k` to the sum of the values of the old toric frame at the positive part and
at the negative part of the column of `k`, each minus the basis vector of `k`. -/
theorem mutation_fst_single (S : Labelling ω ι) (k : S.ex) :
    (S.mutation k).1 (Pi.single (k : ι) 1) =
      S.M (fun i => max 0 (S.B i k) - (Pi.single (k : ι) 1 : ι → ℤ) i) +
        S.M fun i => max 0 (-S.B i k) - (Pi.single (k : ι) 1 : ι → ℤ) i := by
  change S.mutationFrame k 1 (Pi.single (k : ι) 1) = _
  rw [S.mutationFrame_eq, add_comm]
  have h := (S.seedAt k).mutM_single (S.idx k)
  rw [QuantumSeed.exch, S.seedAt_ePlus, S.seedAt_eMinus] at h
  exact h

/-- The new cluster variable of a mutation is not a value of the old toric frame. -/
theorem mutation_fst_single_ne (S : Labelling ω ι) (k : S.ex) (a : ι → ℤ) :
    (S.mutation k).1 (Pi.single (k : ι) 1) ≠ S.M a := by
  rw [mutation_fst_single]
  refine S.isToricFrame.add_ne ?_ a
  have h := (S.seedAt k).ePlus_ne_eMinus (S.idx k)
  rw [S.seedAt_ePlus, S.seedAt_eMinus] at h
  exact fun h' => h h'.symm

/-- The new map of a mutation sends opposite vectors to inverse elements. -/
theorem mutation_fst_neg (S : Labelling ω ι) (k : S.ex) (c : ι → ℤ) :
    (S.mutation k).1 (-c) = ((S.mutation k).1 c)⁻¹ := by
  change S.mutationFrame k 1 (-c) = (S.mutationFrame k 1 c)⁻¹
  rw [S.mutationFrame_eq]
  exact ((S.seedAt k).mutate (S.idx k)).M_neg c

/-- The new map of a mutation in the direction `k` sends the multiples of the basis vector of
`k` to the powers of the new cluster variable. -/
theorem mutation_fst_nsmul_single (S : Labelling ω ι) (k : S.ex) (n : ℕ) :
    (S.mutation k).1 (n • Pi.single (k : ι) 1) = (S.mutation k).1 (Pi.single (k : ι) 1) ^ n := by
  change S.mutationFrame k 1 (n • Pi.single (k : ι) 1) =
    S.mutationFrame k 1 (Pi.single (k : ι) 1) ^ n
  rw [S.mutationFrame_eq]
  exact (((S.seedAt k).mutate (S.idx k)).M_pow _ n).symm

/-- The new map of a mutation does not depend on the sign: the sign `-1` gives the same map as
the sign `1`. -/
theorem mutationFrame_neg_one (S : Labelling ω ι) (k : S.ex) :
    S.mutationFrame k (-1) = (S.mutation k).1 :=
  (S.mutationFrame_eq k (-1)).trans (S.mutationFrame_eq k 1).symm

/-- The formula for the new map of a mutation with the sign `-1`: at a vector `c` with
`0 ≤ c k` it is the sum of the values `M (E c - p bᵏ)` of the old toric frame with the Gaussian
binomial coefficients `(c k choose p)` in `q ^ (d k / 2)`, where `E` is the matrix `E_ε` with
the sign `-1`. -/
theorem mutation_fst_eq_sum_neg_one (S : Labelling ω ι) (k : S.ex) (c : ι → ℤ)
    (hc : 0 ≤ c k) :
    (S.mutation k).1 c = ∑ p ∈ Finset.range ((c k).toNat + 1),
      qBinomial (qHalf ^ S.d k) (c k).toNat p •
        S.M (signedE S.B k (-1) *ᵥ c - (p : ℤ) • fun i => S.B i k) := by
  rw [← mutationFrame_neg_one, Labelling.mutationFrame, if_pos hc, Labelling.mutationSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Units.val_neg,
    Units.val_one]
  ring

/-- The new map of a mutation is a toric frame. -/
theorem isToricFrame_mutation_fst (S : Labelling ω ι) (k : S.ex) :
    IsToricFrame qHalf ω (S.mutation k).1 :=
  S.isToricFrame_mutationFrame k 1

/-! ### The mutated pair -/

/-- The mutated exchange matrix has the opposite column at `k`. -/
theorem mutation_snd_apply_self (S : Labelling ω ι) (k : S.ex) (i : ι) :
    (S.mutation k).2 i k = -S.B i k :=
  matrixMutation_of_eq _ S.B k i k (Or.inr rfl)

/-- The mutation of a pair is again a pair of a toric frame and a compatible exchange matrix,
with the same exchangeable indices. The matrix of the form of its frame is
`E_εᵀ * Λ_M * E_ε`, and the integers of its compatibility condition are those of the given
pair. -/
theorem exists_labelling_mutation (S : Labelling ω ι) (k : S.ex) :
    ∃ S' : Labelling ω ι, S'.M = (S.mutation k).1 ∧ S'.ex = S.ex ∧
      (∀ (i : ι) (j : S'.ex) (j' : S.ex), (j : ι) = j' → S'.B i j = (S.mutation k).2 i j') ∧
      S'.frameMatrix = (signedE S.B k 1)ᵀ * S.frameMatrix * signedE S.B k 1 ∧
      ∀ (j : S'.ex) (j' : S.ex), (j : ι) = j' → S'.d j = S.d j' := by
  refine ⟨S.mutate k, rfl, rfl, fun i j j' h => ?_, S.mutate_frameMatrix k, fun j j' h => ?_⟩
  · have hj : j = j' := Subtype.ext h
    subst hj
    rfl
  · have hj : j = j' := Subtype.ext h
    subst hj
    exact S.mutate_d k j

/-- Mutation is an involution: the mutation of the mutated pair in the same direction is the
given pair. -/
theorem mutation_mutation (S S' : Labelling ω ι) (k : S.ex) (k' : S'.ex) (hk : (k' : ι) = k)
    (hM : S'.M = (S.mutation k).1) (hex : S'.ex = S.ex)
    (hB : ∀ (i : ι) (j : S'.ex) (j' : S.ex), (j : ι) = j' → S'.B i j = (S.mutation k).2 i j') :
    (S'.mutation k').1 = S.M ∧
      ∀ (i : ι) (j : S'.ex) (j' : S.ex), (j : ι) = j' → (S'.mutation k').2 i j = S.B i j' := by
  have hS' : S' = S.mutate k := Labelling.ext' hM hex hB
  obtain ⟨h1, h2⟩ := Labelling.mutation_congr hS' k' k hk
  obtain ⟨h3, h4⟩ := S.mutation_mutate k
  exact ⟨h1.trans h3, fun i j j' hj => (h2 i j j' hj).trans (h4 i j')⟩

/-- Relabelled pairs have relabelled mutations: the mutation is defined on quantum seeds. -/
theorem mutation_of_isRelabelling {σ : Equiv.Perm ι} {S S' : Labelling ω ι}
    (h : S.IsRelabelling σ S') (k : S.ex) (k' : S'.ex) (hk : (k' : ι) = σ k) :
    (∀ c : ι → ℤ, (S'.mutation k').1 c = (S.mutation k).1 fun i => c (σ i)) ∧
      ∀ (i : ι) (j : S.ex) (j' : S'.ex), (j' : ι) = σ j →
        (S'.mutation k').2 (σ i) j' = (S.mutation k).2 i j :=
  ⟨fun c => h.mutationFrame k k' hk 1 c, fun i j j' hj => h.matrixMutation k k' hk i j j' hj⟩

/-- The mutation is defined on the quantum seeds `Cluster.ToricSeed`: if two pairs give the
same quantum seed, then for every direction `k` of the first there is a direction `k'` of the
second such that the pairs made of the two mutations give the same quantum seed. -/
theorem exists_toSeed_mutation_eq {S S' : Labelling ω ι} (h : S.toSeed = S'.toSeed)
    (k : S.ex) :
    ∃ (k' : S'.ex) (T T' : Labelling ω ι), T.M = (S.mutation k).1 ∧ T.ex = S.ex ∧
      (∀ (i : ι) (j : T.ex) (j' : S.ex), (j : ι) = j' → T.B i j = (S.mutation k).2 i j') ∧
      T'.M = (S'.mutation k').1 ∧ T'.ex = S'.ex ∧
      (∀ (i : ι) (j : T'.ex) (j' : S'.ex), (j : ι) = j' → T'.B i j = (S'.mutation k').2 i j') ∧
      T.toSeed = T'.toSeed := by
  obtain ⟨σ, hσ⟩ := Labelling.toSeed_eq_iff.1 h
  have key : ∀ (S₁ : Labelling ω ι) (k₁ : S₁.ex) (i : ι) (j : (S₁.mutate k₁).ex) (j' : S₁.ex),
      (j : ι) = j' → (S₁.mutate k₁).B i j = (S₁.mutation k₁).2 i j' := by
    intro S₁ k₁ i j j' hj
    have hjj : j = j' := Subtype.ext hj
    subst hjj
    rfl
  refine ⟨⟨σ k, (hσ.2.1 k).2 k.2⟩, S.mutate k, S'.mutate ⟨σ k, (hσ.2.1 k).2 k.2⟩, rfl, rfl,
    key S k, rfl, rfl, key S' _, Labelling.toSeed_eq_iff.2 ⟨σ, hσ.mutate k _ rfl⟩⟩

/-! ### Quantum seeds of skew-symmetric type -/

/-- The mutation of a pair is the mutation of quantum seeds of skew-symmetric type: if a
quantum seed of skew-symmetric type has the toric frame of a pair, the opposite exchange
matrix and the matrix of the form of the frame as its compatibility matrix, then a quantum
seed made in the same way from the mutation of the pair is its mutation. -/
theorem isMutation_of_mutation (S : Labelling ω ι) (k : S.ex)
    (T T' : QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) S.ex)
    (hM : T.M = S.M) (hB : T.B = -S.B) (hΛ : T.Λ = S.frameMatrix)
    (hM' : T'.M = (S.mutation k).1) (hB' : T'.B = -(S.mutation k).2)
    (hΛ' : T'.Λ = (signedE S.B k 1)ᵀ * S.frameMatrix * signedE S.B k 1) :
    T.IsMutation k T' := by
  refine ⟨?_, ?_, fun α hα => ?_, ?_⟩
  · rw [hB', hB]
    ext i j
    by_cases h : i = (k : ι) ∨ j = k
    · rw [Matrix.neg_apply]
      change -matrixMutation (fun l : S.ex => (l : ι)) S.B k i j = _
      rw [matrixMutation_of_eq _ S.B k i j h, matrixMutation_of_eq _ (-S.B) k i j h]
      rfl
    · rw [not_or] at h
      rw [Matrix.neg_apply]
      change -matrixMutation (fun l : S.ex => (l : ι)) S.B k i j = _
      rw [matrixMutation_of_ne _ S.B k i j h.1 h.2, matrixMutation_of_ne _ (-S.B) k i j h.1 h.2]
      simp only [Matrix.neg_apply, neg_neg]
      have h1 := max_zero_sub_max_neg_zero (S.B i k)
      have h2 := max_zero_sub_max_neg_zero (S.B k j)
      linear_combination (-S.B k j) * h1 + S.B i k * h2
  · rw [hΛ', hΛ, hB, signedE_one]
  · rw [hM', hM]
    exact mutation_fst_of_apply_eq_zero S k α hα
  · rw [hM', hM, hB, mutation_fst_single, add_comm]
    simp only [Matrix.neg_apply, neg_neg, max_comm]

end General

/-! ### The seed of type `A₁` with one frozen index -/

section Examples

/-- The skew-symmetric matrix of the quantum torus with two generators `X₀` and `X₁` and the
relation `X₀ * X₁ = q⁻¹ • (X₁ * X₀)`. -/
def Λ₂ : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

/-- The matrix `Λ₂` is skew-symmetric. -/
theorem Λ₂_skew : ∀ i j, Λ₂ i j = -Λ₂ j i := fun i j => by
  fin_cases i <;> fin_cases j <;> rfl

/-- The mutation of the seed of type `A₁` with one frozen index, given by the standard frame
of `Λ₂` and the column `(0, 1)`: the new cluster variable is `X ^ (-1, 1) + X ^ (-1, 0)`. -/
theorem mutation_fst_single_Λ₂ (S : Labelling (TorusModel.form Λ₂) (Fin 2))
    (hM : S.M = TorusModel.monomial qHalf Λ₂)
    (hB : ∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then 1 else 0) (k : S.ex)
    (hk : (k : Fin 2) = 0) :
    (S.mutation k).1 (Pi.single 0 1) =
      TorusModel.monomial qHalf Λ₂ ![-1, 1] + TorusModel.monomial qHalf Λ₂ ![-1, 0] := by
  have h := mutation_fst_single S k
  rw [hk, hM] at h
  rw [h]
  congr 2
  · funext i
    fin_cases i <;> simp [hB]
  · funext i
    fin_cases i <;> simp [hB]

/-- The mutation of the pair of the standard frame of `Λ₂` and the doubled column `(0, 2)`,
whose compatibility condition has the integer `2`: the new map sends twice the first basis
vector to `X ^ (-2, 0) + (q + q⁻¹) • X ^ (-2, 2) + X ^ (-2, 4)`, with the Gaussian binomial
coefficient in `q = q ^ (d k / 2)`. -/
theorem mutation_fst_two_Λ₂ (S : Labelling (TorusModel.form Λ₂) (Fin 2))
    (hM : S.M = TorusModel.monomial qHalf Λ₂)
    (hB : ∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then 2 else 0) (k : S.ex)
    (hk : (k : Fin 2) = 0) :
    (S.mutation k).1 ![2, 0] =
      TorusModel.monomial qHalf Λ₂ ![-2, 0] +
        (((qHalf ^ (2 : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) +
          ((qHalf ^ (-2 : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) •
            TorusModel.monomial qHalf Λ₂ ![-2, 2] +
        TorusModel.monomial qHalf Λ₂ ![-2, 4] := by
  have hd : S.d k = 2 := by
    rw [S.d_of_monomial Λ₂_skew hM k, Fin.sum_univ_two, hB, hB, hk]
    simp [Λ₂]
  have hc : (![2, 0] : Fin 2 → ℤ) k = 2 := by rw [hk]; rfl
  have hvec : ∀ p : ℤ,
      signedE S.B k 1 *ᵥ ![2, 0] + (((1 : ℤˣ) : ℤ) * p) • (fun i => S.B i k) = ![-2, 2 * p] := by
    intro p
    funext i
    rw [Pi.add_apply, ToricSeed.signedE_mulVec_apply, hk]
    fin_cases i <;> simp [hB]
    ring
  change S.mutationFrame k 1 ![2, 0] = _
  rw [Labelling.mutationFrame, if_pos (by rw [hc]; norm_num), Labelling.mutationSum, hc, hd, hM]
  have h2 : (2 : ℤ).toNat = 2 := rfl
  rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have e0 := hvec 0
  have e1 := hvec 1
  have e2 := hvec 2
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at e0 e1 e2 ⊢
  rw [e0, e1, e2]
  simp [qBinomial, add_comm]

/-- The pair of the standard frame of `Λ₂` and the column `(0, 1)` exists: it is a pair whose
compatibility condition has the integer `1`, and its mutation at the index `0` has the new
cluster variable `X ^ (-1, 1) + X ^ (-1, 0)`.  So the value above is the value of an actual
mutation. -/
theorem exists_labelling_mutation_single_Λ₂ :
    ∃ (S : Labelling (TorusModel.form Λ₂) (Fin 2)) (k : S.ex),
      S.M = TorusModel.monomial qHalf Λ₂ ∧ (k : Fin 2) = 0 ∧
      (∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then 1 else 0) ∧ S.d k = 1 ∧
      (S.mutation k).1 (Pi.single 0 1) =
        TorusModel.monomial qHalf Λ₂ ![-1, 1] + TorusModel.monomial qHalf Λ₂ ![-1, 0] := by
  let S : Labelling (TorusModel.form Λ₂) (Fin 2) :=
    Labelling.standard Λ₂ Λ₂_skew {0} (Matrix.of fun i _ => if i = 1 then 1 else 0) (fun _ => 1)
      (fun _ => one_pos) (by decide)
  let k : S.ex := ⟨0, Finset.mem_singleton_self 0⟩
  have hB : ∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then 1 else 0 := fun _ _ => rfl
  refine ⟨S, k, rfl, rfl, hB, ?_, mutation_fst_single_Λ₂ S rfl hB k rfl⟩
  rw [S.d_of_monomial Λ₂_skew rfl k, Fin.sum_univ_two, hB, hB]
  simp [Λ₂, k]

/-- The pair of the standard frame of `Λ₂` and the doubled column `(0, 2)` exists: it is a pair
whose compatibility condition has the integer `2` (and not `-2`, which the balanced binomial
coefficient could not tell apart), and its mutation at the index `0` sends twice the first basis
vector to `X ^ (-2, 0) + (q + q⁻¹) • X ^ (-2, 2) + X ^ (-2, 4)`.  So the value above is the
value of an actual mutation. -/
theorem exists_labelling_mutation_two_Λ₂ :
    ∃ (S : Labelling (TorusModel.form Λ₂) (Fin 2)) (k : S.ex),
      S.M = TorusModel.monomial qHalf Λ₂ ∧ (k : Fin 2) = 0 ∧
      (∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then 2 else 0) ∧ S.d k = 2 ∧
      (S.mutation k).1 ![2, 0] =
        TorusModel.monomial qHalf Λ₂ ![-2, 0] +
          (((qHalf ^ (2 : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) +
            ((qHalf ^ (-2 : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) •
              TorusModel.monomial qHalf Λ₂ ![-2, 2] +
          TorusModel.monomial qHalf Λ₂ ![-2, 4] := by
  let S : Labelling (TorusModel.form Λ₂) (Fin 2) :=
    Labelling.standard Λ₂ Λ₂_skew {0} (Matrix.of fun i _ => if i = 1 then 2 else 0) (fun _ => 2)
      (fun _ => two_pos) (by decide)
  let k : S.ex := ⟨0, Finset.mem_singleton_self 0⟩
  have hB : ∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then 2 else 0 := fun _ _ => rfl
  refine ⟨S, k, rfl, rfl, hB, ?_, mutation_fst_two_Λ₂ S rfl hB k rfl⟩
  rw [S.d_of_monomial Λ₂_skew rfl k, Fin.sum_univ_two, hB, hB]
  simp [Λ₂, k]

/-- The matrix of the form of the toric frame of a pair is unique: the matrix `Λ₂` is the only
integer matrix with the commutation rule of the standard frame of `Λ₂`, so that the choice made
in the formula of the mutation is no choice. -/
theorem frameMatrix_unique_Λ₂ (S : Labelling (TorusModel.form Λ₂) (Fin 2))
    (hM : S.M = TorusModel.monomial qHalf Λ₂) {Λ' : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsFrameMatrix S.M Λ') : Λ' = Λ₂ :=
  (S.frameMatrix_eq h).trans (S.frameMatrix_of_monomial Λ₂_skew hM)

end Examples

end ToricSeedMutationSanity

end Cluster
