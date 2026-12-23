import Canon.Cluster.ToricSeedMutation
import Canon.Lemmas.Cluster.ToricSeed
import Canon.Lemmas.Cluster.MutationBinomial
import Canon.Lemmas.Cluster.ExchangeType

/-!
# The mutation of a pair of a toric frame and an exchange matrix

Everything here is a helper for proofs; no notion of the library is defined in this file.

The mutation of a quantum seed of Berenstein and Zelevinsky, given by a pair of a toric frame
and an exchange matrix, is compared with the mutation of the quantum seed of skew-symmetric
type obtained by freezing all exchangeable indices but one: the new map is the mutated frame
of that seed, for either sign. It follows that the new map is a toric frame, that the matrix
of its form is `E_εᵀ * Λ_M * E_ε`, and that this matrix is compatible with the mutated exchange
matrix, with the same integers. So the mutation is again a pair, and mutating twice in the
same direction gives the pair back.

## Main definitions and results

* `Cluster.ToricSeed.Labelling.mutationFrame_eq`: the new map is the mutated frame of a quantum
  seed of skew-symmetric type.
* `Cluster.ToricSeed.Labelling.mutation_col_dotProduct`: the compatibility of the mutated
  exchange matrix with the form of the new frame.
* `Cluster.ToricSeed.Labelling.mutate`: the mutated pair.
* `Cluster.ToricSeed.Labelling.mutate_mutate`: mutation is an involution.
-/

namespace Cluster

namespace ToricSeed

open Skein Matrix QuantumGroup

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The entries of the image of a vector under the matrix `E_ε`. -/
theorem signedE_mulVec_apply {ex : Finset ι} (B : Matrix ι ex ℤ) (k : ex) (ε : ℤˣ) (c : ι → ℤ)
    (i : ι) : (signedE B k ε *ᵥ c) i =
      if i = (k : ι) then -c k else c i + max 0 (-(ε : ℤ) * B i k) * c k := by
  have key : ∀ l : ι, signedE B k ε i l * c l =
      (if l = (k : ι) then (if i = (k : ι) then -1 else max 0 (-(ε : ℤ) * B i k)) * c k else 0) +
        (if i = l then (if i = (k : ι) then 0 else c i) else 0) := by
    intro l
    by_cases hl : l = (k : ι)
    · subst hl
      by_cases hi : i = (k : ι) <;> simp [signedE, hi]
    · by_cases hil : i = l
      · subst hil
        simp [signedE, hl]
      · simp [signedE, hl, hil]
  simp only [mulVec, dotProduct, key, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hi : i = (k : ι)
  · simp [hi]
  · simp [hi, add_comm]

omit [Fintype ι] in
/-- The matrix `E_ε` with the sign `1` is the matrix of Berenstein and Zelevinsky of the
opposite exchange matrix. -/
theorem signedE_one {ex : Finset ι} (B : Matrix ι ex ℤ) (k : ex) :
    signedE B k 1 = QuantumSeed.mutationE (-B) k := by
  ext i j
  simp [signedE, QuantumSeed.mutationE, max_comm]

namespace Labelling

variable (S : Labelling ω ι)

/-- The exchangeable index of the quantum seed `seedAt k` of a pair. -/
def idx (k : S.ex) : ({(k : ι)} : Finset ι) := ⟨k, Finset.mem_singleton_self _⟩

/-- The first exponent vector of the exchange relation of the quantum seed `seedAt k`. -/
theorem seedAt_ePlus (k : S.ex) :
    (S.seedAt k).ePlus (S.idx k) = fun i => max 0 (-S.B i k) - (Pi.single (k : ι) 1 : ι → ℤ) i := by
  funext i
  simp [QuantumSeed.ePlus, seedAt, idx, max_comm]

/-- The second exponent vector of the exchange relation of the quantum seed `seedAt k`. -/
theorem seedAt_eMinus (k : S.ex) :
    (S.seedAt k).eMinus (S.idx k) =
      fun i => max 0 (S.B i k) - (Pi.single (k : ι) 1 : ι → ℤ) i := by
  funext i
  simp [QuantumSeed.eMinus, seedAt, idx, max_comm]

/-- The second exponent vector of the exchange relation of the quantum seed `seedAt k` is the
first one plus the column of the exchange matrix at `k`. -/
theorem seedAt_eMinus_eq (k : S.ex) :
    (S.seedAt k).eMinus (S.idx k) = (S.seedAt k).ePlus (S.idx k) + fun i => S.B i k := by
  have h := (S.seedAt k).ePlus_sub_eMinus (S.idx k)
  have h2 : (S.seedAt k).col (S.idx k) = -fun i => S.B i k := rfl
  rw [h2] at h
  funext i
  have h3 := congrFun h i
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at h3 ⊢
  linarith

/-- The form of the quantum seed `seedAt k` pairs the two exponent vectors of its exchange
relation to the integer of the compatibility condition at `k`. -/
theorem seedAt_form_ePlus_eMinus (k : S.ex) :
    (S.seedAt k).form ((S.seedAt k).ePlus (S.idx k)) ((S.seedAt k).eMinus (S.idx k)) = S.d k := by
  rw [S.seedAt_eMinus_eq k, QuantumSeed.form_add_right, QuantumSeed.form_self, zero_add]
  have h := S.dotProduct_col k ((S.seedAt k).ePlus (S.idx k))
  have h2 : (S.seedAt k).ePlus (S.idx k) k = -1 := (S.seedAt k).ePlus_self (S.idx k)
  rw [h2] at h
  change (S.seedAt k).ePlus (S.idx k) ⬝ᵥ S.frameMatrix *ᵥ (fun i => S.B i k) = S.d k
  rw [h]
  ring

/-- The matrix `E_ε` with the sign `1` acts on vectors as the exponent map of the mutation of
the quantum seed `seedAt k`. -/
theorem signedE_one_mulVec (k : S.ex) (c : ι → ℤ) :
    signedE S.B k 1 *ᵥ c = (S.seedAt k).mutE (S.idx k) c := by
  have h : signedE S.B k 1 = QuantumSeed.mutationE (S.seedAt k).B (S.idx k) := by
    ext i j
    simp [signedE, QuantumSeed.mutationE, seedAt, idx, max_comm]
  rw [h, (S.seedAt k).mutationE_mulVec]

/-- The matrix `E_ε` with the sign `-1` acts on vectors as the exponent map of the mutation of
the quantum seed `seedAt k` with its second exponent vector in place of the first. -/
theorem signedE_neg_one_mulVec (k : S.ex) (c : ι → ℤ) :
    signedE S.B k (-1) *ᵥ c =
      Function.update c (k : ι) 0 + c k • (S.seedAt k).eMinus (S.idx k) := by
  funext i
  rw [signedE_mulVec_apply, S.seedAt_eMinus]
  by_cases hi : i = (k : ι)
  · subst hi
    simp [S.B_self k]
  · simp [hi, mul_comm]

/-- With the sign `-1`, the sum defining the new map at a vector with a nonnegative entry at
`k` is the value of the mutated frame of the quantum seed `seedAt k`. -/
theorem mutationSum_neg_one (k : S.ex) (c : ι → ℤ) (hc : 0 ≤ c k) :
    S.mutationSum k (-1) c = (S.seedAt k).mutM (S.idx k) c := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, c k = n := ⟨(c k).toNat, (Int.toNat_of_nonneg hc).symm⟩
  have hnat : (c k).toNat = n := by
    rw [hn]
    exact Int.toNat_natCast n
  have hidx : ((S.idx k : ({(k : ι)} : Finset ι)) : ι) = k := rfl
  rw [(S.seedAt k).mutM_eq_sum (S.idx k) c n hn, S.seedAt_form_ePlus_eMinus k, mutationSum,
    hnat]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  rw [S.signedE_neg_one_mulVec, S.seedAt_eMinus_eq k]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Units.val_neg, Units.val_one, hidx, hn]
  ring

/-- With the sign `1`, the sum defining the new map at a vector with a nonnegative entry at
`k` is the value of the mutated frame of the quantum seed `seedAt k`. -/
theorem mutationSum_one (k : S.ex) (c : ι → ℤ) (hc : 0 ≤ c k) :
    S.mutationSum k 1 c = (S.seedAt k).mutM (S.idx k) c := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, c k = n := ⟨(c k).toNat, (Int.toNat_of_nonneg hc).symm⟩
  have hnat : (c k).toNat = n := by
    rw [hn]
    exact Int.toNat_natCast n
  have hidx : ((S.idx k : ({(k : ι)} : Finset ι)) : ι) = k := rfl
  rw [(S.seedAt k).mutM_eq_sum (S.idx k) c n hn, S.seedAt_form_ePlus_eMinus k, mutationSum,
    hnat, ← Finset.sum_flip]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
  rw [qBinomial_symm _ hp']
  congr 2
  rw [S.signedE_one_mulVec, QuantumSeed.mutE, S.seedAt_eMinus_eq k, Nat.cast_sub hp']
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Units.val_one, hidx, hn]
  ring

/-- The new map of the mutation of a pair in the direction `k` is the mutated frame of the
quantum seed `seedAt k`, for either sign. -/
theorem mutationFrame_eq (k : S.ex) (ε : ℤˣ) :
    S.mutationFrame k ε = (S.seedAt k).mutM (S.idx k) := by
  have hsum : ∀ c : ι → ℤ, 0 ≤ c k → S.mutationSum k ε c = (S.seedAt k).mutM (S.idx k) c := by
    intro c hc
    rcases Int.units_eq_one_or ε with h | h
    · rw [h]
      exact S.mutationSum_one k c hc
    · rw [h]
      exact S.mutationSum_neg_one k c hc
  funext c
  rw [mutationFrame]
  split_ifs with hc
  · exact hsum c hc
  · have hc' : 0 ≤ (-c) k := by
      simp only [Pi.neg_apply]
      omega
    rw [hsum (-c) hc']
    have h := ((S.seedAt k).mutate (S.idx k)).M_neg c
    change (S.seedAt k).mutM (S.idx k) (-c) = ((S.seedAt k).mutM (S.idx k) c)⁻¹ at h
    rw [h, inv_inv]

/-- The new map of the mutation of a pair is a toric frame. -/
theorem isToricFrame_mutationFrame (k : S.ex) (ε : ℤˣ) :
    IsToricFrame qHalf ω (S.mutationFrame k ε) := by
  rw [S.mutationFrame_eq k ε]
  obtain ⟨η, -, hform⟩ := S.isToricFrame.exists_form_eq qHalf_zpow_eq_one S.skew
    S.isFrameMatrix_frameMatrix.2
  exact (S.seedAt k).isToricFrame_mutM (S.idx k) η hform

/-- The matrix of the form of the new map of the mutation of a pair is `E_εᵀ * Λ_M * E_ε`,
written with the sign `1`. -/
theorem isFrameMatrix_mutationFrame (k : S.ex) (ε : ℤˣ) :
    IsFrameMatrix (S.mutationFrame k ε)
      ((signedE S.B k 1)ᵀ * S.frameMatrix * signedE S.B k 1) := by
  have h : signedE S.B k 1 = QuantumSeed.mutationE (S.seedAt k).B (S.idx k) := by
    ext i j
    simp [signedE, QuantumSeed.mutationE, seedAt, idx, max_comm]
  rw [S.mutationFrame_eq k ε, h]
  refine isFrameMatrix_of_mul (fun i j => (S.seedAt k).mutationE_skew (S.idx k) i j)
    fun c d => ?_
  have h2 := (S.seedAt k).dotProduct_mutationE (S.idx k) c d
  change c ⬝ᵥ ((QuantumSeed.mutationE (S.seedAt k).B (S.idx k))ᵀ * S.frameMatrix *
    QuantumSeed.mutationE (S.seedAt k).B (S.idx k)) *ᵥ d = _ at h2
  rw [h2]
  exact (S.seedAt k).mutM_mul (S.idx k) c d

/-- The matrix `E_ε` with the sign `1` sends the column of the mutated exchange matrix at `k`
to the opposite of the column of the exchange matrix at `k`, and its column at any other
exchangeable index `j` to the column of the exchange matrix at `j` plus a multiple of the
column at `k`. -/
theorem signedE_mulVec_matrixMutation (k j : S.ex) :
    signedE S.B k 1 *ᵥ (fun i => matrixMutation (fun l : S.ex => (l : ι)) S.B k i j) =
      if j = k then -fun i => S.B i k
      else (fun i => S.B i j) + max 0 (S.B k j) • fun i => S.B i k := by
  funext i
  rw [signedE_mulVec_apply]
  by_cases hj : j = k
  · subst hj
    rw [if_pos rfl, matrixMutation_of_eq _ S.B j i j (Or.inr rfl),
      matrixMutation_of_eq _ S.B j j j (Or.inr rfl), S.B_self j]
    by_cases hi : i = (j : ι)
    · rw [if_pos hi, hi]
      simp [S.B_self j]
    · rw [if_neg hi]
      simp
  · rw [if_neg hj, matrixMutation_of_eq _ S.B k k j (Or.inl rfl)]
    by_cases hi : i = (k : ι)
    · rw [if_pos hi, hi]
      simp [S.B_self k]
    · rw [if_neg hi, matrixMutation_of_ne _ S.B k i j hi hj]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Units.val_one]
      have h1 := max_zero_sub_max_neg_zero (S.B i k)
      have h2 := max_zero_sub_max_neg_zero (S.B k j)
      rw [max_comm 0 (-1 * S.B i k), max_comm 0 (S.B k j), neg_one_mul]
      linear_combination S.B k j * h1 - S.B i k * h2

/-- The compatibility of the mutated exchange matrix with the matrix `E_εᵀ * Λ_M * E_ε`, on
the form: the column of the mutated exchange matrix at an exchangeable index `j` pairs with a
vector `α` to `d j * α j`. -/
theorem mutation_col_dotProduct (k j : S.ex) (α : ι → ℤ) :
    (fun i => matrixMutation (fun l : S.ex => (l : ι)) S.B k i j) ⬝ᵥ
      ((signedE S.B k 1)ᵀ * S.frameMatrix * signedE S.B k 1) *ᵥ α = S.d j * α j := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    S.signedE_mulVec_matrixMutation]
  by_cases hj : j = k
  · subst hj
    rw [if_pos rfl, neg_dotProduct, S.col_dotProduct, signedE_mulVec_apply, if_pos rfl]
    ring
  · have hjk : (j : ι) ≠ k := fun h => hj (Subtype.ext h)
    rw [if_neg hj, add_dotProduct, smul_dotProduct, S.col_dotProduct, S.col_dotProduct,
      signedE_mulVec_apply, signedE_mulVec_apply, if_pos rfl, if_neg hjk]
    have h1 : S.d j * max 0 (-S.B j k) = S.d k * max 0 (S.B k j) := by
      rw [mul_max_of_nonneg _ _ (S.d_pos j).le, mul_max_of_nonneg _ _ (S.d_pos k).le, mul_zero,
        mul_zero, mul_neg, S.d_mul_B j k, neg_neg]
    simp only [smul_eq_mul, Units.val_one, neg_one_mul]
    linear_combination α k * h1

/-- The compatibility of the mutated exchange matrix with the matrix `E_εᵀ * Λ_M * E_ε`: their
product has the same entries as the product for the pair. -/
theorem mutation_compatible (k j : S.ex) (i : ι) :
    ((matrixMutation (fun l : S.ex => (l : ι)) S.B k)ᵀ *
      ((signedE S.B k 1)ᵀ * S.frameMatrix * signedE S.B k 1)) j i =
        if i = j then S.d j else 0 := by
  have h := S.mutation_col_dotProduct k j (Pi.single i 1)
  rw [mulVec_single_one] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  change ∑ a, matrixMutation (fun l : S.ex => (l : ι)) S.B k a j *
    ((signedE S.B k 1)ᵀ * S.frameMatrix * signedE S.B k 1) a i =
      S.d j * (Pi.single i 1 : ι → ℤ) j at h
  rw [h]
  by_cases hij : i = (j : ι)
  · rw [if_pos hij, hij]
    simp
  · rw [if_neg hij, Pi.single_eq_of_ne (fun h' => hij h'.symm), mul_zero]

/-- The mutation of a pair of a toric frame and an exchange matrix in the direction of an
exchangeable index, as a pair: the new map is a toric frame, and the matrix of its form is
compatible with the mutated exchange matrix. -/
noncomputable def mutate (k : S.ex) : Labelling ω ι :=
  mk (S.mutation k).1 S.ex (S.mutation k).2 S.skew (S.isToricFrame_mutationFrame k 1)
    ⟨_, S.isFrameMatrix_mutationFrame k 1, S.d, S.d_pos, S.mutation_compatible k⟩

/-- The matrix of the form of the toric frame of the mutated pair is `E_εᵀ * Λ_M * E_ε`. -/
theorem mutate_frameMatrix (k : S.ex) :
    (S.mutate k).frameMatrix = (signedE S.B k 1)ᵀ * S.frameMatrix * signedE S.B k 1 :=
  ((S.mutate k).frameMatrix_eq (S.isFrameMatrix_mutationFrame k 1)).symm

/-- The integers of the compatibility condition of the mutated pair are those of the pair. -/
theorem mutate_d (k j : S.ex) : (S.mutate k).d j = S.d j := by
  have h := S.mutation_compatible k j j
  rw [if_pos rfl] at h
  have h2 : (S.mutate k).d j = ((matrixMutation (fun l : S.ex => (l : ι)) S.B k)ᵀ *
      (S.mutate k).frameMatrix) j j := rfl
  rw [h2, S.mutate_frameMatrix k, h]

/-- The quantum seed of skew-symmetric type of the mutated pair at `k` is the mutation of the
quantum seed of the pair at `k`. -/
theorem isMutation_seedAt_mutate (k : S.ex) :
    (S.seedAt k).IsMutation (S.idx k) ((S.mutate k).seedAt k) := by
  have hE : signedE S.B k 1 = QuantumSeed.mutationE (S.seedAt k).B (S.idx k) := by
    ext i j
    simp [signedE, QuantumSeed.mutationE, seedAt, idx, max_comm]
  refine ⟨?_, ?_, fun α hα => ?_, ?_⟩
  · ext i j
    have hj : j = S.idx k := Subtype.ext (Finset.mem_singleton.1 j.2)
    subst hj
    rw [matrixMutation_of_eq _ _ _ i _ (Or.inr rfl)]
    change -(matrixMutation (fun l : S.ex => (l : ι)) S.B k i k) = - -S.B i k
    rw [matrixMutation_of_eq _ S.B k i k (Or.inr rfl)]
  · change (S.mutate k).frameMatrix = _
    rw [S.mutate_frameMatrix k, hE]
    rfl
  · change S.mutationFrame k 1 α = S.M α
    rw [S.mutationFrame_eq k 1]
    exact (S.seedAt k).mutM_of_eq_zero (S.idx k) hα
  · change S.mutationFrame k 1 (Pi.single (k : ι) 1) = _
    rw [S.mutationFrame_eq k 1]
    exact (S.seedAt k).mutM_single (S.idx k)

/-- Mutating a pair twice in the same direction gives the pair back. -/
theorem mutate_mutate (k : S.ex) : (S.mutate k).mutate k = S := by
  refine ext' ?_ rfl fun i j j' hj => ?_
  · change (S.mutate k).mutationFrame k 1 = S.M
    rw [(S.mutate k).mutationFrame_eq k 1, (S.isMutation_seedAt_mutate k).eq_mutate]
    change (((S.seedAt k).mutate (S.idx k)).mutate (S.idx k)).M = S.M
    rw [(S.seedAt k).mutate_mutate (S.idx k)]
    rfl
  · have hjj : j = j' := Subtype.ext hj
    subst hjj
    change matrixMutation (fun l : S.ex => (l : ι))
      (matrixMutation (fun l : S.ex => (l : ι)) S.B k) k i j = S.B i j
    rw [matrixMutation_matrixMutation]

/-- The mutation of the mutated pair in the same direction consists of the toric frame and the
exchange matrix of the pair. -/
theorem mutation_mutate (k : S.ex) :
    ((S.mutate k).mutation k).1 = S.M ∧
      ∀ (i : ι) (j : S.ex), ((S.mutate k).mutation k).2 i j = S.B i j := by
  refine ⟨congrArg Labelling.M (S.mutate_mutate k), fun i j => ?_⟩
  change matrixMutation (fun l : S.ex => (l : ι))
    (matrixMutation (fun l : S.ex => (l : ι)) S.B k) k i j = S.B i j
  rw [matrixMutation_matrixMutation]

/-- Equal pairs have the same mutation in the direction of the same index. -/
theorem mutation_congr {S₁ S₂ : Labelling ω ι} (h : S₁ = S₂) (k₁ : S₁.ex) (k₂ : S₂.ex)
    (hk : (k₁ : ι) = k₂) :
    (S₁.mutation k₁).1 = (S₂.mutation k₂).1 ∧ ∀ (i : ι) (j : S₁.ex) (j' : S₂.ex),
      (j : ι) = j' → (S₁.mutation k₁).2 i j = (S₂.mutation k₂).2 i j' := by
  subst h
  have hkk : k₁ = k₂ := Subtype.ext hk
  subst hkk
  exact ⟨rfl, fun i j j' h => by rw [Subtype.ext h]⟩

/-- The new map of the mutation of a relabelled pair is the relabelled new map. -/
theorem IsRelabelling.mutationFrame {σ : Equiv.Perm ι} {S S' : Labelling ω ι}
    (h : IsRelabelling σ S S') (k : S.ex) (k' : S'.ex) (hk : (k' : ι) = σ k) (ε : ℤˣ)
    (c : ι → ℤ) : S'.mutationFrame k' ε c = S.mutationFrame k ε fun i => c (σ i) := by
  have hsum : ∀ c : ι → ℤ, S'.mutationSum k' ε c = S.mutationSum k ε fun i => c (σ i) := by
    intro c
    simp only [mutationSum, hk, h.d k k' hk]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [h.1]
    congr 1
    funext i
    have hik : σ i = σ (k : ι) ↔ i = (k : ι) := σ.injective.eq_iff
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, signedE_mulVec_apply,
      h.2.2 i k k' hk, hk, hik]
  rw [Labelling.mutationFrame, Labelling.mutationFrame, hk]
  split_ifs
  · exact hsum c
  · rw [hsum (-c)]
    rfl

/-- The mutated exchange matrix of a relabelled pair is the relabelled mutated exchange
matrix. -/
theorem IsRelabelling.matrixMutation {σ : Equiv.Perm ι} {S S' : Labelling ω ι}
    (h : IsRelabelling σ S S') (k : S.ex) (k' : S'.ex) (hk : (k' : ι) = σ k) (i : ι) (j : S.ex)
    (j' : S'.ex) (hj : (j' : ι) = σ j) :
    Cluster.matrixMutation (fun l : S'.ex => (l : ι)) S'.B k' (σ i) j' =
      Cluster.matrixMutation (fun l : S.ex => (l : ι)) S.B k i j := by
  have hik : σ i = (k' : ι) ↔ i = (k : ι) := by
    rw [hk]
    exact σ.injective.eq_iff
  have hjk : j' = k' ↔ j = k := by
    constructor
    · intro h'
      apply Subtype.ext
      apply σ.injective
      rw [← hj, ← hk, h']
    · intro h'
      apply Subtype.ext
      rw [hj, hk, h']
  have h1 : S'.B (k' : ι) j' = S.B k j := by
    rw [hk]
    exact h.2.2 k j j' hj
  simp only [Cluster.matrixMutation, Matrix.of_apply, hik, hjk, h.2.2 i j j' hj,
    h.2.2 i k k' hk, h1]

/-- The mutated pairs of relabelled pairs are relabelled. -/
theorem IsRelabelling.mutate {σ : Equiv.Perm ι} {S S' : Labelling ω ι}
    (h : IsRelabelling σ S S') (k : S.ex) (k' : S'.ex) (hk : (k' : ι) = σ k) :
    IsRelabelling σ (S.mutate k) (S'.mutate k') :=
  ⟨fun c => h.mutationFrame k k' hk 1 c, h.2.1, fun i j j' hj =>
    h.matrixMutation k k' hk i j j' hj⟩

end Labelling

end ToricSeed

end Cluster
