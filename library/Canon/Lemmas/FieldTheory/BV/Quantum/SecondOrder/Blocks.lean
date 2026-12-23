/-
Arrays with a kernel in front inside tensor products of functionals.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.PairSum

/-!
# A kernel inside a tensor product

For a kernel `K` of degree `e` in front of an array, the tensor product of two functionals is
`(-1) ^ (e g)` times the contraction of the first tensored with the second of degree `g`, and,
after the kernel has moved past the places of the first, the first tensored with the contraction
of the second.  Summed over permutations, these are the parts of the pairs in the two blocks.

## Main results

* `BVTheory.contractShuffle_eq_pairPart`, `BVTheory.shuffleContract_eq_pairPart`
* `BVTheory.crossContract_eq_inv_mul_sum`
* `BVTheory.shuffleCrossContract_eq_sum_pairPart`
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m q r N : ℕ} {U V W : Set M} {d g g' e : ℤ} {K : Kernel E 2}

/-- The value of a functional on a permuted array with a kernel in front. -/
def pairTerm (h : 2 + m = N) (K : Kernel E 2) (T : Functional E N) (w : Kernel E m) :
    Equiv.Perm (Fin N) → ℝ :=
  fun ρ => T (reindex ρ (castKernel h (insertKernel K w)))

/-- An array with a kernel in front, brought to some length, is smooth. -/
theorem IsSmoothKernel.insertCast (hK : IsSmoothKernel K) {w : Kernel E m} (hw : IsSmoothKernel w)
    (h : 2 + m = N) : IsSmoothKernel (BVTheory.castKernel h (BVTheory.insertKernel K w)) :=
  (hK.insertKernel hw).castKernel h

/-- The Koszul sign of a permutation of equally many places. -/
theorem koszulSign_permCongr_cast (h : k = l) (π : Equiv.Perm (Fin k))
    (α : Fin l → Fin E.size) :
    koszulSign ((finCongr h).permCongr π) α = koszulSign π (α ∘ Fin.cast h) := by
  subst h
  rfl

/-! ### Moving the pair past a block -/

/-- The permutation that puts the pair in front behind the first `k` places. -/
def movePair (k q : ℕ) : Equiv.Perm (Fin (k + (2 + q))) :=
  (finCongr (Nat.add_assoc k 2 q)).permCongr (blockPerm (flipPerm 2 k) 1)

/-- The pair in front goes behind the block. -/
theorem movePair_frontPlace (h : 2 + (k + q) = k + (2 + q)) (a : Fin 2) :
    movePair k q (frontPlace h a) = Fin.natAdd k (Fin.castAdd q a) := by
  have e : (finCongr (Nat.add_assoc k 2 q)).symm (frontPlace h a) =
      Fin.castAdd q (Fin.cast (Nat.add_comm 2 k) (Fin.castAdd k a)) := Fin.ext rfl
  rw [movePair, Equiv.permCongr_apply, e, blockPerm_castAdd, flipPerm_cast_castAdd]
  exact Fin.ext rfl

/-- Tuples after moving the pair past the first block. -/
theorem append_comp_movePair {A : Type*} (h : 2 + (k + q) = k + (2 + q)) (f : Fin k → A)
    (p : Fin 2 → A) (v : Fin q → A) :
    (Fin.append f (Fin.append p v) ∘ movePair k q) ∘ Fin.cast h = Fin.append p (Fin.append f v) :=
  funext fun i => by
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i
    · rw [Function.comp_apply, Function.comp_apply, ← frontPlace, movePair_frontPlace,
        Fin.append_right, Fin.append_left, Fin.append_left]
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · have e : (finCongr (Nat.add_assoc k 2 q)).symm (Fin.cast h (Fin.natAdd 2 (Fin.castAdd q a))) =
            Fin.castAdd q (Fin.cast (Nat.add_comm 2 k) (Fin.natAdd 2 a)) := Fin.ext rfl
        simp only [Function.comp_apply, movePair, Equiv.permCongr_apply, e, blockPerm_castAdd,
          flipPerm_cast_natAdd, Fin.append_right]
        rw [show finCongr (Nat.add_assoc k 2 q) (Fin.castAdd q (Fin.castAdd 2 a)) =
          Fin.castAdd (2 + q) a from Fin.ext rfl, Fin.append_left, Fin.append_left]
      · have e : (finCongr (Nat.add_assoc k 2 q)).symm (Fin.cast h (Fin.natAdd 2 (Fin.natAdd k b))) =
            Fin.natAdd (k + 2) b := Fin.ext (by simp; omega)
        simp only [Function.comp_apply, movePair, Equiv.permCongr_apply, e, blockPerm_natAdd,
          Equiv.Perm.one_apply, Fin.append_right]
        rw [show finCongr (Nat.add_assoc k 2 q) (Fin.natAdd (k + 2) b) =
          Fin.natAdd k (Fin.natAdd 2 b) from Fin.ext (by simp; omega), Fin.append_right,
          Fin.append_right]

/-- **The slices of an array with the kernel moved past the first block** are the arrays with the
kernel in front of the slices. -/
theorem tensorSlice_movePair (h : 2 + (k + q) = k + (2 + q)) (K : Kernel E 2)
    (u : Kernel E (k + q)) (x : Fin k → M) (α : Fin k → Fin E.size) :
    tensorSlice x α (reindex (movePair k q) (castKernel h (insertKernel K u))) =
      insertKernel K (tensorSlice x α u) := by
  funext z γ
  obtain ⟨κ, y, rfl⟩ : ∃ κ y, z = Fin.append κ y :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := z)).symm⟩
  obtain ⟨c, β, rfl⟩ : ∃ c β, γ = Fin.append c β :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := γ)).symm⟩
  have hcast : Fin.append α (Fin.append c β) ∘ Fin.cast (Nat.add_assoc k 2 q) =
      Fin.append (Fin.append α c) β := by
    rw [Fin.append_assoc]
  have hsign : koszulSign (movePair k q) (Fin.append α (Fin.append c β)) =
      (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree c) := by
    rw [movePair, koszulSign_permCongr_cast, hcast, koszulSign_blockPerm, koszulSign_one,
      mul_one, koszulSign_flipPerm]
  simp only [tensorSlice, reindex, castKernel, hsign, append_comp_movePair h, insertKernel,
    wordDegree_append]
  rw [show Fin.append κ (Fin.append x y) ∘ Fin.castAdd (k + q) = κ from
      funext fun i => Fin.append_left _ _ i,
    show Fin.append c (Fin.append α β) ∘ Fin.castAdd (k + q) = c from
      funext fun i => Fin.append_left _ _ i,
    show Fin.append κ (Fin.append x y) ∘ Fin.natAdd 2 = Fin.append x y from
      funext fun i => Fin.append_right _ _ i,
    show Fin.append c (Fin.append α β) ∘ Fin.natAdd 2 = Fin.append α β from
      funext fun i => Fin.append_right _ _ i,
    show Fin.append κ y ∘ Fin.castAdd q = κ from funext fun i => Fin.append_left _ _ i,
    show Fin.append c β ∘ Fin.castAdd q = c from funext fun i => Fin.append_left _ _ i,
    show Fin.append κ y ∘ Fin.natAdd 2 = y from funext fun i => Fin.append_right _ _ i,
    show Fin.append c β ∘ Fin.natAdd 2 = β from funext fun i => Fin.append_right _ _ i,
    ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_add,
    show E.wordDegree α * E.wordDegree c + E.wordDegree α * E.wordDegree β +
      E.wordDegree α * E.wordDegree c =
      E.wordDegree α * E.wordDegree β + 2 * (E.wordDegree α * E.wordDegree c) by ring,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), (even_two_mul _).neg_one_zpow]
  ring

/-- The slices for any length of the places of the pair and those behind it. -/
theorem tensorSlice_movePair_cast (hN : 2 + q = N) (h : 2 + (k + q) = k + N) (K : Kernel E 2)
    (u : Kernel E (k + q)) (x : Fin k → M) (α : Fin k → Fin E.size) :
    castKernel hN (insertKernel K (tensorSlice x α u)) = tensorSlice x α
      (reindex ((finCongr (congrArg (k + ·) hN)).permCongr (movePair k q))
        (castKernel h (insertKernel K u))) := by
  subst hN
  exact (tensorSlice_movePair h K u x α).symm

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {F : Functional E k} {G : Functional E l}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The first tensored with a contraction of the second is the tensor product on the array with
the kernel moved past the first block. -/
theorem tensor_contract_right (h : 2 + (k + q) = k + (2 + q)) (K : Kernel E 2)
    {F : Functional E k} (R : Functional E (2 + q)) (u : Kernel E (k + q)) :
    tensor F R (reindex (movePair k q) (castKernel h (insertKernel K u))) =
      tensor F (fun t => R (insertKernel K t)) u := by
  rw [tensor_apply, tensor_apply]
  simp only [tensorSlice_movePair]

/-- **The tensor product with a kernel in front** is the contraction of the first functional
tensored with the second, up to the sign of passing the second. -/
theorem tensor_insertKernel (h : 2 + (k + l) = 2 + k + l) (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) {F : Functional E (2 + k)}
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) (hGg : IsOfDegree G g) {u : Kernel E (k + l)}
    (hu : IsSmoothKernel u) : tensor F G (castKernel h (insertKernel K u)) =
      (-1 : ℝ) ^ (e * g) * (2 * tensor (onSmooth (contract K F)) G u) := by
  have hU : IsSmoothKernel (fun x α => G (tensorSlice x α u) : Kernel E k) :=
    isSmoothKernel_apply_tensorSlice hG hGc hu
  rw [tensor_apply, tensor_apply, onSmooth_apply _ hU, contract, ← mul_assoc 2,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
    ← hF.map_smul _ _ ((isAdmissible_iff hFc).2 (hK.insertKernel hU))]
  refine congrArg F (funext fun z => funext fun γ => ?_)
  obtain ⟨κ, x, rfl⟩ : ∃ κ x, z = Fin.append κ x :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := z)).symm⟩
  obtain ⟨c, α, rfl⟩ : ∃ c α, γ = Fin.append c α :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := γ)).symm⟩
  simp only [Pi.smul_apply, smul_eq_mul, insertKernel,
    show Fin.append κ x ∘ Fin.castAdd k = κ from funext fun i => Fin.append_left _ _ i,
    show Fin.append c α ∘ Fin.castAdd k = c from funext fun i => Fin.append_left _ _ i,
    show Fin.append κ x ∘ Fin.natAdd 2 = x from funext fun i => Fin.append_right _ _ i,
    show Fin.append c α ∘ Fin.natAdd 2 = α from funext fun i => Fin.append_right _ _ i]
  have hs := ((hK.insertCast hu h).tensorSlice (Fin.append κ x) (Fin.append c α) :
    IsSmoothKernel (E := E) (k := l) _)
  rw [← mul_assoc, ← hG.map_smul _ _ ((isAdmissible_iff hGc).2 (hu.tensorSlice x α))]
  refine hGg.apply_congr hG hGc hs ((hu.tensorSlice x α).const_smul _) fun y β hβ => ?_
  have hx : Fin.append (Fin.append κ x) y ∘ Fin.cast h = Fin.append κ (Fin.append x y) := by
    rw [Fin.append_assoc]
    rfl
  have hc : Fin.append (Fin.append c α) β ∘ Fin.cast h = Fin.append c (Fin.append α β) := by
    rw [Fin.append_assoc]
    rfl
  simp only [tensorSlice, castKernel, hx, hc, insertKernel, Pi.smul_apply, smul_eq_mul,
    wordDegree_append,
    show Fin.append κ (Fin.append x y) ∘ Fin.castAdd (k + l) = κ from
      funext fun i => Fin.append_left _ _ i,
    show Fin.append c (Fin.append α β) ∘ Fin.castAdd (k + l) = c from
      funext fun i => Fin.append_left _ _ i,
    show Fin.append κ (Fin.append x y) ∘ Fin.natAdd 2 = Fin.append x y from
      funext fun i => Fin.append_right _ _ i,
    show Fin.append c (Fin.append α β) ∘ Fin.natAdd 2 = Fin.append α β from
      funext fun i => Fin.append_right _ _ i]
  by_cases hce : E.wordDegree c = e
  · rw [hce, eq_neg_of_add_eq_zero_left hβ, add_mul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      mul_neg e, zpow_neg, ← inv_zpow, inv_neg_one]
    ring
  · simp [hKe _ _ hce]

/-- **The product of a contraction with a functional** is the part of the pair in front of the
first block. -/
theorem contractShuffle_eq_pairPart (h : 2 + (k + l) = 2 + k + l) (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) {F : Functional E (2 + k)}
    (hF : F ∈ observableTerms E (2 + k) U d) (hG : G ∈ observableTerms E l V g)
    {w : Kernel E (k + l)} (hw : IsSmoothKernel w) :
    pairPart h (pairTerm h K (tensor F G) w) (frontPlace h 0) (frontPlace h 1) =
      (-1 : ℝ) ^ (e * g) * (2 * (((k.factorial * l.factorial : ℕ) : ℝ) *
        shuffleProduct (onSmooth (contract K F)) G w)) := by
  obtain ⟨hF, hFU, hFs, -⟩ := hF
  obtain ⟨hG, hGU, hGs, hGg⟩ := hG
  have hFc := hFU.isCompact_distSupport
  have hGc := hGU.isCompact_distSupport
  obtain ⟨hC, hCsub⟩ := contract_spec hF hFc hK
  have hCc : IsCompact (distSupport (onSmooth (contract K F))) :=
    ((hFc.inter_right ((isClosed_tsupport K).preimage (continuous_pi fun i =>
      continuous_apply (Fin.castAdd k i)))).image (continuous_pi fun i =>
        continuous_apply (Fin.natAdd 2 i))).of_isClosed_subset (isClosed_distSupport _) hCsub
  have hsum : shuffleProduct (onSmooth (contract K F)) G w =
      ((k.factorial * l.factorial : ℕ) : ℝ)⁻¹ *
        ∑ θ, tensor (onSmooth (contract K F)) G (reindex θ w) :=
    sum_shuffles_eq_inv_mul (fun θ => tensor (onSmooth (contract K F)) G (reindex θ w))
      fun σ τ ρ => by
        rw [← reindex_reindex]
        exact tensor_reindex_blockPerm hC hCc hG hGc (hFs.contract hF hFc hK) hGs σ τ (hw.reindex ρ)
  rw [hsum, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2
      (Nat.mul_ne_zero k.factorial_ne_zero l.factorial_ne_zero)), Finset.mul_sum, Finset.mul_sum,
    show pairPart h (pairTerm h K (tensor F G) w) (frontPlace h 0) (frontPlace h 1) =
      ∑ θ, pairTerm h K (tensor F G) w (1 * frontPerm h θ) from
      (sum_frontPerm h _ 1).symm]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [one_mul, pairTerm, reindex_frontPerm_insertKernel,
    tensor_insertKernel h hK hKe hF hFc hG hGc hGg (hw.reindex θ)]

/-- **The product of a functional with a contraction** is the part of the pair in front of the
second block. -/
theorem shuffleContract_eq_pairPart (h : 2 + (k + q) = k + (2 + q)) (hK : IsSmoothKernel K)
    (hF : F ∈ observableTerms E k U d) {G : Functional E (2 + q)}
    (hG : G ∈ observableTerms E (2 + q) V g) {w : Kernel E (k + q)} (hw : IsSmoothKernel w) :
    pairPart h (pairTerm h K (tensor F G) w) (Fin.natAdd k (Fin.castAdd q 0))
        (Fin.natAdd k (Fin.castAdd q 1)) =
      2 * (((k.factorial * q.factorial : ℕ) : ℝ) *
        shuffleProduct F (onSmooth (contract K G)) w) := by
  obtain ⟨hF, hFU, hFs, -⟩ := hF
  obtain ⟨hG, hGU, hGs, -⟩ := hG
  have hFc := hFU.isCompact_distSupport
  have hGc := hGU.isCompact_distSupport
  obtain ⟨hC, hCsub⟩ := contract_spec hG hGc hK
  have hCc : IsCompact (distSupport (onSmooth (contract K G))) :=
    ((hGc.inter_right ((isClosed_tsupport K).preimage (continuous_pi fun i =>
      continuous_apply (Fin.castAdd q i)))).image (continuous_pi fun i =>
        continuous_apply (Fin.natAdd 2 i))).of_isClosed_subset (isClosed_distSupport _) hCsub
  have hsum : shuffleProduct F (onSmooth (contract K G)) w =
      ((k.factorial * q.factorial : ℕ) : ℝ)⁻¹ *
        ∑ θ, tensor F (onSmooth (contract K G)) (reindex θ w) :=
    sum_shuffles_eq_inv_mul (fun θ => tensor F (onSmooth (contract K G)) (reindex θ w))
      fun σ τ ρ => by
        rw [← reindex_reindex]
        exact tensor_reindex_blockPerm hF hFc hC hCc hFs (hGs.contract hG hGc hK) σ τ (hw.reindex ρ)
  rw [← movePair_frontPlace h 0, ← movePair_frontPlace h 1, ← sum_frontPerm h, hsum,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2
      (Nat.mul_ne_zero k.factorial_ne_zero q.factorial_ne_zero)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have hu := hw.reindex θ
  rw [pairTerm, ← reindex_reindex, reindex_frontPerm_insertKernel, tensor_contract_right,
    tensor_apply, tensor_apply, ← hF.map_smul 2 _ ((isAdmissible_iff hFc).2
      (isSmoothKernel_apply_tensorSlice hC hCc hu))]
  refine congrArg F (funext fun x => funext fun α => ?_)
  simp [onSmooth_apply _ (hu.tensorSlice x α), contract]

/-- The weight of the pairs whose two places are in different blocks. -/
def crossWeight (a : ℕ) {N : ℕ} (i j : Fin N) : ℝ :=
  if ¬((i : ℕ) < a ↔ (j : ℕ) < a) then 1 else 0

/-- Block permutations keep the sides. -/
theorem val_blockPerm_lt (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) (j : Fin (k + l)) :
    (blockPerm σ τ j : ℕ) < k ↔ (j : ℕ) < k := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

/-- **The cross contraction as a sum over all permutations.** -/
theorem crossContract_eq_inv_mul_sum {F : Functional E (1 + k)} {G : Functional E (1 + l)}
    (hK : IsSmoothKernel K) (hF : F ∈ observableTerms E (1 + k) U d)
    (hG : G ∈ observableTerms E (1 + l) V g) {w : Kernel E (k + l)} (hw : IsSmoothKernel w) :
    crossContract K F G w = (2 * (((1 + k).factorial * (1 + l).factorial : ℕ) : ℝ))⁻¹ *
      ∑ ρ : Equiv.Perm (Fin (1 + k + (1 + l))),
        crossWeight (1 + k) (ρ (frontPlace (two_add_add_eq k l) 0))
            (ρ (frontPlace (two_add_add_eq k l) 1)) *
          pairTerm (two_add_add_eq k l) K (tensor F G) w ρ := by
  obtain ⟨hF, hFU, hFs, -⟩ := hF
  obtain ⟨hG, hGU, hGs, -⟩ := hG
  rw [crossContract_apply, mul_inv, mul_assoc,
    ← sum_shuffles_eq_inv_mul _ fun σ τ ρ => by
      simp only [crossWeight, Equiv.Perm.mul_apply, val_blockPerm_lt, pairTerm]
      rw [← reindex_reindex, tensor_reindex_blockPerm hF hFU.isCompact_distSupport hG
        hGU.isCompact_distSupport hFs hGs σ τ ((hK.insertCast hw _).reindex ρ)],
    one_div]
  refine congrArg ((2 : ℝ)⁻¹ * ·) ?_
  rw [crossShuffles, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [crossWeight, ite_mul, one_mul, zero_mul]
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

/-- The weighted pairs of two blocks are those with one place in each. -/
theorem sum_crossWeight (f : Fin (k + l) → Fin (k + l) → ℝ) :
    ∑ i, ∑ j, crossWeight k i j * f i j = ∑ i : Fin k, ∑ j : Fin l,
      (f (Fin.castAdd l i) (Fin.natAdd k j) + f (Fin.natAdd k j) (Fin.castAdd l i)) := by
  simp only [Fin.sum_univ_add, crossWeight, Finset.sum_add_distrib, Fin.val_castAdd, Fin.is_lt,
    Fin.val_natAdd, add_lt_iff_neg_left, not_lt_zero, not_true_eq_false, iff_self, iff_false,
    false_iff, not_false_eq_true, if_true, if_false, one_mul, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
  exact add_comm _ _

/-- **The product of a functional with a cross contraction** as parts of the pairs with one place
in each of the last two blocks. -/
theorem shuffleCrossContract_eq_sum_pairPart {G : Functional E (1 + q)}
    {H : Functional E (1 + r)} (h : 2 + (k + (q + r)) = k + (1 + q + (1 + r)))
    (hK : IsSmoothKernel K) (hF : F ∈ observableTerms E k U d)
    (hG : G ∈ observableTerms E (1 + q) V g) (hH : H ∈ observableTerms E (1 + r) W g')
    {w : Kernel E (k + (q + r))} (hw : IsSmoothKernel w) :
    shuffleProduct F (onSmooth (crossContract K G H)) w =
      (2 * ((k.factorial * (1 + q).factorial * (1 + r).factorial : ℕ) : ℝ))⁻¹ *
        ∑ i : Fin (1 + q), ∑ j : Fin (1 + r),
          (pairPart h (pairTerm h K (tensor F (tensor G H)) w)
              (Fin.natAdd k (Fin.castAdd (1 + r) i)) (Fin.natAdd k (Fin.natAdd (1 + q) j)) +
            pairPart h (pairTerm h K (tensor F (tensor G H)) w)
              (Fin.natAdd k (Fin.natAdd (1 + q) j)) (Fin.natAdd k (Fin.castAdd (1 + r) i))) := by
  obtain ⟨hF, hFU, hFs, -⟩ := hF
  have hFc := hFU.isCompact_distSupport
  have hGc := hG.2.1.isCompact_distSupport
  have hHc := hH.2.1.isCompact_distSupport
  obtain ⟨hX, hXsub⟩ := crossContract_spec hG.1 hGc hH.1 hHc hK
  have hXc : IsCompact (distSupport (onSmooth (crossContract K G H))) := by
    refine ((crossShuffles q r).isCompact_biUnion fun π _ =>
      (hGc.prod hHc).image (((contMDiff_pow_comp (n := n) (r := ∞)
        (fun i => π (Fin.cast (two_add_add_eq q r) (Fin.natAdd 2 i)))).continuous).comp
          (contMDiff_append (n := n)).continuous)).of_isClosed_subset (isClosed_distSupport _) ?_
    intro y hy
    obtain ⟨π, hπ, x, hx, z, hz, -, rfl⟩ := hXsub hy
    exact Set.mem_biUnion hπ ⟨(x, z), ⟨hx, hz⟩, rfl⟩
  have hXs := hG.2.2.1.crossContract hH.2.2.1 hG.1 hGc hH.1 hHc hK
  obtain ⟨hT, hTsub⟩ := hG.1.tensor_spec hGc hH.1 hHc
    (H := onSmooth (tensor G H)) (fun s hs => onSmooth_apply _ hs) fun s hs => onSmooth_of_not _ hs
  have hTc := ((hGc.prod hHc).image (contMDiff_append (n := n)).continuous).of_isClosed_subset
    (isClosed_distSupport _) hTsub
  have h' := two_add_add_eq q r
  -- the array behind the first block
  have hslot : ∀ (π : Equiv.Perm (Fin (1 + q + (1 + r)))) (u : Kernel E (k + (q + r)))
      (x : Fin k → M) (α : Fin k → Fin E.size),
      pairTerm h' K (tensor G H) (tensorSlice x α u) π = tensor G H (tensorSlice x α
        (reindex (blockPerm 1 π * (finCongr (congrArg (k + ·) h')).permCongr (movePair k (q + r)))
          (castKernel h (insertKernel K u)))) := fun π u x α => by
    rw [pairTerm, ← reindex_reindex, tensorSlice_reindex_blockPerm, koszulSign_one, one_smul]
    exact congrArg (fun t => tensor G H (reindex π t)) (tensorSlice_movePair_cast h' h K u x α)
  have key : ∀ (π : Equiv.Perm (Fin (1 + q + (1 + r)))) (u : Kernel E (k + (q + r))),
      IsSmoothKernel u →
      tensor F (fun t => pairTerm h' K (tensor G H) t π) u =
        pairTerm h K (tensor F (tensor G H)) u (blockPerm 1 π *
          (finCongr (congrArg (k + ·) h')).permCongr (movePair k (q + r))) := by
    intro π u _
    exact congrArg F (funext fun x => funext fun α => hslot π u x α)
  have hX' : ∀ u : Kernel E (k + (q + r)), IsSmoothKernel u →
      tensor F (onSmooth (crossContract K G H)) u =
        (2 * (((1 + q).factorial * (1 + r).factorial : ℕ) : ℝ))⁻¹ *
          ∑ π, crossWeight (1 + q) (π (frontPlace h' 0)) (π (frontPlace h' 1)) *
            tensor F (fun t => pairTerm h' K (tensor G H) t π) u := by
    intro u hu
    set c : Equiv.Perm (Fin (1 + q + (1 + r))) → ℝ := fun π =>
      crossWeight (1 + q) (π (frontPlace h' 0)) (π (frontPlace h' 1))
    have hterm : ∀ π, IsSmoothKernel
        (fun x α => pairTerm h' K (tensor G H) (tensorSlice x α u) π : Kernel E k) := fun π => by
      have hs := (hK.insertCast hu h).reindex (blockPerm 1 π *
        (finCongr (congrArg (k + ·) h')).permCongr (movePair k (q + r)))
      have := isSmoothKernel_apply_tensorSlice hT hTc hs (k := k)
      refine this.congr fun x => funext fun α => ?_
      rw [onSmooth_apply _ (hs.tensorSlice x α)]
      exact hslot π u x α
    have harr : (fun x α => onSmooth (crossContract K G H) (tensorSlice x α u) : Kernel E k) =
        (2 * (((1 + q).factorial * (1 + r).factorial : ℕ) : ℝ))⁻¹ • ∑ π, c π •
          (fun x α => pairTerm h' K (tensor G H) (tensorSlice x α u) π : Kernel E k) := by
      funext x α
      rw [onSmooth_apply _ (hu.tensorSlice x α),
        crossContract_eq_inv_mul_sum hK hG hH (hu.tensorSlice x α)]
      simp [c, Finset.sum_apply]
    rw [tensor_apply, harr, hF.map_smul _ _ ((isAdmissible_iff hFc).2
      (isSmoothKernel_sum _ fun π _ => (hterm π).const_smul _)),
      hF.map_sum hFc _ fun π _ => (hterm π).const_smul _]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => ?_)
    rw [hF.map_smul _ _ ((isAdmissible_iff hFc).2 (hterm π)), tensor_apply]
  have hsum : shuffleProduct F (onSmooth (crossContract K G H)) w =
      ((k.factorial * (q + r).factorial : ℕ) : ℝ)⁻¹ *
        ∑ θ, tensor F (onSmooth (crossContract K G H)) (reindex θ w) :=
    sum_shuffles_eq_inv_mul (fun θ => tensor F (onSmooth (crossContract K G H)) (reindex θ w))
      fun σ τ ρ => by
        rw [← reindex_reindex]
        exact tensor_reindex_blockPerm hF hFc hX hXc hFs hXs σ τ (hw.reindex ρ)
  rw [hsum, Finset.sum_congr rfl fun θ _ => hX' _ (hw.reindex θ), ← Finset.mul_sum,
    Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hpart : ∀ π : Equiv.Perm (Fin (1 + q + (1 + r))),
      ∑ θ, tensor F (fun t => pairTerm h' K (tensor G H) t π) (reindex θ w) =
        pairPart h (pairTerm h K (tensor F (tensor G H)) w)
          (Fin.natAdd k (π (frontPlace h' 0))) (Fin.natAdd k (π (frontPlace h' 1))) := by
    intro π
    have hμ : ∀ a, ((blockPerm 1 π * (finCongr (congrArg (k + ·) h')).permCongr
        (movePair k (q + r))) : Equiv.Perm (Fin (k + (1 + q + (1 + r))))) (frontPlace h a) = Fin.natAdd k (π (frontPlace h' a)) := fun a => by
      rw [Equiv.Perm.mul_apply, Equiv.permCongr_apply,
        show (finCongr (congrArg (k + ·) h')).symm (frontPlace h a) =
          frontPlace (by omega : 2 + (k + (q + r)) = k + (2 + (q + r))) a from Fin.ext rfl,
        movePair_frontPlace, show finCongr (congrArg (k + ·) h')
          (Fin.natAdd k (Fin.castAdd (q + r) a)) = Fin.natAdd k (frontPlace h' a) from Fin.ext rfl,
        blockPerm_natAdd]
    rw [← hμ, ← hμ, ← sum_frontPerm h]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [key π _ (hw.reindex θ), pairTerm, pairTerm, ← reindex_frontPerm_insertKernel,
      reindex_reindex]
  simp only [hpart]
  rw [sum_perm_pairPart h h' _ (Fin.natAdd k) (crossWeight (1 + q)),
    sum_crossWeight fun i j => pairPart h (pairTerm h K (tensor F (tensor G H)) w)
      (Fin.natAdd k i) (Fin.natAdd k j)]
  push_cast
  field_simp

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- Parts of functionals related by a permutation of the places. -/
theorem pairPart_pairTerm_translate {N' : ℕ} (h : 2 + m = N) (h' : 2 + m = N') (hN : N = N')
    {T : Functional E N} {T' : Functional E N'} {σ : Equiv.Perm (Fin N')} {c : ℝ}
    (hT : ∀ v, IsSmoothKernel v → T' (reindex σ (castKernel hN v)) = c * T v)
    (hK : IsSmoothKernel K) {w : Kernel E m} (hw : IsSmoothKernel w) (i j : Fin N) :
    pairPart h' (pairTerm h' K T' w) (σ (Fin.cast hN i)) (σ (Fin.cast hN j)) =
      c * pairPart h (pairTerm h K T w) i j := by
  subst hN
  rw [pairPart_apply h' (f := fun ρ => c * pairTerm h K T w ρ) fun ρ => ?_, pairPart,
    ← Finset.mul_sum]
  · simp [pairPart]
  · rw [pairTerm, ← reindex_reindex]
    exact hT _ ((hK.insertCast hw h).reindex ρ)

end BVTheory
