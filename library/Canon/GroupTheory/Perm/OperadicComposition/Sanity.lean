import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.GroupTheory.Perm.OperadicComposition
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the operadic composition of symmetric groups
-/

namespace OperadicCompositionSanity

open Equiv Equiv.Perm Finset

variable {n : ℕ} (m : Fin n → ℕ) (σ : Perm (Fin n)) (τ : ∀ i, Perm (Fin (m i)))

/-- The sum of the sizes of the first `i` blocks. -/
lemma sum_castLE_eq_sum_Iio (i : Fin n) :
    ∑ j : Fin i, m (Fin.castLE i.2.le j) = ∑ j ∈ Iio i, m j := by
  have h : (Iio i : Finset (Fin n)) = Finset.univ.map (Fin.castLEEmb i.2.le) := by
    ext j
    simp only [mem_map, mem_univ, true_and, mem_Iio]
    constructor
    · intro h
      exact ⟨⟨j, Fin.lt_def.mp h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact Fin.lt_def.mpr a.2
  rw [h, Finset.sum_map]
  rfl

/-- The sum of the sizes of the blocks that `σ` puts before the `i`-th one. -/
lemma sum_symm_castLE_eq_sum_filter (i : Fin n) :
    ∑ s : Fin (σ i), m (σ.symm (Fin.castLE (σ i).2.le s)) = ∑ j with σ j < σ i, m j := by
  rw [sum_castLE_eq_sum_Iio (fun s => m (σ.symm s)) (σ i)]
  refine Finset.sum_bij (fun s _ => σ.symm s) ?_ ?_ ?_ ?_
  · intro s hs
    simpa using hs
  · intro a _ b _ h
    exact σ.symm.injective h
  · intro j hj
    exact ⟨σ j, by simpa using hj, by simp⟩
  · intro s _
    rfl

/-- The `k`-th letter of the `i`-th block is the letter `pᵢ + k`. -/
lemma finSigmaFinEquiv_val (i : Fin n) (k : Fin (m i)) :
    ((finSigmaFinEquiv ⟨i, k⟩ : Fin (∑ i, m i)) : ℕ) = ∑ j ∈ Iio i, m j + k := by
  rw [finSigmaFinEquiv_apply, sum_castLE_eq_sum_Iio]

/-- The value of the composition at the `k`-th letter of the `i`-th block. -/
lemma operadicComp_finSigmaFinEquiv (i : Fin n) (k : Fin (m i)) :
    (operadicComp m σ τ (finSigmaFinEquiv ⟨i, k⟩) : ℕ) =
      ∑ j with σ j < σ i, m j + (τ i k : ℕ) := by
  have h : operadicComp m σ τ (finSigmaFinEquiv ⟨i, k⟩) =
      finCongr (Equiv.sum_comp σ.symm m)
        (finSigmaFinEquiv ⟨σ i, Fin.cast (by rw [Equiv.symm_apply_apply]) (τ i k)⟩) := by
    simp only [operadicComp, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply]
    congr 2
    rw [Equiv.symm_apply_eq]
    simp only [Equiv.sigmaCongrLeft_apply]
    refine Sigma.ext (by simp) ?_
    simp only
    rw [Fin.heq_ext_iff (by simp)]
    rfl
  rw [h, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp only [Fin.val_cast]
  rw [sum_symm_castLE_eq_sum_filter]

/-- The defining clause: the `k`-th letter `pᵢ + k` of the `i`-th block, where `pᵢ` is the sum of
the sizes of the earlier blocks, is sent to `qᵢ + τᵢ k`, where `qᵢ` is the sum of the `mⱼ` over
the `j` with `σ j < σ i`. -/
theorem operadicComp_apply (i : Fin n) (k : Fin (m i)) :
    ∃ x : Fin (∑ i, m i), (x : ℕ) = ∑ j ∈ Iio i, m j + k ∧
      (operadicComp m σ τ x : ℕ) = ∑ j with σ j < σ i, m j + (τ i k : ℕ) :=
  ⟨finSigmaFinEquiv ⟨i, k⟩, finSigmaFinEquiv_val m i k, operadicComp_finSigmaFinEquiv m σ τ i k⟩

/-- With the identity for `σ`, the letters of a block stay in the block. -/
lemma operadicComp_one_finSigmaFinEquiv (i : Fin n) (k : Fin (m i)) :
    operadicComp m 1 τ (finSigmaFinEquiv ⟨i, k⟩) = finSigmaFinEquiv ⟨i, τ i k⟩ := by
  apply Fin.ext
  have h : (Finset.univ.filter fun j => (1 : Perm (Fin n)) j < (1 : Perm (Fin n)) i) = Iio i := by
    ext j
    rw [mem_filter, mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ j, h⟩⟩
  rw [operadicComp_finSigmaFinEquiv, finSigmaFinEquiv_val, h]

/-- The composition of identities is the identity. -/
theorem operadicComp_one_one : operadicComp m 1 (fun _ => 1) = 1 := by
  ext x
  obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  rw [operadicComp_one_finSigmaFinEquiv]
  rfl

/-- The composition is the product of the permutation moving the blocks and the permutation
reordering the letters inside the blocks. -/
theorem operadicComp_eq_mul :
    operadicComp m σ τ = operadicComp m σ (fun _ => 1) * operadicComp m 1 τ := by
  ext x
  obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  rw [Perm.mul_apply, operadicComp_one_finSigmaFinEquiv, operadicComp_finSigmaFinEquiv,
    operadicComp_finSigmaFinEquiv]
  rfl

/-- With all blocks of size `1` the composition is `σ`. -/
theorem operadicComp_blocks_one (x : Fin n) :
    ((operadicComp (fun _ => 1) σ (fun _ => 1) (Fin.cast (by simp) x) :
      Fin (∑ _ : Fin n, 1)) : ℕ) = σ x := by
  have hx : Fin.cast (by simp) x = (finSigmaFinEquiv ⟨x, 0⟩ : Fin (∑ _ : Fin n, 1)) := by
    apply Fin.ext
    rw [finSigmaFinEquiv_val]
    simp
  have hc : (Finset.univ.filter fun j => σ j < σ x) = (Iio (σ x)).map σ.symm.toEmbedding := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_Iio, Equiv.coe_toEmbedding]
    constructor
    · intro h
      exact ⟨σ j, h, by simp⟩
    · rintro ⟨s, hs, rfl⟩
      simpa using hs
  rw [hx, operadicComp_finSigmaFinEquiv, hc]
  simp

/-- With a single block the composition is the permutation of that block. -/
theorem operadicComp_single (k : ℕ) (τ : Perm (Fin k)) (x : Fin k) :
    ((operadicComp (fun _ : Fin 1 => k) 1 (fun _ => τ) (Fin.cast (by simp) x) :
      Fin (∑ _ : Fin 1, k)) : ℕ) = τ x := by
  have hx : Fin.cast (by simp) x = (finSigmaFinEquiv ⟨0, x⟩ : Fin (∑ _ : Fin 1, k)) := by
    apply Fin.ext
    rw [finSigmaFinEquiv_val]
    simp
  rw [hx, operadicComp_finSigmaFinEquiv]
  simp

/-- Two blocks of sizes `1` and `2` exchanged, with nothing reordered inside: the first block
`{0}` goes to the end and the second block `{1, 2}` to the front, so `0 ↦ 2`, `1 ↦ 0`, `2 ↦ 1`. The
inverse permutation would send `0 ↦ 1`. -/
theorem operadicComp_swap_one_two :
    ∀ x : Fin 3, ((operadicComp ![1, 2] (Equiv.swap 0 1) (fun _ => 1) (Fin.cast (by decide) x) :
      Fin (∑ i, ![1, 2] i)) : ℕ) = ![2, 0, 1] x := by
  decide

/-- Two blocks of size `2` exchanged, the first block also reversed: `0 ↦ 3`, `1 ↦ 2`, `2 ↦ 0`,
`3 ↦ 1`. -/
theorem operadicComp_swap_two_two :
    ∀ x : Fin 4, ((operadicComp (fun _ : Fin 2 => 2) (Equiv.swap 0 1) ![Equiv.swap 0 1, 1]
      (Fin.cast (by decide) x) : Fin (∑ _ : Fin 2, 2)) : ℕ) = ![3, 2, 0, 1] x := by
  decide

/-- Three blocks of size `1` moved by the cycle `0 ↦ 1 ↦ 2 ↦ 0`: the composition is this cycle,
not its inverse. -/
theorem operadicComp_cycle_blocks :
    ∀ x : Fin 3, ((operadicComp ![1, 1, 1] (finRotate 3) (fun _ => 1) (Fin.cast (by decide) x) :
      Fin (∑ i, ![1, 1, 1] i)) : ℕ) = ![1, 2, 0] x := by
  decide

/-- One block of size `3` reordered by the cycle `0 ↦ 1 ↦ 2 ↦ 0`: the composition is this cycle,
not its inverse. -/
theorem operadicComp_cycle_inside :
    ∀ x : Fin 3, ((operadicComp (fun _ : Fin 1 => 3) 1 (fun _ => finRotate 3)
      (Fin.cast (by decide) x) : Fin (∑ _ : Fin 1, 3)) : ℕ) = ![1, 2, 0] x := by
  decide

/-- Blocks of sizes `2`, `0`, `3` moved by the cycle `0 ↦ 1 ↦ 2 ↦ 0`, with nothing reordered
inside: the block `{2, 3, 4}` comes first and the block `{0, 1}` follows it. -/
theorem operadicComp_cycle_two_zero_three :
    ∀ x : Fin 5, ((operadicComp ![2, 0, 3] (finRotate 3) (fun _ => 1) (Fin.cast (by decide) x) :
      Fin (∑ i, ![2, 0, 3] i)) : ℕ) = ![3, 4, 0, 1, 2] x := by
  decide

/-- The block composition `Equiv.Perm.blockSlotMap` of the unbiased semistrict structures cuts its
source into the blocks `m (σ j)` and its target into the blocks `m i`. It is the inverse of the
operadic composition of the inverse permutations. -/
theorem blockSlotMap_eq_inv_operadicComp :
    blockSlotMap m σ τ = (operadicComp m σ⁻¹ fun i => (τ i)⁻¹)⁻¹ := by
  ext x
  simp [blockSlotMap, operadicComp, Equiv.Perm.inv_def]

/-- Blocks of sizes `1` and `2` exchanged: the operadic composition sends `0 ↦ 2`, `1 ↦ 0`,
`2 ↦ 1`, and `Equiv.Perm.blockSlotMap` is the inverse permutation `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0`. -/
theorem operadicComp_swap_one_two_blockSlotMap :
    (∀ x : Fin 3, ((operadicComp ![1, 2] (Equiv.swap 0 1) (fun _ => 1) (Fin.cast (by decide) x) :
      Fin (∑ i, ![1, 2] i)) : ℕ) = ![2, 0, 1] x) ∧
    ∀ x : Fin 3, ((blockSlotMap ![1, 2] (Equiv.swap 0 1) (fun _ => 1) (Fin.cast (by decide) x) :
      Fin (∑ i, ![1, 2] i)) : ℕ) = ![1, 2, 0] x := by
  decide

end OperadicCompositionSanity
