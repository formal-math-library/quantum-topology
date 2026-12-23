/-
The sum of the positive coroots is positive on the positive roots.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The sum of the positive coroots

For a base of a root datum, the sum `2ρ̌` of the positive coroots takes the value `2` on each simple
root, hence twice the height on every root; no reducedness hypothesis is needed.

## Main results

* `RootPairing.Base.toLinearMap_root_sum_posCoroot`: `⟨α, 2ρ̌⟩ = 2 ht α`.
-/

noncomputable section

open Function

namespace RootPairing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}

/-- The character group of a root datum has no torsion. -/
theorem isAddTorsionFree_left (P : RootDatum ι X Y) : IsAddTorsionFree X where
  nsmul_right_injective n hn x x' h :=
    (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective <| LinearMap.ext fun y ↦ by
      have := congrArg (fun v ↦ P.toLinearMap v y) h
      simpa [hn] using this

/-- The cocharacter group of a root datum has no torsion. -/
theorem isAddTorsionFree_right (P : RootDatum ι X Y) : IsAddTorsionFree Y :=
  isAddTorsionFree_left P.flip

namespace Base

variable [Finite ι] (b : P.Base)

/-- A simple reflection keeps every other positive root positive. -/
theorem isPos_reflectionPerm {i j : ι} (hj : j ∈ b.support) (hi : b.IsPos i) (hij : i ≠ j) :
    b.IsPos (P.reflectionPerm j i) := by
  classical
  have := isAddTorsionFree_left P
  have := isAddTorsionFree_right P
  obtain ⟨f, hf₀, hf₁, hf₂⟩ := b.exists_root_eq_sum_int i
  have hpos : 0 < f := by
    refine hf₁.resolve_right fun hneg ↦ ?_
    rw [isPos_iff, height_eq_sum hf₂] at hi
    exact (Finset.sum_nonpos fun l _ ↦ hneg.le l).not_gt hi
  obtain ⟨l, hl, hlj, hlf⟩ : ∃ l ∈ b.support, l ≠ j ∧ 0 < f l := by
    by_contra! hc
    have hz : ∀ l ∈ b.support, l ≠ j → f l • P.root l = 0 := fun l hl hlj ↦ by
      rw [le_antisymm (hc l hl hlj) (hpos.le l), zero_smul]
    have hroot : P.root i = f j • P.root j := by rw [hf₂, Finset.sum_eq_single_of_mem j hj hz]
    rcases b.eq_one_or_neg_one_of_mem_support_of_smul_mem j hj (f j) ⟨i, hroot⟩ with h | h
    · exact hij (P.root.injective (by rw [hroot, h, one_smul]))
    · have := hpos.le j
      simp [h] at this
  let p : ℤ := P.pairing i j
  let g : ι → ℤ := f - Pi.single j p
  have hg : P.root (P.reflectionPerm j i) = ∑ m ∈ b.support, g m • P.root m := by
    simp [g, sub_smul, Finset.sum_sub_distrib, ← hf₂, root_reflectionPerm, reflection_apply_root,
      Pi.single_apply, ite_smul, hj, p]
  have hg₀ : g.support ⊆ b.support := fun m hm ↦ by
    by_contra hm'
    have hfm : f m = 0 := notMem_support.mp fun h ↦ hm' (hf₀ h)
    have hmj : m ≠ j := fun h ↦ hm' (h ▸ hj)
    simp [g, hfm, hmj] at hm
  have hnot : ¬ g ≤ 0 := fun h ↦ by
    have := h l
    simp [g, hlj] at this
    omega
  have hgpos := (b.not_nonpos_iff_pos_of_sum_mem_range_root g ⟨_, hg⟩ hg₀).mp hnot
  rw [isPos_iff', height_eq_sum hg]
  exact Finset.sum_nonneg fun m _ ↦ hgpos.le m

/-- The sum `2ρ̌` of the positive coroots takes the value two on every simple root. -/
theorem toLinearMap_simpleRoot_sum_posCoroot {j : ι} (hj : j ∈ b.support) :
    P.toLinearMap (P.root j) (∑ᶠ (i) (_ : b.IsPos i), P.coroot i) = 2 := by
  classical
  cases nonempty_fintype ι
  have hsum : (∑ᶠ (i) (_ : b.IsPos i), P.coroot i) =
      ∑ i ∈ Finset.univ.filter b.IsPos, P.coroot i :=
    finsum_cond_eq_sum_of_cond_iff _ (by simp)
  have hjmem : j ∈ Finset.univ.filter b.IsPos := by simp [isPos_of_mem_support hj]
  rw [hsum, map_sum, ← Finset.add_sum_erase _ _ hjmem, P.root_coroot_two]
  set S := (Finset.univ.filter b.IsPos).erase j
  suffices ∑ i ∈ S, P.toLinearMap (P.root j) (P.coroot i) = 0 by rw [this, add_zero]
  have hS : ∀ i, i ∈ S → P.reflectionPerm j i ∈ S := fun i hi ↦ by
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨fun h ↦ ?_, b.isPos_reflectionPerm hj hi.2 hi.1⟩
    let := P.indexNeg
    have hneg : i = -j := by
      have h' := congrArg (P.reflectionPerm j) h
      rwa [reflectionPerm_self] at h' 
    exact (IsPos.neg_iff_not b j).mp (hneg ▸ hi.2) (isPos_of_mem_support hj)
  have h1 : ∑ i ∈ S, P.toLinearMap (P.root j) (P.coroot (P.reflectionPerm j i)) =
      ∑ i ∈ S, P.toLinearMap (P.root j) (P.coroot i) :=
    Finset.sum_nbij' (P.reflectionPerm j) (P.reflectionPerm j) hS hS
      (fun i _ ↦ reflectionPerm_self P j i) (fun i _ ↦ reflectionPerm_self P j i)
      (fun _ _ ↦ rfl)
  have h2 : ∀ i, P.toLinearMap (P.root j) (P.coroot (P.reflectionPerm j i)) =
      -P.toLinearMap (P.root j) (P.coroot i) := fun i ↦ by
    simp [coroot_reflectionPerm, coreflection_apply, smul_eq_mul]
    ring
  simp only [h2, Finset.sum_neg_distrib] at h1
  omega

/-- The sum `2ρ̌` of the positive coroots takes twice the height as value on every root. -/
theorem toLinearMap_root_sum_posCoroot (i : ι) :
    P.toLinearMap (P.root i) (∑ᶠ (l) (_ : b.IsPos l), P.coroot l) = 2 * b.height i := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  rw [height_eq_sum hf, hf, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [map_smul, LinearMap.smul_apply, b.toLinearMap_simpleRoot_sum_posCoroot hl, smul_eq_mul,
    mul_comm]

/-- The positive roots are those on which `2ρ̌` is positive. -/
theorem isPos_iff_zero_lt_sum_posCoroot (i : ι) :
    b.IsPos i ↔ 0 < P.toLinearMap (P.root i) (∑ᶠ (l) (_ : b.IsPos l), P.coroot l) := by
  rw [toLinearMap_root_sum_posCoroot, isPos_iff]
  omega

end Base

end RootPairing
