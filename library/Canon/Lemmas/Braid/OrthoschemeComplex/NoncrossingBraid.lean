import Canon.Lemmas.Braid.DualSimplesPartition
import Canon.Lemmas.Combinatorics.NoncrossingRank
import Canon.Lemmas.FurtherTheorems.BandWordProblem.Simples

/-!
# Permutations and braids of noncrossing partitions

A noncrossing partition has a permutation, which runs downwards through each block, and a simple
braid with this permutation.  The order of the partitions is the prefix order of the braids.

## Main definitions

* `Braid.OrthoschemeComplex.blockPerm`: the permutation.
* `Braid.OrthoschemeComplex.simpleBraid`: the braid.
-/

open Equiv

namespace Braid.OrthoschemeComplex

open BraidGroup DualSimples

variable {n : ℕ}

open Classical in
/-- The next smaller point in the block of `i`, and the greatest point of the block when `i` is the
least one. -/
noncomputable def prevInBlock (p : NoncrossingPartition n) (i : Fin n) : Fin n :=
  if h : (Finset.univ.filter fun j => p.1 i j ∧ j < i).Nonempty then Finset.max' _ h
  else (Finset.univ.filter fun j => p.1 i j).max' ⟨i, by simp⟩

theorem prevInBlock_eq {p : NoncrossingPartition n} {i k : Fin n} (hik : p.1 i k)
    (h : (k < i ∧ ∀ x, p.1 i x → x < i → x ≤ k) ∨ ∀ x, p.1 i x → i ≤ x ∧ x ≤ k) :
    prevInBlock p i = k := by
  classical
  unfold prevInBlock
  split_ifs with hne
  · rcases h with ⟨hki, h⟩ | h
    · refine le_antisymm (Finset.max'_le _ _ _ fun x hx => ?_)
        (Finset.le_max' _ _ (by simp [hik, hki]))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact h x hx.1 hx.2
    · obtain ⟨j, hj⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact absurd (h j hj.1).1 (not_le.2 hj.2)
  · rcases h with ⟨hki, h⟩ | h
    · exact absurd ⟨k, by simp [hik, hki]⟩ hne
    · refine le_antisymm (Finset.max'_le _ _ _ fun x hx => ?_)
        (Finset.le_max' _ _ (by simpa using hik))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact (h x hx).2

/-- A simple braid has the blocks as the cycles of its permutation, which runs downwards through
them. -/
theorem exists_simple (p : NoncrossingPartition n) :
    ∃ s ∈ Garside.simples (bandGenerators n) (dualGarside n),
      Perm.SameCycle.setoid (toPerm n s) = p.1 ∧ ⇑(toPerm n s) = prevInBlock p := by
  obtain ⟨s, hs, h⟩ := exists_setoid_eq p
  refine ⟨s, hs, h, funext fun i => (prevInBlock_eq ?_ ?_).symm⟩
  · rw [← h]
    exact ⟨1, by simp⟩
  · obtain ⟨h1, h2⟩ := FurtherTheorems.BandWordProblem.isDescending_toPerm hs i
    rw [← h]
    exact (lt_or_ge (toPerm n s i) i).imp (fun hi => ⟨hi, h1 hi⟩) h2

/-- The permutation of a noncrossing partition.  It sends each point to the next smaller point of
its block, and the least point of a block to the greatest one. -/
noncomputable def blockPerm (p : NoncrossingPartition n) : Perm (Fin n) :=
  Equiv.ofBijective (prevInBlock p) <| by
    obtain ⟨s, -, -, h⟩ := exists_simple p
    exact h ▸ (toPerm n s).bijective

/-- The simple braid with the permutation of a noncrossing partition. -/
noncomputable def simpleBraid (p : NoncrossingPartition n) : BraidGroup n :=
  (exists_simple p).choose

theorem simpleBraid_mem (p : NoncrossingPartition n) :
    simpleBraid p ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
  (exists_simple p).choose_spec.1

theorem setoid_simpleBraid (p : NoncrossingPartition n) :
    Perm.SameCycle.setoid (toPerm n (simpleBraid p)) = p.1 :=
  (exists_simple p).choose_spec.2.1

theorem toPerm_simpleBraid (p : NoncrossingPartition n) : toPerm n (simpleBraid p) = blockPerm p :=
  Equiv.ext (congrFun (exists_simple p).choose_spec.2.2)

/-- The prefix order of the braids is the refinement of the partitions. -/
theorem simpleBraid_le_simpleBraid {p q : NoncrossingPartition n} :
    dualPrefixLE (simpleBraid p) (simpleBraid q) ↔ p ≤ q := by
  rw [dualPrefixLE_iff_setoid_le (simpleBraid_mem p) (simpleBraid_mem q), setoid_simpleBraid,
    setoid_simpleBraid]
  rfl

theorem simpleBraid_injective : Function.Injective (simpleBraid (n := n)) := fun p q h =>
  Subtype.ext (by rw [← setoid_simpleBraid, h, setoid_simpleBraid])

/-- Every simple braid belongs to a noncrossing partition. -/
theorem exists_simpleBraid_eq {s : BraidGroup n}
    (hs : s ∈ Garside.simples (bandGenerators n) (dualGarside n)) : ∃ p, simpleBraid p = s := by
  let p : NoncrossingPartition n := ⟨_, isNoncrossing_setoid hs⟩
  have h1 := (dualPrefixLE_iff_setoid_le hs (simpleBraid_mem p)).2 (setoid_simpleBraid p).ge
  have h2 := (dualPrefixLE_iff_setoid_le (simpleBraid_mem p) hs).2 (setoid_simpleBraid p).le
  refine ⟨p, inv_mul_eq_one.1 (DualGarside.eq_one_of_mem_of_inv_mem h2 ?_)⟩
  rw [mul_inv_rev, inv_inv]
  exact h1

theorem dualRank_simpleBraid (p : NoncrossingPartition n) :
    dualRank (simpleBraid p) = (p.rank : ℤ) := by
  have h := p.rank_add_card
  rcases n.eq_zero_or_pos with rfl | hn
  · have := BraidGroup.subsingleton_of_le_one (zero_le_one' ℕ)
    rw [Subsingleton.elim (simpleBraid p) 1, dualRank_one]
    omega
  · have h1 := card_cycles_add_dualRank hn (simpleBraid_mem p)
    rw [setoid_simpleBraid] at h1
    omega

/-- For comparable partitions `p` and `q` the braid `p⁻¹ * q` is simple. -/
theorem inv_mul_simpleBraid_mem {p q : NoncrossingPartition n} (h : p ≤ q) :
    (simpleBraid p)⁻¹ * simpleBraid q ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
  inv_mul_mem_simples (simpleBraid_mem q) (one_le_iff.2 (simpleBraid_mem p).1)
    (simpleBraid_le_simpleBraid.2 h) (dualPrefixLE_refl _)

end Braid.OrthoschemeComplex
