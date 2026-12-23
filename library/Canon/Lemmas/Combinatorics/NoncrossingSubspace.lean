/-
A linear model of the lattice of noncrossing partitions.
-/
import Canon.Lemmas.Combinatorics.NoncrossingRank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Noncrossing partitions as subspaces

For a field `K`, send a partition of `m + 1` points to the vectors on the first `m` points whose
sum over each block off the last point vanishes. This is an order embedding into the subspaces of
`Fin m → K` carrying the rank to the dimension, and the partition with one block to everything.

## Main definitions

* `NoncrossingPartition.blockSubspace K p`: the subspace of a partition.

## Main results

* `NoncrossingPartition.blockSubspace_le_iff`: it is an order embedding.
* `NoncrossingPartition.finrank_blockSubspace`: its dimension is the rank.
* `NoncrossingPartition.blockSubspace_indiscrete`: the top.
-/

open Function

namespace NoncrossingPartition

/-- The one-block partition has rank one less than the number of points. -/
theorem rank_indiscrete (n : ℕ) : (indiscrete (n + 1)).rank = n := by
  have : Subsingleton (Quotient (indiscrete (n + 1)).1) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  have : Nonempty (Quotient (indiscrete (n + 1)).1) := ⟨Quotient.mk _ 0⟩
  have := (indiscrete (n + 1)).rank_add_card
  rw [Nat.card_of_subsingleton (Classical.arbitrary _)] at this
  omega

/-- The partition into singletons has rank zero. -/
theorem rank_discrete (n : ℕ) : (discrete n).rank = 0 := by
  have h : Nat.card (Quotient (discrete n).1) = n :=
    (Nat.card_congr
      { toFun := Quotient.lift id fun _ _ h => h
        invFun := Quotient.mk _
        left_inv := fun z => Quotient.inductionOn z fun _ => rfl
        right_inv := fun _ => rfl }).trans (Nat.card_fin n)
  have := (discrete n).rank_add_card
  omega

variable {m : ℕ} (K : Type*) [Field K]

/-- The blocks off the last point. -/
abbrev OtherBlock (p : NoncrossingPartition (m + 1)) : Type :=
  {c : Quotient p.1 // c ≠ Quotient.mk _ (Fin.last m)}

open Classical in
/-- The sums over the blocks off the last point. -/
noncomputable def blockSums (p : NoncrossingPartition (m + 1)) :
    (Fin m → K) →ₗ[K] (OtherBlock p → K) where
  toFun f c := ∑ y, if Quotient.mk p.1 (Fin.castSucc y) = c.1 then f y else 0
  map_add' f g := by
    funext c
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  map_smul' a f := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite, mul_zero]

/-- The subspace of a partition. -/
noncomputable def blockSubspace (p : NoncrossingPartition (m + 1)) : Submodule K (Fin m → K) :=
  LinearMap.ker (blockSums K p)

open Classical in
/-- Membership: the sums over the blocks off the last point vanish. -/
theorem mem_blockSubspace {p : NoncrossingPartition (m + 1)} {f : Fin m → K} :
    f ∈ blockSubspace K p ↔ ∀ x, ¬ p.1 x (Fin.last m) →
      ∑ y, (if p.1 (Fin.castSucc y) x then f y else 0) = 0 := by
  simp only [blockSubspace, LinearMap.mem_ker, funext_iff, Pi.zero_apply, Subtype.forall]
  refine ⟨fun h x hx => ?_, fun h c hc => ?_⟩
  · refine (Finset.sum_congr rfl fun y _ => ?_).trans
      (h (Quotient.mk _ x) fun e => hx (Quotient.exact e))
    exact if_congr (Quotient.eq (r := p.1)).symm rfl rfl
  · induction c using Quotient.inductionOn with
    | h x =>
      refine (Finset.sum_congr rfl fun y _ => ?_).trans (h x fun e => hc (Quotient.sound e))
      exact if_congr (Quotient.eq (r := p.1)) rfl rfl

open Classical in
/-- A point gives the vector of that point, the last one none. -/
theorem blockSums_single (p : NoncrossingPartition (m + 1)) (x : Fin (m + 1)) (c : OtherBlock p) :
    blockSums K p (fun y => if Fin.castSucc y = x then (1 : K) else 0) c =
      if Quotient.mk p.1 x = c.1 then 1 else 0 := by
  simp only [blockSums, LinearMap.coe_mk, AddHom.coe_mk]
  induction x using Fin.lastCases with
  | last =>
    rw [if_neg (Ne.symm c.2)]
    exact Finset.sum_eq_zero fun y _ => by simp [(Fin.castSucc_lt_last y).ne]
  | cast x =>
    refine (Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)).trans (by simp)
    simp [hy]

/-- **The dimension is the rank.** -/
theorem finrank_blockSubspace (p : NoncrossingPartition (m + 1)) :
    Module.finrank K (blockSubspace K p) = p.rank := by
  classical
  have : Fintype (OtherBlock p) := Fintype.ofFinite _
  have hsurj : Surjective (blockSums K p) := fun g => by
    refine ⟨∑ d : OtherBlock p, g d • (fun y => if Fin.castSucc y = d.1.out then (1 : K) else 0),
      funext fun c => ?_⟩
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, blockSums_single, smul_eq_mul,
      Quotient.out_eq, mul_ite, mul_one, mul_zero, Subtype.coe_inj]
    simp
  have h := (blockSums K p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin] at h
  have hc : Fintype.card (OtherBlock p) + 1 = Nat.card (Quotient p.1) := by
    have : Nonempty (Quotient p.1) := ⟨Quotient.mk _ 0⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have := Fintype.card_pos (α := Quotient p.1)
    omega
  have := p.rank_add_card
  unfold blockSubspace
  omega

/-- **An order embedding.** -/
theorem blockSubspace_le_iff {p q : NoncrossingPartition (m + 1)} :
    blockSubspace K p ≤ blockSubspace K q ↔ p ≤ q := by
  classical
  refine ⟨fun h x x' hxx' => ?_, fun h f hf => ?_⟩
  · by_contra hq
    wlog hx : ¬ q.1 x (Fin.last m) generalizing x x'
    · refine this x' x (p.1.symm hxx') (fun e => hq (q.1.symm e)) fun e => ?_
      exact hq (q.1.trans (not_not.1 hx) (q.1.symm e))
    have hmem : (fun y => if Fin.castSucc y = x then (1 : K) else 0) -
        (fun y => if Fin.castSucc y = x' then (1 : K) else 0) ∈ blockSubspace K p := by
      refine LinearMap.mem_ker.2 (funext fun c => ?_)
      rw [map_sub, Pi.sub_apply, blockSums_single, blockSums_single,
        Quotient.sound hxx', sub_self, Pi.zero_apply]
    have h0 := congrFun (LinearMap.mem_ker.1 (h hmem)) ⟨Quotient.mk _ x, fun e => hx
      (Quotient.exact e)⟩
    rw [map_sub, Pi.sub_apply, blockSums_single, blockSums_single, if_pos rfl,
      if_neg fun e => hq (q.1.symm (Quotient.exact e))] at h0
    simp at h0
  · have := Fintype.ofFinite (Quotient p.1)
    set π : Quotient p.1 → Quotient q.1 := Quotient.map' id fun _ _ e => h e with hπ
    refine LinearMap.mem_ker.2 (funext fun c => ?_)
    change ∑ y, (if Quotient.mk q.1 (Fin.castSucc y) = c.1 then f y else 0) = 0
    rw [← Finset.sum_fiberwise Finset.univ fun y => Quotient.mk p.1 (Fin.castSucc y)]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hd : π d = c.1
    · have hd' : d ≠ Quotient.mk p.1 (Fin.last m) := fun e => c.2 (hd.symm.trans (e ▸ rfl))
      refine Eq.trans ?_ (congrFun (LinearMap.mem_ker.1 hf) ⟨d, hd'⟩)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : Quotient.mk p.1 (Fin.castSucc y) = d
      · rw [if_pos hy, if_pos hy, if_pos (hd ▸ hy ▸ rfl)]
      · rw [if_neg hy, if_neg hy]
    · refine Finset.sum_eq_zero fun y hy => if_neg fun e => hd ?_
      rw [← (Finset.mem_filter.1 hy).2]
      exact e

/-- **The top.** -/
theorem blockSubspace_indiscrete : blockSubspace K (indiscrete (m + 1)) = ⊤ :=
  Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_blockSubspace, rank_indiscrete, Module.finrank_pi, Fintype.card_fin]

end NoncrossingPartition
