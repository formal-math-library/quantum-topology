/-
The difference made by a family of one-node claspers whose proper subfamilies change nothing.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Clasper.YFiltration
import Canon.Lemmas.Combinatorics.SubsetSums

/-!
# Families of one-node claspers whose proper subfamilies change nothing

Let `S` be a family of `n` connected allowable graph claspers with one node each in a closed
oriented 3-manifold `N`, such that surgery on every proper subfamily gives `N` back and surgery on
the whole family gives `N'`.

## Main results

* `Clasper.yEquivalent_one_of_nodeSplit`: `N'` is `Y_1`-equivalent to `N`.
* `Clasper.sub_mem_yFiltration_of_nodeSplit`: the difference of their classes lies in the
  subgroup of index `m` of the clasper filtration, for every `m ≤ n`.
-/

open scoped Manifold ContDiff
open Set

namespace Clasper

variable {n : ℕ} {M N N' : BordismB.ClosedOrientedManifold 3}
  {S : Fin n → GraphClasper N.orientation (∅ : Set N.carrier)} {U : Fin n → Set N.carrier}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → N.carrier}

/-- After surgery on all but `m` members, the remaining members form a family in the same
manifold, surgery on which gives the manifold back unless it is on all of them. -/
theorem exists_subfamily_of_nodeSplit
    (hS : ∀ i, IsConnected (S i).carrier ∧ (S i).IsAllowable ∧ (S i).numNodes = 1 ∧
      (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hfull : IsTubeSurgery N.orientation (fun p : (Σ i : (Finset.univ : Finset (Fin n)),
      Fin (S i).numEdges × Bool) => κ p.1 p.2) N'.orientation)
    (hself : ∀ s : Finset (Fin n), s ≠ Finset.univ → IsTubeSurgery N.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) N.orientation)
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ (S' : Fin m → GraphClasper N.orientation (∅ : Set N.carrier))
      (U' : Fin m → Set N.carrier)
      (κ' : ∀ i, Fin (S' i).numEdges × Bool → ℝ × ℂ → N.carrier),
      (∀ i, IsConnected (S' i).carrier ∧ (S' i).IsAllowable ∧ (S' i).numNodes = 1 ∧
        (S' i).IsSurgeryTube (U' i) (κ' i)) ∧
      Pairwise (fun i j => Disjoint (U' i) (U' j)) ∧
      ∀ s : Finset (Fin m), IsTubeSurgery N.orientation
        (fun p : (Σ i : s, Fin (S' i).numEdges × Bool) => κ' p.1 p.2)
        (if s = Finset.univ then N' else N).orientation := by
  classical
  let φ : Fin m ↪ Fin n := Fin.castLEEmb hmn
  let a : Finset (Fin n) := Finset.univ.filter fun k => ∀ i, φ i ≠ k
  have ha : a ≠ Finset.univ := fun he =>
    (Finset.mem_filter.1 (he.symm ▸ Finset.mem_univ (φ ⟨0, hm⟩) : φ ⟨0, hm⟩ ∈ a)).2 _ rfl
  obtain ⟨j, S', U', κ', hj, hS', hU', hstage⟩ := exists_stage_family S (fun i => (hS i).2.2.2) hU
    a φ (fun i hi => (Finset.mem_filter.1 hi).2 i rfl) (hself a ha)
  refine ⟨S', U', κ', fun i => ?_, hU', fun s => ?_⟩
  · obtain ⟨hn1, -, hd, hcar, hκ⟩ := hS' i
    obtain ⟨hc, hal, h1, hκ0⟩ := hS (φ i)
    have hc' : IsConnected (S' i).carrier := by
      rw [hcar]
      exact hc.image j (hj.mono fun x hx =>
        mem_iUnion.2 ⟨i, hκ0.carrier_subset_tube hx⟩)
    exact ⟨hc', (GraphClasper.isAllowable_iff_of_isConnected hc').2
      ⟨hd.trans hal.1, by omega⟩, hn1.trans h1, hκ⟩
  · let c : Finset (Fin n) := a ∪ s.map φ
    have hc : ∀ k, k ∈ c ↔ k ∈ a ∨ ∃ i ∈ s, φ i = k := fun k => by simp [c]
    have hcu : c = Finset.univ ↔ s = Finset.univ := by
      refine ⟨fun h => Finset.eq_univ_of_forall fun i => ?_,
        fun h => Finset.eq_univ_of_forall fun k => (hc k).2 ?_⟩
      · obtain hi | ⟨l, hl, he⟩ := (hc (φ i)).1 (h.symm ▸ Finset.mem_univ _)
        · exact absurd rfl ((Finset.mem_filter.1 hi).2 i)
        · exact φ.injective he ▸ hl
      · by_cases hk : ∀ i, φ i ≠ k
        · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
        · push Not at hk
          obtain ⟨i, hi⟩ := hk
          exact Or.inr ⟨i, h.symm ▸ Finset.mem_univ i, hi⟩
    refine hstage s c hc ?_
    by_cases hs : s = Finset.univ
    · rw [if_pos hs, hcu.2 hs]
      exact hfull
    · rw [if_neg hs]
      exact hself c fun h => hs (hcu.1 h)

/-- The result of the surgery on the whole family is `Y_1`-equivalent to the manifold. -/
theorem yEquivalent_one_of_nodeSplit (hn : 1 ≤ n)
    (hS : ∀ i, IsConnected (S i).carrier ∧ (S i).IsAllowable ∧ (S i).numNodes = 1 ∧
      (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hfull : IsTubeSurgery N.orientation (fun p : (Σ i : (Finset.univ : Finset (Fin n)),
      Fin (S i).numEdges × Bool) => κ p.1 p.2) N'.orientation)
    (hself : ∀ s : Finset (Fin n), s ≠ Finset.univ → IsTubeSurgery N.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) N.orientation) :
    YEquivalent 1 N N' := by
  obtain ⟨S', U', κ', hS', -, hW⟩ :=
    exists_subfamily_of_nodeSplit hS hU hfull hself Nat.one_pos hn
  obtain ⟨hc, ha, h1, hκ⟩ := hS' 0
  have h : IsTubeSurgery N.orientation (κ' 0) N'.orientation := by
    have h' := hW Finset.univ
    rw [if_pos rfl] at h'
    exact (isTubeSurgery_reindex_iff
      { toFun := fun x => ⟨⟨0, Finset.mem_univ _⟩, x⟩
        invFun := fun p : (Σ i : (Finset.univ : Finset (Fin 1)), Fin (S' i).numEdges × Bool) =>
          (Subsingleton.elim (p.1 : Fin 1) 0 ▸ p.2 : Fin (S' 0).numEdges × Bool)
        left_inv := fun x => rfl
        right_inv := fun p => by
          obtain ⟨⟨i, hi⟩, x⟩ := p
          obtain rfl : i = 0 := Subsingleton.elim _ _
          rfl }).2 h'
  exact .of_isYSurgery ⟨S' 0, hc, ha, h1, U' 0, κ' 0, hκ, h⟩

/-- The difference of the classes of the manifold and of the result of surgery on the whole family
lies in the subgroup of index `m ≤ n`. -/
theorem sub_mem_yFiltration_of_nodeSplit
    (hS : ∀ i, IsConnected (S i).carrier ∧ (S i).IsAllowable ∧ (S i).numNodes = 1 ∧
      (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hfull : IsTubeSurgery N.orientation (fun p : (Σ i : (Finset.univ : Finset (Fin n)),
      Fin (S i).numEdges × Bool) => κ p.1 p.2) N'.orientation)
    (hself : ∀ s : Finset (Fin n), s ≠ Finset.univ → IsTubeSurgery N.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) N.orientation)
    (hN : YEquivalent 1 M N) (hN' : YEquivalent 1 M N') {m : ℕ} (hmn : m ≤ n) :
    FreeAbelianGroup.of (YClass.mk M N hN) - FreeAbelianGroup.of (YClass.mk M N' hN') ∈
      yFiltration M m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [yFiltration_zero]
    trivial
  obtain ⟨S', U', κ', hS', hU', hW'⟩ := exists_subfamily_of_nodeSplit hS hU hfull hself hm hmn
  let W : Finset (Fin m) → BordismB.ClosedOrientedManifold 3 := fun s =>
    if s = Finset.univ then N' else N
  have hW : ∀ s, YEquivalent 1 M (W s) := fun s => by
    simp only [W]
    split_ifs
    exacts [hN', hN]
  let x := ∑ s : Finset (Fin m),
    (-1 : ℤ) ^ s.card • FreeAbelianGroup.of (YClass.mk M (W s) (hW s))
  have hx : x ∈ yFiltration M m := AddSubgroup.subset_closure ⟨N, m, S', U', κ', W, hW, hN,
    fun i => ⟨(hS' i).1, (hS' i).2.1, (hS' i).2.2.2⟩, hU', by simp [(hS' _).2.2.1], hW', rfl⟩
  have hterm : ∀ s : Finset (Fin m), FreeAbelianGroup.of (YClass.mk M (W s) (hW s)) =
      FreeAbelianGroup.of (YClass.mk M N hN) + if s = Finset.univ then
        FreeAbelianGroup.of (YClass.mk M N' hN') - FreeAbelianGroup.of (YClass.mk M N hN)
      else 0 := fun s => by
    by_cases hs : s = Finset.univ
    · rw [YClass.mk_congr (h' := hN') (if_pos hs : W s = N'), if_pos hs, add_sub_cancel]
    · rw [YClass.mk_congr (h' := hN) (if_neg hs : W s = N), if_neg hs, add_zero]
  have he : x = (-1 : ℤ) ^ m •
      (FreeAbelianGroup.of (YClass.mk M N' hN') - FreeAbelianGroup.of (YClass.mk M N hN)) := by
    simp only [x, hterm, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      Finset.sum_neg_one_pow_card_fin ℤ hm, zero_smul, zero_add, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fin]
  rw [he] at hx
  have := AddSubgroup.zsmul_mem _ hx (-(-1) ^ m)
  rwa [smul_smul, neg_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, neg_one_zsmul,
    neg_sub] at this

end Clasper
