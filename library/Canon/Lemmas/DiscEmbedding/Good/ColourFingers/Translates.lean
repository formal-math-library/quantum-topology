/-
A neighbourhood which meets few translates.
-/
import Canon.Lemmas.DiscEmbedding.Good.SectionedNbhd

/-!
# Neighbourhoods meeting few translates

In a quotient covering let two compact sets be disjoint from their translates, and let all but
finitely many translates of the first miss the second.  Then the second has an open neighbourhood
disjoint from its translates which meets only those finitely many translates of the first.  Inside
it a colour commutation is a finger move in a four-manifold, and outside it nothing changes.

## Main results

* `DiscEmbedding.exists_nhd_disjoint_translates`: the neighbourhood.
-/

open scoped Pointwise Topology
open Set Function

namespace DiscEmbedding

variable {E M G : Type*} [TopologicalSpace E] [TopologicalSpace M] [Group G] [MulAction G E]
  {p : E → M} {K : Set E}

/-- A compact set disjoint from its translates has such a neighbourhood. -/
theorem exists_isOpen_disjoint_translates (hp : IsQuotientCoveringMap p G) [T2Space M]
    (hc : IsCompact K) (hK : ∀ x : G, x ≠ 1 → Disjoint K (x • K)) {W : Set E} (hW : IsOpen W)
    (hKW : K ⊆ W) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ ∀ x : G, x ≠ 1 → Disjoint V (x • V) := by
  obtain ⟨V, hV, hKV, hinj⟩ := (injOn_of_disjoint_translates hp hK).exists_isOpen_superset hc
    (fun e _ => hp.isCoveringMap.continuous.continuousAt)
    fun e _ => (hp.isCoveringMap.isLocalHomeomorph.isLocallyInjective e).imp
      fun u hu => ⟨hu.1.mem_nhds hu.2.1, hu.2.2⟩
  refine ⟨V ∩ W, hV.inter hW, subset_inter hKV hKW, inter_subset_right, fun x hx => ?_⟩
  refine disjoint_left.2 fun e he ⟨e', he', hee'⟩ => hx ?_
  have := hp.isCancelSMul
  have h : e' = e := hinj he'.1 he.1 (by rw [← hee']; exact (hp.map_smul x).symm)
  subst h
  exact IsCancelSMul.right_cancel x 1 e' (by simpa using hee')

/-- **A neighbourhood meeting few translates.** -/
theorem exists_nhd_disjoint_translates (hp : IsQuotientCoveringMap p G) [T2Space M]
    {Q L : Set E} (hQc : IsCompact Q) (hQ : ∀ x : G, x ≠ 1 → Disjoint Q (x • Q))
    (hLc : IsCompact L) (hL : ∀ x : G, x ≠ 1 → Disjoint L (x • L)) (F : Finset G)
    (hF : ∀ x ∉ F, Disjoint L (x • Q)) {W : Set E} (hW : IsOpen W) (hLW : L ⊆ W) :
    ∃ N, IsOpen N ∧ L ⊆ N ∧ N ⊆ W ∧ (∀ x : G, x ≠ 1 → Disjoint N (x • N)) ∧
      ∀ x ∉ F, Disjoint N (x • Q) := by
  have := hp.toContinuousConstSMul
  obtain ⟨V, hV, hQV, -, hVd⟩ :=
    exists_isOpen_disjoint_translates hp hQc hQ isOpen_univ (subset_univ Q)
  -- the other translates form a closed set
  set R := p ⁻¹' (p '' Q) \ ⋃ x ∈ F, x • V with hR
  have hRc : IsClosed R := ((hQc.image hp.isCoveringMap.continuous).isClosed.preimage
    hp.isCoveringMap.continuous).sdiff (isOpen_biUnion fun x _ => hV.smul x)
  have hmem : ∀ x ∉ F, x • Q ⊆ R := by
    rintro x hx _ ⟨q, hq, rfl⟩
    refine ⟨⟨q, hq, (hp.map_smul x).symm⟩, fun hmem => ?_⟩
    obtain ⟨y, hy, v, hv, hyv⟩ := mem_iUnion₂.1 hmem
    refine disjoint_left.1 (hVd (x⁻¹ * y) fun h => hx ?_) (hQV hq) ⟨v, hv, ?_⟩
    · rwa [inv_mul_eq_one.1 h]
    · simp only at hyv ⊢
      rw [mul_smul, hyv, inv_smul_smul]
  have hLR : L ⊆ Rᶜ := by
    rintro e he ⟨⟨q, hq, hqe⟩, hne⟩
    obtain ⟨x, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hqe.symm
    by_cases hx : x ∈ F
    · exact hne (mem_biUnion hx ⟨q, hQV hq, rfl⟩)
    · exact disjoint_left.1 (hF x hx) he ⟨q, hq, rfl⟩
  obtain ⟨N, hN, hLN, hNW, hNd⟩ := exists_isOpen_disjoint_translates hp hLc hL
    (hW.inter hRc.isOpen_compl) (subset_inter hLW hLR)
  exact ⟨N, hN, hLN, hNW.trans inter_subset_left, hNd, fun x hx =>
    disjoint_left.2 fun e he he' => (hNW he).2 (hmem x hx he')⟩

end DiscEmbedding
