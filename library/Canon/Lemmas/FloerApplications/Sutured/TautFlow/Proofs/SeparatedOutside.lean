/-
The outside of finitely many compact sets with one sided connected frontiers.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.Unicoherent

/-!
# Connected outside

In a simply connected manifold the outside of finitely many disjoint compact sets, each with
connected frontier and with one side near each of its points, is connected.

## Main results

* `FarFloer.Sutured.isPreconnected_compl_iUnion`
* `FarFloer.Sutured.exists_subset_isPreconnected_diff`
-/

noncomputable section

open Set Filter Topology
open Canon Canon.Chartwise
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] {C : Set M}

/-- A closed set with one side near each of its points and connected frontier in the closure of
its outside has a preconnected outside. -/
theorem isPreconnected_compl_of_isPreconnected_frontier [PreconnectedSpace M] (hC : IsClosed C)
    (hloc : ∀ b ∈ C, ∃ W, IsOpen W ∧ b ∈ W ∧ IsPreconnected (W \ C))
    (hB : IsPreconnected (C ∩ closure Cᶜ)) : IsPreconnected Cᶜ := by
  intro u v hu hv huv ⟨p, hp, hpu⟩ ⟨q, hq, hqv⟩
  by_contra hne
  have hdisj : Disjoint (Cᶜ ∩ u) (Cᶜ ∩ v) :=
    disjoint_left.2 fun x hx hx' => hne ⟨x, hx.1, hx.2, hx'.2⟩
  -- no point of the set is approached from both parts
  have hsep : ∀ b ∈ C, b ∈ closure (Cᶜ ∩ u) → b ∉ closure (Cᶜ ∩ v) := by
    intro b hb hbu hbv
    obtain ⟨W, hW, hbW, hWc⟩ := hloc b hb
    obtain ⟨x, hxW, hxC, hxu⟩ := mem_closure_iff.1 hbu W hW hbW
    obtain ⟨y, hyW, hyC, hyv⟩ := mem_closure_iff.1 hbv W hW hbW
    obtain ⟨z, ⟨-, hzC⟩, hzu, hzv⟩ :=
      hWc u v hu hv (fun z hz => huv hz.2) ⟨x, ⟨hxW, hxC⟩, hxu⟩ ⟨y, ⟨hyW, hyC⟩, hyv⟩
    exact hne ⟨z, hzC, hzu, hzv⟩
  -- a part which does not approach the set is clopen
  have hclopen : ∀ w w' : Set M, IsOpen w → IsOpen w' → Cᶜ ⊆ w ∪ w' →
      Disjoint (Cᶜ ∩ w) (Cᶜ ∩ w') → C ∩ closure (Cᶜ ∩ w) = ∅ →
      (Cᶜ ∩ w).Nonempty → (Cᶜ ∩ w').Nonempty → False := by
    intro w w' hw hw' hww hd h0 hwne ⟨r, hr⟩
    have hcl : closure (Cᶜ ∩ w) ⊆ Cᶜ ∩ w := fun x hx => by
      have hxC : x ∈ Cᶜ := fun hxC => (eq_empty_iff_forall_notMem.1 h0) x ⟨hxC, hx⟩
      refine ⟨hxC, (hww hxC).resolve_right fun hxw' => ?_⟩
      obtain ⟨z, hz', hz⟩ :=
        mem_closure_iff.1 hx (Cᶜ ∩ w') (hC.isOpen_compl.inter hw') ⟨hxC, hxw'⟩
      exact disjoint_left.1 hd hz hz'
    have := IsClopen.eq_univ ⟨closure_subset_iff_isClosed.1 hcl, hC.isOpen_compl.inter hw⟩ hwne
    exact disjoint_left.1 hd (this.ge (mem_univ r)) hr
  by_cases h0 : C ∩ closure (Cᶜ ∩ u) = ∅
  · exact hclopen u v hu hv huv hdisj h0 ⟨p, hp, hpu⟩ ⟨q, hq, hqv⟩
  by_cases h1 : C ∩ closure (Cᶜ ∩ v) = ∅
  · exact hclopen v u hv hu (union_comm u v ▸ huv) hdisj.symm h1 ⟨q, hq, hqv⟩ ⟨p, hp, hpu⟩
  obtain ⟨b, hb, hbu⟩ := nonempty_iff_ne_empty.2 h0
  obtain ⟨c, hc, hcv⟩ := nonempty_iff_ne_empty.2 h1
  have hsub : Cᶜ ⊆ Cᶜ ∩ u ∪ Cᶜ ∩ v := fun x hx =>
    (huv hx).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
  obtain ⟨z, hz, hzu, hzv⟩ := isPreconnected_closed_iff.1 hB _ _ isClosed_closure
    isClosed_closure (fun x hx => closure_union.le (closure_mono hsub hx.2))
    ⟨b, ⟨hb, closure_mono inter_subset_left hbu⟩, hbu⟩
    ⟨c, ⟨hc, closure_mono inter_subset_left hcv⟩, hcv⟩
  exact hsep z hz.1 hzu hzv

/-- The outside of a closed set with one side near each of its points is preconnected if its
closure is. -/
theorem isPreconnected_compl_of_isPreconnected_closure (hC : IsClosed C)
    (hloc : ∀ b ∈ C, ∃ W, IsOpen W ∧ b ∈ W ∧ IsPreconnected (W \ C))
    (h : IsPreconnected (closure Cᶜ)) : IsPreconnected Cᶜ := by
  intro u v hu hv huv ⟨p, hp, hpu⟩ ⟨q, hq, hqv⟩
  by_contra hne
  have hsub : Cᶜ ⊆ Cᶜ ∩ u ∪ Cᶜ ∩ v := fun x hx =>
    (huv hx).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
  obtain ⟨z, -, hzu, hzv⟩ := isPreconnected_closed_iff.1 h _ _ isClosed_closure isClosed_closure
    ((closure_mono hsub).trans closure_union.le)
    ⟨p, subset_closure hp, subset_closure ⟨hp, hpu⟩⟩
    ⟨q, subset_closure hq, subset_closure ⟨hq, hqv⟩⟩
  by_cases hzC : z ∈ C
  · obtain ⟨W, hW, hzW, hWc⟩ := hloc z hzC
    obtain ⟨x, hxW, hxC, hxu⟩ := mem_closure_iff.1 hzu W hW hzW
    obtain ⟨y, hyW, hyC, hyv⟩ := mem_closure_iff.1 hzv W hW hzW
    obtain ⟨w, ⟨-, hwC⟩, hwu, hwv⟩ :=
      hWc u v hu hv (fun w hw => huv hw.2) ⟨x, ⟨hxW, hxC⟩, hxu⟩ ⟨y, ⟨hyW, hyC⟩, hyv⟩
    exact hne ⟨w, hwC, hwu, hwv⟩
  · rcases huv hzC with hz | hz
    · obtain ⟨w, hw, hwC, hwv⟩ := mem_closure_iff.1 hzv (Cᶜ ∩ u) (hC.isOpen_compl.inter hu)
        ⟨hzC, hz⟩
      exact hne ⟨w, hwC, hw.2, hwv⟩
    · obtain ⟨w, hw, hwC, hwu⟩ := mem_closure_iff.1 hzu (Cᶜ ∩ v) (hC.isOpen_compl.inter hv)
        ⟨hzC, hz⟩
      exact hne ⟨w, hwC, hwu, hw.2⟩

/-- In a simply connected manifold finitely many disjoint closed sets, each with connected
frontier and with one side at arbitrarily small neighbourhoods of its points, have a preconnected
outside. -/
theorem isPreconnected_compl_iUnion [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [NormalSpace M] {ι : Type*} [Finite ι] {C : ι → Set M} (hC : ∀ i, IsClosed (C i))
    (hd : Pairwise (Function.onFun Disjoint C))
    (hloc : ∀ i, ∀ b ∈ C i, ∀ O ∈ 𝓝 b, ∃ W ⊆ O, IsOpen W ∧ b ∈ W ∧ IsPreconnected (W \ C i))
    (hB : ∀ i, IsPreconnected (C i ∩ closure (C i)ᶜ)) : IsPreconnected (⋃ i, C i)ᶜ := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, IsPreconnected (⋃ i ∈ s, C i)ᶜ by simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using isPreconnected_univ
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    set D := ⋃ i ∈ s, C i
    have hD : IsClosed D := s.finite_toSet.isClosed_biUnion fun i _ => hC i
    have haD : Disjoint (C a) D := by
      refine disjoint_iUnion₂_right.2 fun i hi => hd fun h => ha ?_
      exact h ▸ hi
    refine isPreconnected_compl_of_isPreconnected_closure ((hC a).union hD) (fun b hb => ?_) ?_
    · obtain ⟨i, hi, hbi⟩ : ∃ i ∈ insert a s, b ∈ C i := by
        rcases hb with hb | hb
        · exact ⟨a, Finset.mem_insert_self a s, hb⟩
        · obtain ⟨i, hi, hbi⟩ := mem_iUnion₂.1 hb
          exact ⟨i, Finset.mem_insert_of_mem hi, hbi⟩
      set R := ⋃ j ∈ (insert a s).erase i, C j
      have hR : IsClosed R := ((insert a s).erase i).finite_toSet.isClosed_biUnion fun j _ => hC j
      have hbR : b ∉ R := by
        simp only [R, mem_iUnion, not_exists]
        exact fun j hj hbj => disjoint_left.1 (hd (Finset.ne_of_mem_erase hj)) hbj hbi
      obtain ⟨W, hWR, hW, hbW, hWc⟩ := hloc i b hbi Rᶜ (hR.isOpen_compl.mem_nhds hbR)
      refine ⟨W, hW, hbW, ?_⟩
      convert hWc using 1
      have hu : C a ∪ D = C i ∪ R := by
        rw [← Finset.set_biUnion_insert, ← Finset.insert_erase hi, Finset.set_biUnion_insert]
      ext x
      simp only [hu, Set.mem_sdiff, mem_union]
      exact ⟨fun h => ⟨h.1, fun h' => h.2 (.inl h')⟩,
        fun h => ⟨h.1, fun h' => h'.elim h.2 (hWR h.1)⟩⟩
    · have hca : IsPreconnected (C a)ᶜ := isPreconnected_compl_of_isPreconnected_frontier (hC a)
        (fun b hb => (hloc a b hb univ univ_mem).imp fun W h => h.2) (hB a)
      have hunion : closure (C a)ᶜ ∪ closure Dᶜ = univ := eq_univ_of_forall fun x =>
        (em (x ∈ C a)).elim (fun hx => .inr (subset_closure (disjoint_left.1 haD hx)))
          fun hx => .inl (subset_closure hx)
      have heq : closure (C a ∪ D)ᶜ = closure (C a)ᶜ ∩ closure Dᶜ := by
        refine Subset.antisymm (subset_inter (closure_mono (compl_subset_compl.2 subset_union_left))
          (closure_mono (compl_subset_compl.2 subset_union_right))) fun x hx => ?_
        rw [compl_union]
        by_cases hxa : x ∈ C a
        · rw [inter_comm]
          exact hD.isOpen_compl.inter_closure ⟨disjoint_left.1 haD hxa, hx.1⟩
        · exact (hC a).isOpen_compl.inter_closure ⟨hxa, hx.2⟩
      rw [heq]
      exact isPreconnected_inter_of_isClosed_of_union_eq_univ isClosed_closure isClosed_closure
        hca.closure ih.closure hunion

end FarFloer.Sutured

namespace FarFloer.Sutured

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- Near each of its points a compact side has one outside, at arbitrarily small neighbourhoods. -/
theorem exists_subset_isPreconnected_diff (hh : IsCompactSide h) {b : N} (hb : 0 ≤ h b) {O : Set N}
    (hO : O ∈ 𝓝 b) : ∃ W ⊆ O, IsOpen W ∧ b ∈ W ∧ IsPreconnected (W \ {x | 0 ≤ h x}) := by
  rcases hb.lt_or_eq with hpos | h0
  · refine ⟨interior O ∩ {x | 0 < h x}, inter_subset_left.trans interior_subset,
      isOpen_interior.inter hh.isOpen_pos, ⟨mem_interior_iff_mem_nhds.2 hO, hpos⟩, ?_⟩
    rw [eq_empty_of_forall_notMem fun x (hx : x ∈ (interior O ∩ {x | 0 < h x}) \ {x | 0 ≤ h x}) =>
      hx.2 (le_of_lt (show 0 < h x from hx.1.2))]
    exact isPreconnected_empty
  obtain ⟨ε, c, hε, hc, hct, hc0⟩ := hh.exists_slab
  have := (isTopologicalManifoldWithBoundary_zeros hh.contMDiff hh.regular
    hh.isCompact_zeros).locallyPathConnectedSpace
  set s₀ : {x | h x = 0} := ⟨b, h0.symm⟩
  have hmem : c ⁻¹' O ∈ 𝓝 (s₀, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)) :=
    hc.continuous.continuousAt.preimage_mem_nhds (by rwa [hc0])
  obtain ⟨A, hA, T, hT, hAT⟩ := mem_nhds_prod_iff.1 hmem
  obtain ⟨A', hA'A, hA'o, hsA', hA'c⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    inferInstance s₀ A hA
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.1 hT
  set d := min δ 1
  have hd : 0 < d := lt_min hδ one_pos
  set J : Set (Ioo (-1 : ℝ) 1) := {t | |(t : ℝ)| < d}
  have hJo : IsOpen J := isOpen_lt (by fun_prop) continuous_const
  refine ⟨c '' (A' ×ˢ J), ?_, hc.isOpenMap _ (hA'o.prod hJo),
    ⟨(s₀, ⟨0, by simp⟩), ⟨hsA', by simp [J, hd]⟩, hc0 _⟩, ?_⟩
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    refine hAT ⟨hA'A hs, hδT ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
    exact (show |(t : ℝ)| < d from ht).trans_le (min_le_left _ _)
  · have e : c '' (A' ×ˢ J) \ {x | 0 ≤ h x} =
        c '' (A' ×ˢ (Subtype.val ⁻¹' Ioo (-d) 0)) := by
      ext x
      constructor
      · rintro ⟨⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩, hn⟩
        have hlt : (t : ℝ) < 0 := by
          by_contra hle
          exact hn (show 0 ≤ h (c (s, t)) by rw [hct]; exact mul_nonneg hε.le (not_lt.1 hle))
        exact ⟨(s, t), ⟨hs, (abs_lt.1 ht).1, hlt⟩, rfl⟩
      · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
        refine ⟨⟨(s, t), ⟨hs, abs_lt.2 ⟨ht.1, ht.2.trans hd⟩⟩, rfl⟩, fun hle => ?_⟩
        have := mul_neg_of_pos_of_neg hε ht.2
        rw [← hct s] at this
        exact this.not_ge hle
    rw [e]
    refine (hA'c.isPreconnected.prod ?_).image _ hc.continuous.continuousOn
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (Ioo_subset_Ioo (by linarith [min_le_right δ 1]) zero_le_one)]
    exact isPreconnected_Ioo

end FarFloer.Sutured
