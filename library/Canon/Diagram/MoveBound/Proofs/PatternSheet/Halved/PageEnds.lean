/-
The ends of the pages of a pattern on the exterior of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.PieceEnds

/-!
# The pages and their ends

An edge of a page that has a barycentre among its ends is on two triangles of the page, unless it
is half a gap of the binding; then it is on one.  An edge of a page in the boundary is on one, and
it carries a point only if it is a cap of that level.  So the paths in a page end on the binding and
at the caps of its level.

## Main results

* `LowDimensionalTopology.GridJoin.page_end_iff`: the ends of a page.
-/

open Canon Canon.TetraComplex Finset LowDimensionalTopology.Matching

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Rim n}
  {x y : Finset (Vertex n) × Finset (Vertex n)} {k : ZMod n}
  (htri : ∀ F, F ∈ (exterior G).tetraComplex.triangles ↔
    F ∈ (exterior G).complex.faces ∧ F.card = 3)

include htri

omit htri in
/-- Two third pairs in a page make two triangles. -/
theorem page_filter_ne_one (hx : IsPair G x) (hy : IsPair G y)
    {z₁ z₂ : Finset (Vertex n) × Finset (Vertex n)} (hz : IsPair G z₁) (hne : z₁ ≠ z₂)
    (hzx : z₁ ≠ x) (hzy : z₁ ≠ y) (h₁ : vertexSet G {x, y, z₁} ∈ pageTris G k)
    (h₂ : vertexSet G {x, y, z₂} ∈ pageTris G k) :
    ((pageTris G k).filter (vertexSet G {x, y} ⊆ ·)).card ≠ 1 := fun h => by
  obtain ⟨F, hF⟩ := card_eq_one.1 h
  have e₁ : vertexSet G {x, y, z₁} ∈ ({F} : Finset _) :=
    hF ▸ mem_filter.2 ⟨h₁, vertexSet_pair_subset hx hy _⟩
  have e₂ : vertexSet G {x, y, z₂} ∈ ({F} : Finset _) :=
    hF ▸ mem_filter.2 ⟨h₂, vertexSet_pair_subset hx hy _⟩
  rw [mem_singleton] at e₁ e₂
  exact hne (third_inj hx hy hz hzx hzy (e₁.trans e₂.symm))

/-- A half gap of the binding is on one triangle of each page. -/
theorem binding_filter (hn : 3 ≤ n) (g : Fin n) (b : Bool) :
    ((pageTris G k).filter (vertexSet G {segFst g b, segSnd g b} ⊆ ·)).card = 1 := by
  obtain ⟨c, hc, hS⟩ : ∃ c, (c = g ∨ c = g + 1) ∧ ({segFst g b, segSnd g b} : Finset _) =
      {(∅, gapFace g), ({.inl c}, gapFace g)} := by
    cases b
    · exact ⟨g, .inl rfl, pair_comm _ _⟩
    · exact ⟨g + 1, .inr rfl, rfl⟩
  rw [hS]
  set x : Finset (Vertex n) × Finset (Vertex n) := (∅, gapFace g)
  set y : Finset (Vertex n) × Finset (Vertex n) := ({.inl c}, gapFace g)
  have hx : IsPair G x := isPair_gap hn G g
  have hy : IsPair G y := isPair_gap_column hn G hc
  have hxy : x < y := lt_of_le_of_ne ⟨empty_subset _, subset_rfl⟩ (by simp [x, y])
  set z : Finset (Vertex n) × Finset (Vertex n) :=
    ({.inl c}, insert (.inr (rowOf k)) (gapFace g))
  have hnot : (.inr (rowOf k) : Vertex n) ∉ gapFace g := by simp
  have hz : IsPair G z := ⟨.inr (singleton_mem_arcFaces G _),
    mem_joinFaces.2 ⟨insert_nonempty _ _, g, rowOf k,
      insert_subset (mem_union_right _ (by simp)) subset_union_left⟩,
    notMem_arcFaces_gap hn G (subset_insert _ _),
    singleton_subset_iff.2 (mem_insert_of_mem (by rcases hc with rfl | rfl <;> simp))⟩
  have hyz : y < z := lt_of_le_of_ne ⟨subset_rfl, subset_insert _ _⟩ fun e =>
    hnot (by rw [show gapFace g = insert (.inr (rowOf k)) (gapFace g) from (Prod.ext_iff.1 e).2]
             exact mem_insert_self _ _)
  have hmem : vertexSet G {x, y, z} ∈ pageTris G k := by
    refine vertexSet_mem_pageTris htri hx hy hz hxy hyz ?_ ?_
    · exact singleton_subset_iff.2 (by rcases hc with rfl | rfl <;> simp [x])
    · intro r hr
      simpa [z] using hr
  have hsub := vertexSet_pair_subset hx hy z
  refine card_eq_one.2 ⟨vertexSet G {x, y, z}, eq_singleton_iff_unique_mem.2
    ⟨mem_filter.2 ⟨hmem, hsub⟩, fun F hF => ?_⟩⟩
  obtain ⟨hF, he⟩ := mem_filter.1 hF
  obtain ⟨z', hz', rfl⟩ := exists_third htri (j := k)
    (mem_union_left _ (mem_union_left _ hF)) hx hy hxy he
  obtain ⟨u, hu⟩ := exists_vertexPair_eq hz'.isPair
  have hk : z'.2.toRight ⊆ {rowOf k} := hu ▸ (mem_pageTris.1 hF).2 u (by simp [hu])
  have hd : x.1.card = 0 ∧ x.2.card = 2 ∧ y.1.card = 1 ∧ y.2.card = 2 := by
    simp [x, y, gapFace, (add_one_ne hn g).symm]
  obtain ⟨h3, hy', h1⟩ : z'.2.card = 3 ∧ y < z' ∧ z'.1.card = 1 := by
    rcases hz' with h | h | h <;> have hs := h.dims <;> simp only [pairDims, Prod.mk.injEq] at hs
    · omega
    · omega
    · exact ⟨by omega, h.lt₂, by omega⟩
  have e₁ : z'.1 = z.1 := (eq_of_subset_of_card_le hy'.le.1 (by omega)).symm
  have e₂ : z'.2 = z.2 := by
    refine (eq_of_subset_of_card_le (insert_subset (mem_toRight.1 ?_) hy'.le.2) ?_).symm
    · rw [toRight_eq_of_card_three hz'.isPair.2.1 h3 hk]
      exact mem_singleton_self _
    · rw [h3, card_insert_of_notMem hnot]
      exact (by omega : 3 ≤ y.2.card + 1)
  rw [Prod.ext e₁ e₂]

/-- An edge of the boundary in a page is on one triangle of it. -/
theorem cap_page_filter (hn : 3 ≤ n) (hR : R.IsRimOf G) {s : Fin n} {l : ℤ} (h₁ : R.lo s < l)
    (h₂ : l < R.hi s) (hk : (l : ZMod n) = k) :
    ((pageTris G k).filter (vertexSet G {rimFst R (s, l), rimSnd G R (s, l)} ⊆ ·)).card = 1 := by
  obtain ⟨a₁, a₂, a₃⟩ := isPair_rim (p := (s, l)) hn hR h₁.le h₂.le
  have hx : rimFst R (s, l) = ({.inl s}, {.inl s, .inr (rowOf (l : ZMod n))}) := by
    simp [rimFst, h₁.ne', h₂.ne]
  set x := rimFst R (s, l)
  set y := rimSnd G R (s, l)
  have hy1 : y.1 = x.1 := rfl
  have hyR : y.2.toRight ⊆ {rowOf k} := by
    show (gapFace (sideGap G R s) ∪ x.2).toRight ⊆ _
    intro c hc
    rw [hx] at hc
    simpa [hk] using hc
  set z : Finset (Vertex n) × Finset (Vertex n) := (∅, x.2)
  have hz : IsPair G z := ⟨.inl rfl, a₁.2.1, a₁.2.2.1, empty_subset _⟩
  have hzx : z < x := lt_of_le_of_ne ⟨empty_subset _, subset_rfl⟩ fun e => by
    have := (Prod.ext_iff.1 e).1
    rw [hx] at this
    simp [z] at this
  have hmem : vertexSet G {x, y, z} ∈ pageTris G k := by
    rw [pair_comm y, insert_comm x]
    exact vertexSet_mem_pageTris htri hz a₁ a₂ hzx a₃ (hy1.subset.trans a₁.2.2.2) hyR
  have hsub := vertexSet_pair_subset a₁ a₂ z
  refine card_eq_one.2 ⟨vertexSet G {x, y, z}, eq_singleton_iff_unique_mem.2
    ⟨mem_filter.2 ⟨hmem, hsub⟩, fun F hF => ?_⟩⟩
  obtain ⟨hF, he⟩ := mem_filter.1 hF
  obtain ⟨z', hz', rfl⟩ := exists_third htri (j := k)
    (mem_union_left _ (mem_union_left _ hF)) a₁ a₂ a₃ he
  obtain ⟨u, hu⟩ := exists_vertexPair_eq hz'.isPair
  have hzk : z'.2.toRight ⊆ {rowOf k} := hu ▸ (mem_pageTris.1 hF).2 u (by simp [hu])
  have hc3 := card_le_three_of_page hz'.isPair.2.1 hzk
  have hy3 := card_le_three_of_page a₂.2.1 hyR
  have hd : x.1.card = 1 ∧ x.2.card = 2 := by
    rw [hx]
    exact ⟨rfl, card_pair (by simp)⟩
  obtain ⟨hlt, h1⟩ : z' < x ∧ z'.1.card = 0 := by
    rcases hz' with h | h | h <;> have hs := h.dims <;>
      simp only [pairDims, Prod.mk.injEq, hy1] at hs
    · exact ⟨h.lt₁, by omega⟩
    · omega
    · omega
  have hu2 := hz'.isPair.card_snd
  rw [show z' = z from Prod.ext (card_eq_zero.1 h1)
    (eq_of_subset_of_card_le hlt.le.2 (show x.2.card ≤ z'.2.card by omega))]

/-- An edge of a page at a barycentre is half a gap of the binding or on two of its triangles. -/
theorem interior_filter (hn : 3 ≤ n) (hx : IsPair G x) (hy : IsPair G y) (hxy : x < y)
    (hcr : y.1 ⊆ x.2) (ha : x.1 = ∅)
    (h1 : ((pageTris G k).filter (vertexSet G {x, y} ⊆ ·)).card = 1) :
    ∃ g b, vertexSet G {x, y} = vertexSet G {segFst g b, segSnd g b} := by
  have kill := fun (z₁ z₂ : _) hz hne hzx hzy a b =>
    page_filter_ne_one hx hy (z₁ := z₁) (z₂ := z₂) hz hne hzx hzy a b h1
  obtain ⟨F, hF⟩ := card_eq_one.1 h1
  obtain ⟨hF, he⟩ := mem_filter.1 (hF.symm ▸ mem_singleton_self F)
  obtain ⟨z₀, hz₀, rfl⟩ := exists_third htri (j := k)
    (mem_union_left _ (mem_union_left _ hF)) hx hy hxy he
  have rows : ∀ w ∈ ({x, y, z₀} : Finset _), w.2.toRight ⊆ {rowOf k} := fun w hw => by
    have hwp : IsPair G w := by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [hx, hy, hz₀.isPair]
    obtain ⟨u, hu⟩ := exists_vertexPair_eq hwp
    exact hu ▸ (mem_pageTris.1 hF).2 u (by simp only [mem_vertexSet, hu, hw])
  have hyk := rows y (by simp)
  have hxk := rows x (by simp)
  have hx0 : x.1.card = 0 := by simp [ha]
  have b₁ := hx.card_snd
  have b₂ := hy.card_fst_le
  have b₃ := card_le_three_of_page hy.2.1 hyk
  have b₄ := hx.three_le_of_card_fst hy hcr
  have b₅ := pairDims_lt hxy
  have b₆ := card_le_card hxy.le.2
  have pageBetween : ∀ w, IsPair G w → x < w → w < y →
      vertexSet G {x, y, w} ∈ pageTris G k := fun w hw h₁ h₂ => by
    rw [pair_comm y]
    exact vertexSet_mem_pageTris htri hx hw hy h₁ h₂ hcr hyk
  have arcOrPage : ∀ (a : Finset (Vertex n)), a ∈ arcFaces G → a ⊆ y.2 → 3 ≤ y.2.card →
      IsPair G (a, y.2) := fun a ha' hau _ => ⟨.inr ha', hy.2.1, hy.2.2.1, hau⟩
  rcases (show x.2.card = 2 ∧ y.1.card = 0 ∧ y.2.card = 3 ∨
      x.2.card = 2 ∧ y.1.card = 1 ∧ y.2.card = 2 ∨ x.2.card = 2 ∧ y.1.card = 1 ∧ y.2.card = 3 ∨
      x.2.card = 3 ∧ y.1.card = 1 ∧ y.2.card = 3 ∨ x.2.card = 3 ∧ y.1.card = 2 ∧ y.2.card = 3 by
    omega) with h | h | h | h | h
  · -- one above for each end of the lesser edge
    obtain ⟨c₁, c₂, hne, hc⟩ := card_eq_two.1 h.1
    have hy0 : y.1 = ∅ := card_eq_zero.1 h.2.1
    have mk : ∀ c ∈ x.2, IsPair G ({c}, y.2) ∧
        vertexSet G {x, y, ({c}, y.2)} ∈ pageTris G k ∧
        (({c}, y.2) : Finset (Vertex n) × Finset (Vertex n)) ≠ x ∧
        (({c}, y.2) : Finset (Vertex n) × Finset (Vertex n)) ≠ y := fun c hc' => by
      have hp := arcOrPage _ (singleton_mem_arcFaces G c)
        (singleton_subset_iff.2 (hxy.le.2 hc')) (by omega)
      have hlt : y < ({c}, y.2) := lt_of_le_of_ne ⟨hy0 ▸ empty_subset _, subset_rfl⟩ fun e => by
        have := (Prod.ext_iff.1 e).1
        simp [hy0] at this
      exact ⟨hp, vertexSet_mem_pageTris htri hx hy hp hxy hlt (singleton_subset_iff.2 hc') hyk,
        (hxy.trans hlt).ne', hlt.ne'⟩
    obtain ⟨hp, hm₁, n₁, n₂⟩ := mk c₁ (hc ▸ by simp)
    exact (kill _ _ hp (fun e => hne (singleton_injective (Prod.ext_iff.1 e).1)) n₁ n₂ hm₁
      (mk c₂ (hc ▸ by simp)).2.1).elim
  · -- on the binding, or one above for each neighbouring column
    have hxy2 : x.2 = y.2 := eq_of_subset_of_card_le hxy.le.2 (by omega)
    obtain ⟨c, hc⟩ := card_eq_one.1 h.2.1
    have hcx : c ∈ x.2 := hcr (hc ▸ mem_singleton_self c)
    obtain ⟨h3, hsub, hzk⟩ : z₀.2.card = 3 ∧ x.2 ⊆ z₀.2 ∧ z₀.2.toRight ⊆ {rowOf k} := by
      refine ⟨?_, ?_, rows z₀ (by simp)⟩ <;>
        rcases hz₀ with h' | h' | h' <;> have hs := h'.dims <;>
          simp only [pairDims, Prod.mk.injEq] at hs
      all_goals first | omega | exact h'.lt₁.le.2.trans h'.lt₂.le.2
    obtain ⟨g, hg⟩ := eq_gap_insert_of_card_three hz₀.isPair.2.1 h3 hzk
    have hgsub : ∀ a ∈ x.2, a = .inr (rowOf k) ∨ a ∈ gapFace g := fun a ha' =>
      mem_insert.1 (hg ▸ hsub ha')
    by_cases hr : (.inr (rowOf k) : Vertex n) ∈ x.2
    · obtain ⟨w, hw, hwe⟩ := exists_pair_eq hr h.1 (subset_refl x.2)
      obtain ⟨d, rfl⟩ : ∃ d, w = .inl d := by
        rcases hgsub w (mem_of_mem_erase hw) with e | e
        · exact absurd e (mem_erase.1 hw).1
        · rcases mem_gapFace.1 e with rfl | rfl <;> exact ⟨_, rfl⟩
      have mk : ∀ d' : Fin n, (d' = d + 1 ∨ d' = d - 1) →
          IsPair G (y.1, insert (.inl d') x.2) ∧
          vertexSet G {x, y, (y.1, insert (.inl d') x.2)} ∈ pageTris G k ∧
          ((y.1, insert (.inl d') x.2) : Finset (Vertex n) × Finset (Vertex n)) ≠ x ∧
          ((y.1, insert (.inl d') x.2) : Finset (Vertex n) × Finset (Vertex n)) ≠ y := by
        intro d' hd'
        have hne' : d' ≠ d := by
          rcases hd' with rfl | rfl
          exacts [add_one_ne hn d, sub_one_ne hn d]
        have hnot : (.inl d' : Vertex n) ∉ x.2 := by rw [hwe]; simp [hne']
        have hp : IsPair G (y.1, insert (.inl d') x.2) := by
          refine ⟨hy.1, mem_joinFaces.2 ⟨insert_nonempty _ _, (if d' = d + 1 then d else d - 1),
            rowOf k, ?_⟩, fun h' => ?_, hcr.trans (subset_insert _ _)⟩
          · rw [hwe]
            refine insert_subset (mem_union_left _ ?_) (insert_subset
              (mem_union_right _ (by simp)) (singleton_subset_iff.2 (mem_union_left _ ?_)))
            · split_ifs with e
              · simp [e]
              · simp [hd'.resolve_left e]
            · split_ifs <;> simp
          · have := card_le_two_of_mem_arcFaces h'
            rw [card_insert_of_notMem hnot] at this
            omega
        have hlt : y < (y.1, insert (.inl d') x.2) :=
          lt_of_le_of_ne ⟨subset_rfl, hxy2 ▸ subset_insert _ _⟩ fun e => hnot <| by
            rw [hxy2, (Prod.ext_iff.1 e).2]
            exact mem_insert_self _ _
        refine ⟨hp, vertexSet_mem_pageTris htri hx hy hp hxy hlt hcr ?_, (hxy.trans hlt).ne',
          hlt.ne'⟩
        intro r hr'
        simpa [hwe] using hr'
      obtain ⟨hp, hm₁, n₁, n₂⟩ := mk _ (.inl rfl)
      refine (kill _ _ hp (fun e => ?_) n₁ n₂ hm₁ (mk _ (.inr rfl)).2.1).elim
      have e' : insert (Sum.inl (d + 1) : Vertex n) x.2 = insert (Sum.inl (d - 1)) x.2 :=
        (Prod.ext_iff.1 e).2
      have h' : (Sum.inl (d + 1) : Vertex n) ∈ insert (Sum.inl (d - 1)) x.2 :=
        e' ▸ mem_insert_self _ _
      rw [hwe] at h'
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, false_or] at h'
      rcases h' with h' | h'
      · exact add_one_add_one_ne hn (d - 1) (by rwa [sub_add_cancel])
      · exact add_one_ne hn d h'
    · have hxg : x.2 = gapFace g := by
        refine eq_of_subset_of_card_le (fun a ha' => (hgsub a ha').resolve_left
          fun e => hr (e ▸ ha')) ?_
        simp [gapFace, (add_one_ne hn g).symm, h.1]
      have hxe : x = (∅, gapFace g) := Prod.ext ha hxg
      rw [hxg] at hcx
      rcases mem_gapFace.1 hcx with rfl | rfl
      · refine ⟨g, false, ?_⟩
        rw [hxe, show y = ({.inl g}, gapFace g) from Prod.ext hc (hxy2 ▸ hxg)]
        exact congrArg (vertexSet G) (pair_comm _ _)
      · refine ⟨g, true, ?_⟩
        rw [hxe, show y = ({.inl (g + 1)}, gapFace g) from Prod.ext hc (hxy2 ▸ hxg)]
        rfl
  · -- the two corners of the square
    have hp₁ : IsPair G (∅, y.2) := ⟨.inl rfl, hy.2.1, hy.2.2.1, empty_subset _⟩
    have hp₂ : IsPair G (y.1, x.2) := ⟨hy.1, hx.2.1, hx.2.2.1, hcr⟩
    have n1 : y.1 ≠ ∅ := fun e => by simp [e] at h
    have n2 : x.2 ≠ y.2 := fun e => by rw [e] at h; omega
    have hlt₁ : x < (∅, y.2) := lt_of_le_of_ne ⟨ha.subset, hxy.le.2⟩
      fun e => n2 (Prod.ext_iff.1 e).2
    have hlt₂ : ((∅, y.2) : Finset (Vertex n) × Finset (Vertex n)) < y :=
      lt_of_le_of_ne ⟨empty_subset _, subset_rfl⟩ fun e => n1 (Prod.ext_iff.1 e).1.symm
    have hlt₃ : x < (y.1, x.2) := lt_of_le_of_ne ⟨hxy.le.1, subset_rfl⟩
      fun e => n1 ((Prod.ext_iff.1 e).1.symm.trans ha)
    have hlt₄ : (y.1, x.2) < y := lt_of_le_of_ne ⟨subset_rfl, hxy.le.2⟩
      fun e => n2 (Prod.ext_iff.1 e).2
    exact (kill (∅, y.2) (y.1, x.2) hp₁ (fun e => n1 (Prod.ext_iff.1 e).1.symm) hlt₁.ne' hlt₂.ne
      (pageBetween _ hp₁ hlt₁ hlt₂) (pageBetween _ hp₂ hlt₃ hlt₄)).elim
  · -- one for each other vertex of the face
    obtain ⟨v, hv⟩ := card_eq_one.1 h.2.1
    have hxy2 : x.2 = y.2 := eq_of_subset_of_card_le hxy.le.2 (by omega)
    have hvx : v ∈ x.2 := hcr (hv ▸ mem_singleton_self v)
    have h2 : (x.2.erase v).card = 2 := by rw [card_erase_of_mem hvx]; omega
    obtain ⟨w₁, w₂, hne, hw⟩ := card_eq_two.1 h2
    let zOf : Vertex n → Finset (Vertex n) × Finset (Vertex n) := fun w =>
      if ({v, w} : Finset (Vertex n)) ∈ arcFaces G then ({v, w}, y.2) else (∅, {v, w})
    have mk : ∀ w ∈ x.2.erase v, IsPair G (zOf w) ∧
        vertexSet G {x, y, zOf w} ∈ pageTris G k ∧ zOf w ≠ x ∧ zOf w ≠ y := fun w hw' => by
      obtain ⟨hwv, hwx⟩ := mem_erase.1 hw'
      have hsub : ({v, w} : Finset (Vertex n)) ⊆ x.2 :=
        insert_subset hvx (singleton_subset_iff.2 hwx)
      have hcard : ({v, w} : Finset (Vertex n)).card = 2 := card_pair hwv.symm
      simp only [zOf]
      split_ifs with hA
      · have hp := arcOrPage _ hA (hsub.trans hxy.le.2) (by omega)
        have hlt : y < ({v, w}, y.2) := lt_of_le_of_ne ⟨hv ▸ by simp, subset_rfl⟩ fun e => by
          have := congrArg (fun q => Finset.card (Prod.fst q)) e
          simp only [hcard] at this
          omega
        exact ⟨hp, vertexSet_mem_pageTris htri hx hy hp hxy hlt hsub hyk,
          (hxy.trans hlt).ne', hlt.ne'⟩
      · obtain ⟨-, t, i, hti⟩ := mem_joinFaces.1 hx.2.1
        have hp : IsPair G (∅, {v, w}) := ⟨.inl rfl,
          mem_joinFaces.2 ⟨insert_nonempty _ _, t, i, hsub.trans hti⟩, hA, empty_subset _⟩
        have hlt : ((∅, {v, w}) : Finset (Vertex n) × Finset (Vertex n)) < x :=
          lt_of_le_of_ne ⟨empty_subset _, hsub⟩ fun e => by
            have := congrArg (fun q => Finset.card (Prod.snd q)) e
            simp only [hcard] at this
            omega
        refine ⟨hp, ?_, hlt.ne, (hlt.trans hxy).ne⟩
        rw [pair_comm y, insert_comm x]
        exact vertexSet_mem_pageTris htri hp hx hy hlt hxy (hv ▸ by simp) hyk
    have h₁' : w₁ ∈ x.2.erase v := hw ▸ by simp
    have h₂' : w₂ ∈ x.2.erase v := hw ▸ by simp
    obtain ⟨hp, hm₁, n₁, n₂⟩ := mk w₁ h₁'
    refine (kill _ _ hp (fun e => ?_) n₁ n₂ hm₁ (mk w₂ h₂').2.1).elim
    have key : ({v, w₁} : Finset (Vertex n)) = {v, w₂} := by
      simp only [zOf] at e
      split_ifs at e
      · exact (Prod.ext_iff.1 e).1
      · have := (Prod.ext_iff.1 e).1
        simp at this
      · have := (Prod.ext_iff.1 e).1
        exact absurd this.symm (insert_ne_empty _ _)
      · exact (Prod.ext_iff.1 e).2
    have := key ▸ mem_insert_of_mem (b := v) (mem_singleton_self w₁)
    simp only [mem_insert, mem_singleton] at this
    exact hne (this.resolve_left (mem_erase.1 h₁').1)
  · -- the middles between a barycentre and an arc
    obtain ⟨v, w, hvw, hva⟩ := card_eq_two.1 h.2.1
    have hxy2 : x.2 = y.2 := eq_of_subset_of_card_le hxy.le.2 (by omega)
    have mk : ∀ a ∈ y.1, IsPair G ({a}, y.2) ∧ x < ({a}, y.2) ∧
        (({a}, y.2) : Finset (Vertex n) × Finset (Vertex n)) < y := fun a ha' =>
      ⟨arcOrPage _ (singleton_mem_arcFaces G a) (singleton_subset_iff.2 (hy.2.2.2 ha')) (by omega),
        lt_of_le_of_ne ⟨ha.symm ▸ empty_subset _, hxy.le.2⟩ fun e => by
          have := congrArg (fun q => Finset.card (Prod.fst q)) e
          simp only [card_singleton] at this
          omega,
        lt_of_le_of_ne ⟨singleton_subset_iff.2 ha', subset_rfl⟩ fun e => by
          have := congrArg (fun q => Finset.card (Prod.fst q)) e
          simp only [card_singleton] at this
          omega⟩
    obtain ⟨p₁, l₁, l₁'⟩ := mk v (hva ▸ by simp)
    obtain ⟨p₂, l₂, l₂'⟩ := mk w (hva ▸ by simp)
    exact (kill _ _ p₁ (fun e => hvw (singleton_injective (Prod.ext_iff.1 e).1)) l₁.ne' l₁'.ne
      (pageBetween _ p₁ l₁ l₁') (pageBetween _ p₂ l₂ l₂')).elim

/-- **The paths in a page end on the binding and at the caps of its level.** -/
theorem page_end_iff (hn : 3 ≤ n) (hR : R.IsRimOf G) {P : (exterior G).tetraComplex.Pattern}
    (hrim : ∀ e ∈ rimEdges G R, P.count e = 1)
    (hout : ∀ e ∈ (exterior G).tetraComplex.edges, (∀ u ∈ e, (vertexPair G u).1 ≠ ∅) →
      e ∉ rimEdges G R → P.count e = 0)
    (x : Finset (Fin (exterior G).numVertices) × ℤ) :
    (x ∈ P.pts ∧ ((pageTris G k).filter (x.1 ⊆ ·)).card = 1) ↔
      ∃ p ∈ R.levelPts (sheetPts P) k,
        (¬ R.IsStart p ∧ ¬ R.IsEnd p) ∧ sheetPos R P p = x := by
  constructor
  · rintro ⟨hx, h1⟩
    obtain ⟨F, hF⟩ := card_eq_one.1 h1
    obtain ⟨hFk, he⟩ := mem_filter.1 (hF.symm ▸ mem_singleton_self F)
    obtain ⟨a, b, ha, hb, hab, hcr, hxe⟩ :=
      exists_edge_pairs ((htri F).1 (mem_pageTris.1 hFk).1).1 (P.card_fst hx) he
    by_cases hempty : a.1 = ∅
    · obtain ⟨g, d, hseg⟩ := interior_filter htri hn ha hb hab hcr hempty (hxe ▸ h1)
      have hxs : x ∈ segPts P g d := mem_filter.2 ⟨hx, hxe.trans hseg⟩
      exact ⟨.inl (g, segPlace P g d x), (R.inl_mem_levelPts _ _).2
        (mem_sheetPts.2 ⟨x, d, hxs, rfl⟩), ⟨R.not_isStart_inl _, R.not_isEnd_inl _⟩,
        sheetPos_inl hxs⟩
    · have hall : ∀ u ∈ x.1, (vertexPair G u).1 ≠ ∅ := fun u hu => by
        rw [hxe, mem_vertexSet, mem_insert, mem_singleton] at hu
        rcases hu with e | e <;> rw [e]
        exacts [hempty, fun e' => hempty (subset_empty.1 (e' ▸ hab.le.1))]
      have hrimx : x.1 ∈ rimEdges G R := by
        by_contra h
        exact notMem_empty x (card_eq_zero.1 (hout x.1 (P.mem_edges x hx) hall h) ▸
          mem_filter.2 ⟨hx, rfl⟩)
      obtain ⟨s, l, h₁, h₂, hl, hse⟩ := exists_cap_of_page hn hrimx
        fun u hu => (mem_pageTris.1 hFk).2 u (he hu)
      refine ⟨.inr (s, l), (R.inr_mem_levelPts _ _).2 ⟨⟨h₁.le, h₂.le⟩, hl⟩, ⟨?_, ?_⟩,
        ((sheetPos_inr hrim hn hR (p := (s, l)) h₁.le h₂.le).2.2 x hx hse).symm⟩
      · rw [R.isStart_inr]; exact h₁.ne'
      · rw [R.isEnd_inr]; exact h₂.ne
  · rintro ⟨p, hp, ⟨hs, he⟩, rfl⟩
    rcases p with ⟨g, z⟩ | ⟨s, l⟩
    · obtain ⟨x, b, hx, hz⟩ := mem_sheetPts.1 ((R.inl_mem_levelPts _ _).1 hp)
      dsimp only at hx hz
      subst hz
      rw [sheetPos_inl hx]
      obtain ⟨hx, hxe⟩ := mem_filter.1 hx
      exact ⟨hx, hxe ▸ binding_filter htri hn g b⟩
    · obtain ⟨⟨h₁, h₂⟩, hl⟩ := (R.inr_mem_levelPts _ _).1 hp
      rw [R.isStart_inr] at hs
      rw [R.isEnd_inr] at he
      obtain ⟨m₁, m₂, -⟩ := sheetPos_inr hrim hn hR (p := (s, l)) h₁ h₂
      exact ⟨m₁, m₂ ▸ cap_page_filter htri hn hR (lt_of_le_of_ne h₁ (Ne.symm hs))
        (lt_of_le_of_ne h₂ he) hl⟩

end LowDimensionalTopology.GridJoin
