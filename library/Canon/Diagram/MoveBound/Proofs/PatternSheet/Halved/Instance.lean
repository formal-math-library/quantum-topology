/-
The pieces of a pattern on the exterior of a grid diagram with the rim of the diagram.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.PageEnds
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Pieces
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface

/-!
# The pieces of a pattern on the exterior

The slabs and pages of the exterior, the pieces of the boundary along the arcs and round the
columns, and the points of the rim and of the binding are the data from which a sheet is read.

## Main definitions

* `LowDimensionalTopology.GridJoin.sheetPieces`: the pieces.
-/

open Canon Canon.TetraComplex Finset LowDimensionalTopology.Matching

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Rim n}
  {F : Finset (Fin (exterior G).numVertices)} {k j : ZMod n}
  (htri : ∀ F, F ∈ (exterior G).tetraComplex.triangles ↔
    F ∈ (exterior G).complex.faces ∧ F.card = 3)
  (hn : 3 ≤ n)

include htri

/-- Two first members with one vertex in a triangle are equal. -/
theorem eq_of_singletons (hF : F ∈ (exterior G).tetraComplex.triangles)
    {u u' : Fin (exterior G).numVertices} (hu : u ∈ F) (hu' : u' ∈ F) {v v' : Vertex n}
    (hv : (vertexPair G u).1 = {v}) (hv' : (vertexPair G u').1 = {v'}) : v = v' := by
  obtain ⟨-, hch, -⟩ := mem_faces_exterior.1 ((htri F).1 hF).1
  rcases hch.total (Set.mem_image_of_mem _ hu) (Set.mem_image_of_mem _ hu') with h | h
  · simpa [hv, hv'] using h.1
  · exact (by simpa [hv, hv'] using h.1 : v' = v).symm

/-- The largest face of a triangle in a page has that row as its only one. -/
theorem exists_vertex_page (hF : F ∈ pageTris G k) :
    ∃ w ∈ F, (vertexPair G w).2.toRight = {rowOf k} := by
  obtain ⟨p, q, r, h, hk, rfl⟩ := exists_pageTriple htri hF
  obtain ⟨w, hw⟩ := exists_vertexPair_eq h.pair₃
  refine ⟨w, by simp [hw], hw ▸ toRight_eq_of_card_three h.pair₃.2.1 ?_ hk⟩
  have hd := h.dims
  have := card_le_three_of_page h.pair₃.2.1 hk
  simp only [pairDims, Prod.mk.injEq] at hd
  omega

/-- A triangle of a page has a vertex at a barycentre. -/
theorem exists_vertex_barycentre (hF : F ∈ pageTris G k) :
    ∃ w ∈ F, (vertexPair G w).1 = ∅ := by
  obtain ⟨p, q, r, h, hk, rfl⟩ := exists_pageTriple htri hF
  obtain ⟨w, hw⟩ := exists_vertexPair_eq h.pair₁
  refine ⟨w, by simp [hw], hw ▸ card_eq_zero.1 ?_⟩
  have hd := h.dims
  have := card_le_three_of_page h.pair₃.2.1 hk
  simp only [pairDims, Prod.mk.injEq] at hd
  omega

include hn in
/-- The tetrahedra at a triangle of a page are in the two slabs at it. -/
theorem tetSlab_of_page (hF : F ∈ pageTris G k) {s : Finset (Fin (exterior G).numVertices)}
    (hs : s ∈ (exterior G).tetraComplex.tetsAt F) : tetSlab G s = k - 1 ∨ tetSlab G s = k := by
  obtain ⟨w, hw, hwk⟩ := exists_vertex_page htri hF
  obtain ⟨hs, hFs⟩ := mem_filter.1 hs
  have h := rows_tetSlab hn hs (hFs hw)
  rw [hwk, singleton_subset_iff, mem_insert, mem_singleton, ← rowOf_add_one,
    rowOf_injective.eq_iff, rowOf_injective.eq_iff] at h
  exact h.elim (fun h => .inr h.symm) fun h => .inl (eq_sub_of_add_eq h.symm)

include hn in
/-- Outside the pages a triangle has one slab. -/
theorem tetSlab_eq_of_notMem (hF : F ∈ (exterior G).tetraComplex.triangles)
    (hk : ∀ k, F ∉ pageTris G k) {s t : Finset (Fin (exterior G).numVertices)}
    (hs : s ∈ (exterior G).tetraComplex.tetsAt F) (ht : t ∈ (exterior G).tetraComplex.tetsAt F) :
    tetSlab G s = tetSlab G t := by
  obtain ⟨hFf, h3⟩ := (htri F).1 hF
  obtain ⟨p, q, r, hp, hq, hr, h₁, h₂, hc, rfl⟩ := exists_sorted hFf h3
  obtain ⟨w, hw⟩ := exists_vertexPair_eq hr
  obtain ⟨t', i, -, hR⟩ := exists_subset_of_mem_joinFaces hr.2.1
  have htwo : r.2.toRight = {i, i + 1} := by
    refine eq_of_subset_of_card_le hR (le_trans card_le_two ?_)
    by_contra hlt
    obtain ⟨a, ha⟩ : ∃ a, r.2.toRight ⊆ {a} := by
      rcases Finset.eq_empty_or_nonempty r.2.toRight with h | ⟨x, hx⟩
      · exact ⟨0, by simp [h]⟩
      · exact ⟨x, fun y hy => mem_singleton.2 (card_le_one.1 (by omega) y hy x hx)⟩
    exact hk ((a.val : ℕ) : ZMod n) (vertexSet_mem_pageTris htri hp hq hr h₁ h₂ hc
      (by rwa [rowOf_natCast]))
  obtain ⟨hs, hFs⟩ := mem_filter.1 hs
  obtain ⟨ht, hFt⟩ := mem_filter.1 ht
  have hwF : w ∈ vertexSet G {p, q, r} := by simp [hw]
  rw [tetSlab_eq hn hs (hFs hwF) (hw ▸ htwo), tetSlab_eq hn ht (hFt hwF) (hw ▸ htwo)]

/-- Different pages have no triangle in common. -/
theorem pageTris_disjoint {k' : ZMod n} (hne : k ≠ k') (hF : F ∈ pageTris G k) :
    F ∉ pageTris G k' := fun hF' => by
  obtain ⟨w, hw, hwk⟩ := exists_vertex_page htri hF
  have h := (mem_pageTris.1 hF').2 w hw
  rw [hwk, singleton_subset_iff, mem_singleton] at h
  exact hne (rowOf_injective h)

variable (hbd : ∀ F, (exterior G).tetraComplex.IsBoundaryTriangle F ↔
  F ∈ (exterior G).tetraComplex.triangles ∧ ∀ v ∈ F, (vertexPair G v).1.Nonempty)

include hbd

/-- The triangles of the pages are inside. -/
theorem not_isBoundaryTriangle_of_page (hF : F ∈ pageTris G k) :
    ¬ (exterior G).tetraComplex.IsBoundaryTriangle F := fun h => by
  obtain ⟨w, hw, hw0⟩ := exists_vertex_barycentre htri hF
  exact ((hbd F).1 h).2 w hw |>.ne_empty hw0

include hn in
/-- The triangles of the boundary in a slab, said by the complex. -/
theorem mem_bdryTris_iff :
    F ∈ bdryTris G j ↔ (exterior G).tetraComplex.IsBoundaryTriangle F ∧
      ∀ t ∈ (exterior G).tetraComplex.tetsAt F, tetSlab G t = j := by
  constructor
  · intro hF
    obtain ⟨hFt, hall⟩ := mem_bdryTris.1 hF
    refine ⟨(hbd F).2 ⟨hFt, fun v hv => nonempty_iff_ne_empty.2 (hall v hv).1⟩, fun t ht => ?_⟩
    obtain ⟨htm, hFs⟩ := mem_filter.1 ht
    obtain ⟨p, q, r, h, rfl⟩ := exists_sphereTriple htri (mem_union_right _ hF)
    obtain ⟨w, hw⟩ := exists_vertexPair_eq h.pair₃
    obtain ⟨u, hu⟩ := exists_vertexPair_eq h.pair₁
    have hp := hu ▸ (hall u (by simp [hu])).1
    have hr := hw ▸ (hall w (by simp [hw])).2
    have hd := h.dims
    have hp' := card_pos.2 (nonempty_iff_ne_empty.2 hp)
    simp only [pairDims, Prod.mk.injEq] at hd
    have h4 : r.2.card = 4 := by omega
    have hwF : w ∈ vertexSet G {p, q, r} := by simp [hw]
    have hwR : (vertexPair G w).2.toRight = {rowOf j, rowOf j + 1} := by
      rw [hw]
      exact toRight_eq_of_card_four h.pair₃.2.1 h4 hr
    rw [tetSlab_eq hn htm (hFs hwF) hwR, natCast_rowOf]
  · rintro ⟨hb, ht⟩
    obtain ⟨hFt, ha⟩ := (hbd F).1 hb
    obtain ⟨s, hs⟩ := tetsAt_nonempty hFt
    refine mem_bdryTris.2 ⟨hFt, fun v hv => ⟨(ha v hv).ne_empty, ?_⟩⟩
    rw [← ht s hs]
    exact rows_tetSlab hn (mem_filter.1 hs).1 ((mem_filter.1 hs).2 hv)

variable (hR : R.IsRimOf G) {P : (exterior G).tetraComplex.Pattern}
  (hrim : ∀ e ∈ rimEdges G R, P.count e = 1)
  (hout : ∀ e ∈ (exterior G).tetraComplex.edges, (∀ u ∈ e, (vertexPair G u).1 ≠ ∅) →
    e ∉ rimEdges G R → P.count e = 0)

include hn hR hrim hout

omit hbd in
/-- The ends of the piece along the arc at a start. -/
theorem isEnd_arc_start (s : Fin n) (x : Finset (Fin (exterior G).numVertices) × ℤ) :
    (piecePart P htri hn (.inr (rowOf (R.lo s : ZMod n))) (R.lo s : ZMod n)).IsEnd x ↔
      x = sheetPos R P (R.startPt s) ∨ x = sheetPos R P (R.startPt (R.loMate s)) := by
  have good : ∀ t, (R.lo t : ZMod n) = R.lo s →
      Touches R (t, R.lo t) (.inr (rowOf (R.lo s : ZMod n))) (R.lo s : ZMod n) := fun t ht => by
    simp [Touches, ht]
  have range : ∀ t, R.lo t ≤ R.lo t ∧ R.lo t ≤ R.hi t := fun t => ⟨le_rfl, (R.lo_lt_hi t).le⟩
  rw [isEnd_piecePart_iff htri hn hR hrim hout]
  constructor
  · rintro ⟨⟨t, l⟩, -, ht, rfl⟩
    unfold Touches at ht
    dsimp only at ht
    split_ifs at ht with e₁ e₂
    · subst e₁
      rcases R.eq_or_eq_of_lo s t ht.2.symm with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · subst e₂
      exact absurd (rowOf_injective (Sum.inr.inj (ht.1.resolve_left (by simp)))) (R.lo_ne_hi s t)
    · simp at ht
  · rintro (rfl | rfl)
    exacts [⟨(s, R.lo s), range s, good s rfl, rfl⟩,
      ⟨(_, R.lo _), range (R.loMate s), good _ (R.lo_loMate s), rfl⟩]

omit hbd in
/-- The ends of the piece along the arc at a stop. -/
theorem isEnd_arc_stop (s : Fin n) (x : Finset (Fin (exterior G).numVertices) × ℤ) :
    (piecePart P htri hn (.inr (rowOf (R.hi s : ZMod n))) ((R.hi s : ZMod n) - 1)).IsEnd x ↔
      x = sheetPos R P (R.endPt s) ∨ x = sheetPos R P (R.endPt (R.hiMate s)) := by
  have good : ∀ t, (R.hi t : ZMod n) = R.hi s →
      Touches R (t, R.hi t) (.inr (rowOf (R.hi s : ZMod n))) ((R.hi s : ZMod n) - 1) :=
    fun t ht => by simp [Touches, (R.lo_lt_hi t).ne', ht]
  have range : ∀ t, R.lo t ≤ R.hi t ∧ R.hi t ≤ R.hi t := fun t => ⟨(R.lo_lt_hi t).le, le_rfl⟩
  rw [isEnd_piecePart_iff htri hn hR hrim hout]
  constructor
  · rintro ⟨⟨t, l⟩, -, ht, rfl⟩
    unfold Touches at ht
    dsimp only at ht
    split_ifs at ht with e₁ e₂
    · subst e₁
      exact absurd (rowOf_injective (Sum.inr.inj (ht.1.resolve_left (by simp)))).symm
        (R.lo_ne_hi t s)
    · subst e₂
      rcases R.eq_or_eq_of_hi s t (sub_left_inj.1 ht.2).symm with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · simp at ht
  · rintro (rfl | rfl)
    exacts [⟨(s, R.hi s), range s, good s rfl, rfl⟩,
      ⟨(_, R.hi _), range (R.hiMate s), good _ (R.hi_hiMate s), rfl⟩]

omit hbd in
/-- The ends of the piece round a column after a level. -/
theorem isEnd_side (s : Fin n) {l : ℤ} (h₁ : R.lo s ≤ l) (h₂ : l < R.hi s)
    (x : Finset (Fin (exterior G).numVertices) × ℤ) :
    (piecePart P htri hn (.inl s) (l : ZMod n)).IsEnd x ↔
      x = sheetPos R P (.inr (s, l)) ∨ x = sheetPos R P (.inr (s, l + 1)) := by
  rw [isEnd_piecePart_iff htri hn hR hrim hout]
  constructor
  · rintro ⟨⟨t, m⟩, hm, ht, rfl⟩
    dsimp only at hm
    unfold Touches at ht
    dsimp only at ht
    split_ifs at ht with e₁ e₂
    · obtain rfl : s = t := by simpa using ht.1
      exact .inl (by rw [← eq_of_intCast_eq hR ⟨h₁, h₂.le⟩ hm ht.2])
    · obtain rfl : s = t := by simpa using ht.1
      refine .inr ?_
      rw [← eq_of_intCast_eq (a := l + 1) hR ⟨by omega, by omega⟩ hm
        (by rw [Int.cast_add, Int.cast_one, ht.2, sub_add_cancel])]
    · obtain ⟨hst, hj⟩ := ht
      obtain rfl : s = t := by simpa using hst
      rcases hj with hj | hj
      · exact .inl (by rw [← eq_of_intCast_eq hR ⟨h₁, h₂.le⟩ hm hj])
      · refine .inr ?_
        rw [← eq_of_intCast_eq (a := l + 1) hR ⟨by omega, by omega⟩ hm
          (by rw [Int.cast_add, Int.cast_one, hj, sub_add_cancel])]
  · rintro (rfl | rfl)
    · refine ⟨(s, l), ⟨h₁, h₂.le⟩, ?_, rfl⟩
      unfold Touches
      dsimp only
      split_ifs with e₁ e₂
      · exact ⟨.inl rfl, by simp⟩
      · exact absurd e₂ h₂.ne
      · exact ⟨rfl, .inl rfl⟩
    · refine ⟨(s, l + 1), ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_, rfl⟩
      unfold Touches
      dsimp only
      split_ifs with e₁ e₂
      · omega
      · exact ⟨.inl rfl, by simp⟩
      · exact ⟨rfl, .inr (by simp)⟩

open Classical in
/-- **The pieces of the exterior.** -/
noncomputable def sheetPieces : SheetPieces P R where
  slab := tetSlab G
  page := pageTris G
  slab_of_page _ _ hF _ hs := tetSlab_of_page htri hn hF hs
  slab_eq _ hF hk _ hs _ ht := tetSlab_eq_of_notMem htri hn hF hk hs ht
  sphere_two j x hx F hF G' hG H hH hF' hG' hH' := by
    have key : ∀ T ∈ (exterior G).tetraComplex.trianglesAt x.1,
        (T ∈ pageTris G j ∨ T ∈ pageTris G (j + 1) ∨
          (exterior G).tetraComplex.IsBoundaryTriangle T ∧
            ∀ t ∈ (exterior G).tetraComplex.tetsAt T, tetSlab G t = j) →
        T ∈ (sphereTris G j).filter (x.1 ⊆ ·) := fun T hT h => by
      refine mem_filter.2 ⟨?_, (mem_filter.1 hT).2⟩
      simp only [sphereTris, mem_union]
      rcases h with h | h | h
      exacts [.inl (.inl h), .inl (.inr h), .inr ((mem_bdryTris_iff htri hn hbd).2 h)]
    by_contra hne
    rw [not_or, not_or] at hne
    have h3 := (card_le_card (show ({F, G', H} : Finset _) ⊆ (sphereTris G j).filter (x.1 ⊆ ·) by
      simp [insert_subset_iff, key F hF hF', key G' hG hG', key H hH hH'])).trans
        (card_sphereTris_le htri hn j (P.card_fst hx))
    rw [card_insert_of_notMem (by simp [hne.1, hne.2.1]), card_pair hne.2.2] at h3
    omega
  pts := sheetPts P
  pos := sheetPos R P
  pos_injOn := sheetPos_injOn hrim hn hR
  page_card k x hx := (card_le_card (filter_subset_filter _
    (subset_union_left.trans subset_union_left))).trans
      (card_sphereTris_le htri hn k (P.card_fst hx))
  page_subset _ := filter_subset _ _
  page_end k x := page_end_iff htri hn hR hrim hout x
  page_not_boundary _ _ hF := not_isBoundaryTriangle_of_page htri hbd hF
  page_disjoint _ _ hne _ hF := pageTris_disjoint htri hne hF
  arc k := if ∃ s, (R.lo s : ZMod n) = k then piecePart P htri hn (.inr (rowOf k)) k
    else piecePart P htri hn (.inr (rowOf k)) (k - 1)
  arc_start s F hF := by
    rw [if_pos ⟨s, rfl⟩] at hF
    exact (mem_bdryTris_iff htri hn hbd).1 ((mem_piecePart htri hn).1 hF).1
  arc_stop s F hF := by
    rw [if_neg fun ⟨t, ht⟩ => R.lo_ne_hi t s ht] at hF
    exact (mem_bdryTris_iff htri hn hbd).1 ((mem_piecePart htri hn).1 hF).1
  arc_start_end s x := by
    rw [if_pos ⟨s, rfl⟩]
    exact isEnd_arc_start htri hn hR hrim hout s x
  arc_stop_end s x := by
    rw [if_neg fun ⟨t, ht⟩ => R.lo_ne_hi t s ht]
    exact isEnd_arc_stop htri hn hR hrim hout s x
  arc_disjoint k k' hne F hF hF' := by
    have key : ∀ i, F ∈ (if ∃ s, (R.lo s : ZMod n) = i then piecePart P htri hn (.inr (rowOf i)) i
        else piecePart P htri hn (.inr (rowOf i)) (i - 1)).tris →
        F ∈ (exterior G).tetraComplex.triangles ∧
          ∃ u ∈ F, (vertexPair G u).1 = {.inr (rowOf i)} := fun i h => by
      split at h <;>
        exact ⟨(mem_bdryTris.1 ((mem_piecePart htri hn).1 h).1).1,
          ((mem_piecePart htri hn).1 h).2⟩
    obtain ⟨hFt, u, hu, hv⟩ := key k hF
    obtain ⟨-, u', hu', hv'⟩ := key k' hF'
    exact hne (rowOf_injective (Sum.inr.inj (eq_of_singletons htri hFt hu hu' hv hv')))
  side s l := piecePart P htri hn (.inl s) (l : ZMod n)
  side_slab _ _ _ _ F hF := (mem_bdryTris_iff htri hn hbd).1 ((mem_piecePart htri hn).1 hF).1
  side_end s l h₁ h₂ x := isEnd_side htri hn hR hrim hout s h₁ h₂ x
  side_arc_disjoint s l _ _ k F hF hF' := by
    obtain ⟨hFb, u, hu, hv⟩ := (mem_piecePart htri hn).1 hF
    obtain ⟨u', hu', hv'⟩ : ∃ u ∈ F, (vertexPair G u).1 = {.inr (rowOf k)} := by
      split at hF' <;> exact ((mem_piecePart htri hn).1 hF').2
    exact Sum.inl_ne_inr (eq_of_singletons htri (mem_bdryTris.1 hFb).1 hu hu' hv hv')

end LowDimensionalTopology.GridJoin
