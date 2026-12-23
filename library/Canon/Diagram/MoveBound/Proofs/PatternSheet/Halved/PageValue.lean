/-
The values of a chain in a page, read at its edges.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.PageEnds
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.PageFan
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.Pos

/-!
# The values of a chain in a page

A half of a gap of the binding and the edge of a cap each lie in one triangle of their page.  The
inner points of a level are the points on these edges.  A chain in a page with two of these points
as its boundary so has one value at each point of the page, and its boundary on these edges.

## Main definitions

* `LowDimensionalTopology.GridJoin.capEdge`: the edge of a cap in the page of a row.
* `LowDimensionalTopology.GridJoin.pageValue`: the value of a chain at a point of a page.

## Main results

* `LowDimensionalTopology.GridJoin.pageEnd_cases`: the inner points of a level.
* `LowDimensionalTopology.GridJoin.chain_eq_pageValue`, `pageValue_eq_boundary`.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern LowDimensionalTopology.Matching Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Rim n}
  {x y : Finset (Vertex n) × Finset (Vertex n)} {k : ZMod n} {r : Fin n}

variable (G R) in
/-- The edge of a cap at a column in the page of a row. -/
noncomputable def capEdge (r s : Fin n) : Finset (Fin (exterior G).numVertices) :=
  vertexSet G {({.inl s}, {.inl s, .inr r}), ({.inl s}, pageFace r (sideGap G R s))}

/-- An interior level of a column gives its cap. -/
theorem rim_eq_cap {s : Fin n} {l : ℤ} (h₁ : R.lo s < l) (h₂ : l < R.hi s)
    (hr : rowOf (l : ZMod n) = r) :
    rimFst R (s, l) = ({.inl s}, {.inl s, .inr r}) ∧
      rimSnd G R (s, l) = ({.inl s}, pageFace r (sideGap G R s)) := by
  have h : rimFst R (s, l) = ({.inl s}, {.inl s, .inr r}) := by
    simp [rimFst, h₁.ne', h₂.ne, hr]
  refine ⟨h, Prod.ext (by simp [rimSnd, h]) ?_⟩
  have hs := mem_gapFace_sideGap G R s
  ext v
  simp only [rimSnd, h, pageFace, mem_union, mem_insert, mem_singleton]
  refine ⟨fun hv => ?_, fun hv => hv.elim (fun e => .inr (.inr e)) .inl⟩
  rcases hv with hv | rfl | rfl
  exacts [.inr hv, .inr hs, .inl rfl]

/-- An inner point of a level is on a half of a gap of the binding or at a cap. -/
theorem pageEnd_cases (hn : 3 ≤ n) (hR : R.IsRimOf G) {P : (exterior G).tetraComplex.Pattern}
    (hrim : ∀ e ∈ rimEdges G R, P.count e = 1) {p : Point n}
    (hp : p ∈ R.levelPts (sheetPts P) k) (hi : ¬ R.IsStart p ∧ ¬ R.IsEnd p) :
    sheetPos R P p ∈ P.pts ∧
      ((∃ g b x, x ∈ segPts P g b ∧ p = .inl (g, segPlace P g b x) ∧ sheetPos R P p = x) ∨
        ∃ s l, p = .inr (s, l) ∧ R.lo s < l ∧ l < R.hi s ∧ (l : ZMod n) = k ∧
          (sheetPos R P p).1 = capEdge G R (rowOf k) s ∧
          capEdge G R (rowOf k) s ∈ rimEdges G R) := by
  rcases p with p | ⟨s, l⟩
  · rw [R.inl_mem_levelPts] at hp
    obtain ⟨g, z⟩ := p
    obtain ⟨x, b, hx, hz⟩ := mem_sheetPts.1 hp
    dsimp only at hx hz
    subst hz
    rw [sheetPos_inl hx]
    exact ⟨(mem_filter.1 hx).1, .inl ⟨g, b, x, hx, rfl, rfl⟩⟩
  · obtain ⟨⟨h₁, h₂⟩, hk⟩ := (R.inr_mem_levelPts _ k).1 hp
    have hlo : R.lo s < l := lt_of_le_of_ne h₁ fun e => hi.1 ⟨s, by subst e; rfl⟩
    have hhi : l < R.hi s := lt_of_le_of_ne h₂ fun e => hi.2 ⟨s, by subst e; rfl⟩
    obtain ⟨ha, hb, -⟩ := sheetPos_inr hrim hn hR (p := (s, l)) h₁ h₂
    obtain ⟨e₁, e₂⟩ := rim_eq_cap (G := G) hlo hhi (congrArg rowOf hk)
    have he : vertexSet G {rimFst R (s, l), rimSnd G R (s, l)} = capEdge G R (rowOf k) s := by
      rw [e₁, e₂]
      rfl
    exact ⟨ha, .inr ⟨s, l, rfl, hlo, hhi, hk, hb.trans he, he ▸ rimEdge_mem hn hR h₁ h₂⟩⟩

section Triangles

variable (htri : ∀ F, F ∈ (exterior G).tetraComplex.triangles ↔
  F ∈ (exterior G).complex.faces ∧ F.card = 3)

include htri

/-- The edge of a cap lies in one triangle of its page. -/
theorem card_pageTris_cap_le (hn : 3 ≤ n) {s : Fin n} {g : Fin n}
    (hx : IsPair G ({.inl s}, {.inl s, .inr (rowOf k)}))
    (hy : IsPair G ({.inl s}, pageFace (rowOf k) g)) :
    ((pageTris G k).filter (vertexSet G {({.inl s}, {.inl s, .inr (rowOf k)}),
      ({.inl s}, pageFace (rowOf k) g)} ⊆ ·)).card ≤ 1 := by
  refine (card_le_card (t := {vertexSet G {({.inl s}, {.inl s, .inr (rowOf k)}),
    ({.inl s}, pageFace (rowOf k) g), (∅, {.inl s, .inr (rowOf k)})}}) fun F hF => ?_).trans
    (card_singleton _).le
  obtain ⟨hF, he⟩ := mem_filter.1 hF
  obtain ⟨p, q, t, ht, hk, rfl⟩ := exists_pageTriple htri hF
  have hsub := (vertexSet_subset_iff (G := G) (by simp [hx, hy])).1 he
  suffices h : ({p, q, t} : Finset (Finset (Vertex n) × Finset (Vertex n))) =
      {({.inl s}, {.inl s, .inr (rowOf k)}), ({.inl s}, pageFace (rowOf k) g),
        (∅, {.inl s, .inr (rowOf k)})} by rw [mem_singleton, h]
  have hd := ht.dims
  have h3 := card_le_three_of_page ht.pair₃.2.1 hk
  simp only [pairDims, Prod.mk.injEq] at hd
  simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at hsub
  have dx : ∀ {u}, (({.inl s} : Finset (Vertex n)),
      ({.inl s, .inr (rowOf k)} : Finset (Vertex n))) = u →
      u.1.card = 1 ∧ u.2.card = 2 := by
    rintro u rfl; exact ⟨card_singleton _, card_pair (by simp)⟩
  have dy : ∀ {u}, (({.inl s} : Finset (Vertex n)), pageFace (rowOf k) g) = u →
      u.1.card = 1 ∧ u.2.card = 3 := by
    rintro u rfl; exact ⟨card_singleton _, card_pageFace hn _ _⟩
  obtain ⟨h₁ | h₁ | h₁, h₂ | h₂ | h₂⟩ := hsub <;>
    (have d₁ := dx h₁; have d₂ := dy h₂)
  case inr.inl.inr.inr =>
    rw [h₁, h₂, show p = ((∅ : Finset (Vertex n)), q.2) from Prod.ext (card_eq_zero.1 (by omega))
      (eq_of_subset_of_card_le ht.lt₁.le.2 (show q.2.card ≤ p.2.card by omega)),
      ← show ({.inl s, .inr (rowOf k)} : Finset (Vertex n)) = q.2 from congrArg Prod.snd h₁]
    ext u
    simp only [mem_insert, mem_singleton]
    exact ⟨fun h => by rcases h with h | h | h <;> simp [h],
      fun h => by rcases h with h | h | h <;> simp [h]⟩
  all_goals omega

end Triangles

section Chain

variable {P : (exterior G).tetraComplex.Pattern}
  {c : Finset (Fin (exterior G).numVertices) → Finset (Fin (exterior G).numVertices) × ℤ → ZMod 2}

variable (G) in
open Classical in
/-- The value of a chain at a point of a page. -/
noncomputable def pageValue (k : ZMod n)
    (c : Finset (Fin (exterior G).numVertices) →
      Finset (Fin (exterior G).numVertices) × ℤ → ZMod 2)
    (x : Finset (Fin (exterior G).numVertices) × ℤ) : ZMod 2 :=
  if ∃ F ∈ pageTris G k, x.1 ⊆ F ∧ c F x = 1 then 1 else 0

/-- The boundary of a chain in a page counts its triangles at a point. -/
theorem boundary_eq_sum_page (hcs : ∀ F, F ∉ pageTris G k → ∀ x, c F x = 0)
    (x : Finset (Fin (exterior G).numVertices) × ℤ) :
    boundary (K := (exterior G).tetraComplex) c x =
      ∑ F ∈ (pageTris G k).filter (x.1 ⊆ ·), c F x := by
  show ∑ F ∈ (exterior G).tetraComplex.trianglesAt x.1, c F x = _
  refine (sum_subset (fun F hF => ?_) fun F hF hF' => hcs F (fun h => hF' ?_) x).symm
  · obtain ⟨hF, hxF⟩ := mem_filter.1 hF
    exact mem_filter.2 ⟨(mem_pageTris.1 hF).1, hxF⟩
  · exact mem_filter.2 ⟨h, (mem_filter.1 hF).2⟩

variable (htri : ∀ F, F ∈ (exterior G).tetraComplex.triangles ↔
  F ∈ (exterior G).complex.faces ∧ F.card = 3)

include htri

/-- A chain in a page whose boundary is on edges in one triangle has one value at each point. -/
theorem chain_eq_pageValue (hn : 3 ≤ n) (hcs : ∀ F, F ∉ pageTris G k → ∀ x, c F x = 0)
    (hend : ∀ x ∈ P.pts, boundary (K := (exterior G).tetraComplex) c x ≠ 0 →
      ((pageTris G k).filter (x.1 ⊆ ·)).card ≤ 1)
    {F : Finset (Fin (exterior G).numVertices)} (hF : F ∈ pageTris G k)
    {x : Finset (Fin (exterior G).numVertices) × ℤ} (hx : x ∈ P.pts) (hxF : x.1 ⊆ F) :
    c F x = pageValue G k c x := by
  classical
  unfold pageValue
  split_ifs with h
  · obtain ⟨F', hF', hxF', h1⟩ := h
    by_cases e : F = F'
    · rw [e, h1]
    have hm : ∀ {H}, H ∈ pageTris G k → x.1 ⊆ H → H ∈ (pageTris G k).filter (x.1 ⊆ ·) :=
      fun h₁ h₂ => mem_filter.2 ⟨h₁, h₂⟩
    have h0 : boundary (K := (exterior G).tetraComplex) c x = 0 := by_contra fun h0 =>
      e (card_le_one.1 (hend x hx h0) F (hm hF hxF) F' (hm hF' hxF'))
    obtain ⟨_, -, -, h2⟩ := (exterior G).tetraComplex.mem_edges.1 (P.mem_edges x hx)
    have hle : ((pageTris G k).filter (x.1 ⊆ ·)).card ≤ 2 :=
      (card_le_card (filter_subset_filter _
        (subset_union_left.trans subset_union_left))).trans (card_sphereTris_le htri hn k h2)
    have heq : (pageTris G k).filter (x.1 ⊆ ·) = {F, F'} := (eq_of_subset_of_card_le
      (insert_subset (hm hF hxF) (singleton_subset_iff.2 (hm hF' hxF')))
      (hle.trans (card_pair e).ge)).symm
    rw [boundary_eq_sum_page hcs, heq, sum_pair e, h1] at h0
    exact CharTwo.add_eq_zero.1 h0
  · push Not at h
    have : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
    exact this _ (h F hF hxF)

omit htri in
/-- On an edge in one triangle the value is the boundary. -/
theorem pageValue_eq_boundary (hcs : ∀ F, F ∉ pageTris G k → ∀ x, c F x = 0)
    {x : Finset (Fin (exterior G).numVertices) × ℤ}
    (h1 : ((pageTris G k).filter (x.1 ⊆ ·)).card ≤ 1) :
    pageValue G k c x = boundary (K := (exterior G).tetraComplex) c x := by
  classical
  rw [boundary_eq_sum_page hcs]
  have two : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  rcases eq_empty_or_nonempty ((pageTris G k).filter (x.1 ⊆ ·)) with h | ⟨F, hF⟩
  · rw [h, sum_empty, pageValue, if_neg]
    rintro ⟨F, hF, hxF, -⟩
    exact (h ▸ (mem_filter.2 ⟨hF, hxF⟩ : F ∈ (pageTris G k).filter (x.1 ⊆ ·)) :
      F ∈ (∅ : Finset _)) |> notMem_empty F
  · have he : (pageTris G k).filter (x.1 ⊆ ·) = {F} :=
      eq_singleton_iff_unique_mem.2 ⟨hF, fun H hH => card_le_one.1 h1 H hH F hF⟩
    rw [he, sum_singleton]
    unfold pageValue
    split_ifs with h
    · obtain ⟨H, hH, hxH, h'⟩ := h
      rw [← card_le_one.1 h1 H (mem_filter.2 ⟨hH, hxH⟩) F hF, h']
    · push Not at h
      exact (two _ (h F (mem_filter.1 hF).1 (mem_filter.1 hF).2)).symm

end Chain

end LowDimensionalTopology.GridJoin
