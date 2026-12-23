/-
The points of a sheet read from a pattern on the exterior of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.Vertices
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Rim
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Basic

/-!
# The points of the binding and of the rim

A gap of the binding is two edges of the exterior, and the points of a pattern on them, read along
the binding, are the interior points of the sheet in that gap.  A point of the rim at a level
strictly between start and stop is the one point on its cap edge; at a start or stop it is the one
point on the edge of the standard rim between the piece round the column and that round the arc.

## Main definitions

* `LowDimensionalTopology.GridJoin.segFst`, `segSnd`: the two halves of a gap of the binding.
* `LowDimensionalTopology.GridJoin.rimFst`, `rimSnd`: the edge of a point of the rim.
* `LowDimensionalTopology.GridJoin.sheetPts`, `sheetPos`: the interior points and the places of all points.
-/

open Canon Canon.TetraComplex Finset LowDimensionalTopology.Matching

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Rim n}
  {s r j g : Fin n} {x y x' y' : Finset (Vertex n) × Finset (Vertex n)}

/-- A face with both columns of a gap is no face of an arc. -/
theorem notMem_arcFaces_gap (hn : 3 ≤ n) (G : Grid.Diagram n) {σ : Finset (Vertex n)}
    (h : gapFace g ⊆ σ) : σ ∉ arcFaces G := fun hσ => by
  obtain ⟨-, t, u, -, ht⟩ := mem_arcFaces.1 hσ
  have h₁ : g = t := by simpa using ht (h (mem_gapFace.2 (.inl rfl)))
  have h₂ : g + 1 = t := by simpa using ht (h (mem_gapFace.2 (.inr rfl)))
  exact add_one_ne hn g (h₂.trans h₁.symm)

/-- A face with both rows of a slab is no face of an arc. -/
theorem notMem_arcFaces_slab (hn : 3 ≤ n) (G : Grid.Diagram n) {σ : Finset (Vertex n)}
    (h : slabFace j ⊆ σ) : σ ∉ arcFaces G := fun hσ => by
  obtain ⟨-, t, u, -, ht⟩ := mem_arcFaces.1 hσ
  have h₁ : j = u := by simpa using ht (h (mem_slabFace.2 (.inl rfl)))
  have h₂ : j + 1 = u := by simpa using ht (h (mem_slabFace.2 (.inr rfl)))
  exact add_one_ne hn j (h₂.trans h₁.symm)

/-- A column is in the gap on its right. -/
theorem mem_gapFace_sideGap (G : Grid.Diagram n) (R : Rim n) (s : Fin n) :
    (.inl s : Vertex n) ∈ gapFace (sideGap G R s) := by
  unfold sideGap
  split_ifs <;> simp

omit [NeZero n] in
/-- Levels of one column with one residue are equal. -/
theorem eq_of_intCast_eq (hR : R.IsRimOf G) {a b : ℤ} (ha : R.lo s ≤ a ∧ a ≤ R.hi s)
    (hb : R.lo s ≤ b ∧ b ≤ R.hi s) (h : (a : ZMod n) = b) : a = b := by
  have hlt := hR.hi_lt s
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).1 h
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- The start and the stop of a column are at the rows of its decorations. -/
theorem rowOf_lo_hi (hR : R.IsRimOf G) (s : Fin n) :
    (rowOf (R.lo s : ZMod n) = G.O s ∧ rowOf (R.hi s : ZMod n) = G.X s) ∨
      (rowOf (R.lo s : ZMod n) = G.X s ∧ rowOf (R.hi s : ZMod n) = G.O s) :=
  (hR.rows s).imp (fun h => ⟨by rw [h.1, rowOf_natCast], by rw [h.2, rowOf_natCast]⟩)
    fun h => ⟨by rw [h.1, rowOf_natCast], by rw [h.2, rowOf_natCast]⟩

/-- Only the rows of start and stop are joined to a column by arcs. -/
theorem mem_arcFaces_pair_iff (hR : R.IsRimOf G) :
    ({.inl s, .inr r} : Finset (Vertex n)) ∈ arcFaces G ↔
      r = rowOf (R.lo s : ZMod n) ∨ r = rowOf (R.hi s : ZMod n) := by
  have hiff : ({.inl s, .inr r} : Finset (Vertex n)) ∈ arcFaces G ↔ r = G.O s ∨ r = G.X s := by
    refine ⟨fun h => ?_, fun h => mem_arcFaces.2 ⟨insert_nonempty _ _, s, r, h, subset_rfl⟩⟩
    obtain ⟨-, t, u, hu, ht⟩ := mem_arcFaces.1 h
    have h₁ : s = t := by simpa using ht (mem_insert_self _ _)
    have h₂ : r = u := by simpa using ht (mem_insert_of_mem (mem_singleton_self _))
    exact h₁ ▸ h₂ ▸ hu
  rcases rowOf_lo_hi hR s with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [hiff, e₁, e₂]
  exact or_comm

/-- Every pair is that of a vertex of the exterior. -/
theorem exists_vertexPair_eq (h : IsPair G x) :
    ∃ v : Fin (exterior G).numVertices, vertexPair G v = x :=
  exists_halvedPair_eq h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The first end of a half of a gap of the binding, going up. -/
def segFst (g : Fin n) (b : Bool) : Finset (Vertex n) × Finset (Vertex n) :=
  cond b (∅, gapFace g) ({.inl g}, gapFace g)

/-- The second end of a half of a gap of the binding, going up. -/
def segSnd (g : Fin n) (b : Bool) : Finset (Vertex n) × Finset (Vertex n) :=
  cond b ({.inl (g + 1)}, gapFace g) (∅, gapFace g)

/-- The middle of a gap is a vertex. -/
theorem isPair_gap (hn : 3 ≤ n) (G : Grid.Diagram n) (g : Fin n) :
    IsPair G (∅, gapFace g) :=
  ⟨.inl rfl, mem_joinFaces.2 ⟨⟨.inl g, by simp⟩, g, 0, subset_union_left⟩,
    notMem_arcFaces_gap hn G subset_rfl, empty_subset _⟩

/-- A column is a vertex on the binding. -/
theorem isPair_gap_column (hn : 3 ≤ n) (G : Grid.Diagram n) {c : Fin n}
    (hc : c = g ∨ c = g + 1) : IsPair G ({.inl c}, gapFace g) :=
  ⟨.inr (singleton_mem_arcFaces G _), (isPair_gap hn G g).2.1, (isPair_gap hn G g).2.2.1,
    singleton_subset_iff.2 (by rcases hc with rfl | rfl <;> simp)⟩

/-- The halves of the binding are edges. -/
theorem isPair_seg (hn : 3 ≤ n) (G : Grid.Diagram n) (g : Fin n) (b : Bool) :
    IsPair G (segFst g b) ∧ IsPair G (segSnd g b) ∧ segFst g b ≠ segSnd g b := by
  cases b
  · exact ⟨isPair_gap_column hn G (.inl rfl), isPair_gap hn G g, by simp [segFst, segSnd]⟩
  · exact ⟨isPair_gap hn G g, isPair_gap_column hn G (.inr rfl), by simp [segFst, segSnd]⟩

/-- The halves of the binding are different edges. -/
theorem seg_inj (hn : 3 ≤ n) {g g' : Fin n} {b b' : Bool}
    (e : vertexSet G {segFst g b, segSnd g b} = vertexSet G {segFst g' b', segSnd g' b'}) :
    g = g' ∧ b = b' := by
  obtain ⟨c₁, c₂, -⟩ := isPair_seg hn G g b
  obtain ⟨d₁, d₂, -⟩ := isPair_seg hn G g' b'
  have hS : ({segFst g b, segSnd g b} : Finset _) = {segFst g' b', segSnd g' b'} := by
    rw [← image_vertexSet (G := G) (S := {segFst g b, segSnd g b}) (by simp [c₁, c₂]), e,
      image_vertexSet (by simp [d₁, d₂])]
  have hmid : ((∅ : Finset (Vertex n)), gapFace g) ∈
      ({segFst g' b', segSnd g' b'} : Finset _) := hS ▸ by cases b <;> simp [segFst, segSnd]
  have hgap : gapFace g = gapFace g' := by
    cases b' <;> simpa [segFst, segSnd, Prod.ext_iff] using hmid
  obtain rfl : g = g' := eq_of_pair_eq hn (by ext c; simpa using Finset.ext_iff.1 hgap (.inl c))
  refine ⟨rfl, ?_⟩
  have hcol : ((({.inl (cond b (g + 1) g)} : Finset (Vertex n))), gapFace g) ∈
      ({segFst g b', segSnd g b'} : Finset _) := hS ▸ by cases b <;> simp [segFst, segSnd]
  have hne := add_one_ne hn g
  cases b <;> cases b' <;> simp [segFst, segSnd, Prod.ext_iff, hne, hne.symm] at hcol ⊢

variable (R) in
/-- The end on the longitude of the edge of a point of the rim. -/
def rimFst (p : Fin n × ℤ) : Finset (Vertex n) × Finset (Vertex n) :=
  if p.2 = R.lo p.1 then
    ({.inl p.1, .inr (rowOf (p.2 : ZMod n))},
      insert (.inl p.1) (slabFace (rowOf (p.2 : ZMod n))))
  else if p.2 = R.hi p.1 then
    ({.inl p.1, .inr (rowOf (p.2 : ZMod n))},
      insert (.inl p.1) (slabFace (rowOf ((p.2 - 1 : ℤ) : ZMod n))))
  else ({.inl p.1}, {.inl p.1, .inr (rowOf (p.2 : ZMod n))})

variable (G R) in
/-- The end at the right of the edge of a point of the rim. -/
def rimSnd (p : Fin n × ℤ) : Finset (Vertex n) × Finset (Vertex n) :=
  ((rimFst R p).1, gapFace (sideGap G R p.1) ∪ (rimFst R p).2)

/-- The level before a stop gives the slab at it. -/
theorem rowOf_hi_mem (l : ℤ) :
    (.inr (rowOf (l : ZMod n)) : Vertex n) ∈ slabFace (rowOf ((l - 1 : ℤ) : ZMod n)) := by
  refine mem_slabFace.2 (.inr (congrArg Sum.inr ?_))
  rw [← rowOf_add_one, Int.cast_sub, Int.cast_one, sub_add_cancel]

/-- The edges of the points of the rim. -/
theorem isPair_rim (hn : 3 ≤ n) (hR : R.IsRimOf G) {p : Fin n × ℤ} (h₁ : R.lo p.1 ≤ p.2)
    (h₂ : p.2 ≤ R.hi p.1) :
    IsPair G (rimFst R p) ∧ IsPair G (rimSnd G R p) ∧ rimFst R p < rimSnd G R p := by
  obtain ⟨s, l⟩ := p
  have hlt : R.lo s < R.hi s := R.lo_lt_hi s
  have key : ∀ (a : Finset (Vertex n)) (u : Finset (Vertex n)) (k : Fin n), a ∈ arcFaces G →
      a ⊆ u → u ∉ arcFaces G → u ⊆ insert (.inl s) (slabFace k) →
      IsPair G (a, u) ∧ IsPair G (a, gapFace (sideGap G R s) ∪ u) ∧
        ((a, u) : Finset (Vertex n) × Finset (Vertex n)) < (a, gapFace (sideGap G R s) ∪ u) := by
    intro a u k ha hau hu huk
    have hne : u.Nonempty := (mem_arcFaces.1 ha).1.mono hau
    have hsub : u ⊆ gapFace (sideGap G R s) ∪ slabFace k := huk.trans
      (insert_subset (mem_union_left _ (mem_gapFace_sideGap G R s)) subset_union_right)
    refine ⟨⟨.inr ha, mem_joinFaces.2 ⟨hne, _, k, hsub⟩, hu, hau⟩,
      ⟨.inr ha, mem_joinFaces.2 ⟨hne.mono subset_union_right, _, k,
        union_subset subset_union_left hsub⟩, notMem_arcFaces_gap hn G subset_union_left,
        hau.trans subset_union_right⟩, ?_⟩
    refine lt_of_le_of_ne ⟨subset_rfl, subset_union_right⟩ fun e => ?_
    have hg : gapFace (sideGap G R s) ⊆ u := by
      rw [show u = gapFace (sideGap G R s) ∪ u from congrArg Prod.snd e]
      exact subset_union_left
    have h₁ := huk (hg (mem_gapFace.2 (.inl rfl)))
    have h₂ := huk (hg (mem_gapFace.2 (.inr rfl)))
    simp only [mem_insert, Sum.inl.injEq, mem_slabFace, reduceCtorEq, or_false] at h₁ h₂
    exact add_one_ne hn _ (h₂.trans h₁.symm)
  unfold rimSnd rimFst
  dsimp only at h₁ h₂ ⊢
  split_ifs with e₁ e₂
  · exact key _ _ _ ((mem_arcFaces_pair_iff hR).2 (.inl (by rw [e₁])))
      (insert_subset (mem_insert_self _ _) (singleton_subset_iff.2 (mem_insert_of_mem (by simp))))
      (notMem_arcFaces_slab hn G (subset_insert _ _)) subset_rfl
  · exact key _ _ _ ((mem_arcFaces_pair_iff hR).2 (.inr (by rw [e₂])))
      (insert_subset (mem_insert_self _ _) (singleton_subset_iff.2 (mem_insert_of_mem
        (rowOf_hi_mem l))))
      (notMem_arcFaces_slab hn G (subset_insert _ _)) subset_rfl
  · refine key _ _ (rowOf (l : ZMod n)) (singleton_mem_arcFaces G _) (by simp) (fun h => ?_)
      (insert_subset_insert _ (singleton_subset_iff.2 (by simp)))
    rcases (mem_arcFaces_pair_iff hR).1 h with h | h
    · exact e₁ (eq_of_intCast_eq hR ⟨h₁, h₂⟩ ⟨le_rfl, hlt.le⟩ (rowOf_injective h))
    · exact e₂ (eq_of_intCast_eq hR ⟨h₁, h₂⟩ ⟨hlt.le, le_rfl⟩ (rowOf_injective h))

/-- Two pairs in order are determined by their vertices. -/
theorem vertexSet_pair_inj (hx : IsPair G x) (hy : IsPair G y) (hx' : IsPair G x')
    (hy' : IsPair G y') (h : x < y) (h' : x' < y') (e : vertexSet G {x, y} = vertexSet G {x', y'}) :
    x = x' ∧ y = y' := by
  have hS : ({x, y} : Finset _) = {x', y'} := by
    rw [← image_vertexSet (G := G) (S := {x, y}) (by simp [hx, hy]), e,
      image_vertexSet (by simp [hx', hy'])]
  have h₁ : x ∈ ({x', y'} : Finset _) := hS ▸ mem_insert_self _ _
  have h₂ : y ∈ ({x', y'} : Finset _) := hS ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  exacts [absurd rfl h.ne, ⟨rfl, rfl⟩, absurd h h'.asymm, absurd rfl h.ne]

/-- Different points of the rim have different edges. -/
theorem rimEdge_injective (hn : 3 ≤ n) (hR : R.IsRimOf G) {p p' : Fin n × ℤ}
    (hp : R.lo p.1 ≤ p.2 ∧ p.2 ≤ R.hi p.1) (hp' : R.lo p'.1 ≤ p'.2 ∧ p'.2 ≤ R.hi p'.1)
    (e : vertexSet G {rimFst R p, rimSnd G R p} = vertexSet G {rimFst R p', rimSnd G R p'}) :
    p = p' := by
  obtain ⟨a₁, a₂, a₃⟩ := isPair_rim hn hR hp.1 hp.2
  obtain ⟨b₁, b₂, b₃⟩ := isPair_rim hn hR hp'.1 hp'.2
  have h := (vertexSet_pair_inj a₁ a₂ b₁ b₂ a₃ b₃ e).1
  have hcol : ∀ q : Fin n × ℤ, (rimFst R q).1.toLeft = {q.1} := fun q => by
    unfold rimFst
    split_ifs <;> ext c <;> simp
  have hs : p.1 = p'.1 := singleton_inj.1 (by rw [← hcol p, ← hcol p', h])
  have hrow : ∀ q : Fin n × ℤ, (Sum.inr (rowOf (q.2 : ZMod n)) : Vertex n) ∈
      (rimFst R q).1 ∪ (rimFst R q).2 ∧ ((rimFst R q).1.card = 2 →
        (rimFst R q).1.toRight = {rowOf (q.2 : ZMod n)}) ∧
        ((rimFst R q).1.card ≠ 2 → (rimFst R q).2.toRight = {rowOf (q.2 : ZMod n)}) := fun q => by
    unfold rimFst
    split_ifs <;> refine ⟨by simp, fun hc => ?_, fun hc => ?_⟩ <;>
      first
        | (simp at hc; done)
        | (ext c; simp)
  refine Prod.ext hs (eq_of_intCast_eq (s := p.1) hR hp (hs ▸ hp') (rowOf_injective ?_))
  refine singleton_inj.1 ?_
  by_cases hc : (rimFst R p).1.card = 2
  · rw [← (hrow p).2.1 hc, ← (hrow p').2.1 (h ▸ hc), h]
  · rw [← (hrow p).2.2 hc, ← (hrow p').2.2 (h ▸ hc), h]


variable (P : (exterior G).tetraComplex.Pattern)

/-- The place of a point on a half of a gap of the binding, counted along the binding. -/
noncomputable def segPlace (g : Fin n) (b : Bool)
    (x : Finset (Fin (exterior G).numVertices) × ℤ) : ℤ :=
  (if b then 2 * (P.pts.sup fun y => y.2.natAbs : ℕ) + 1 else 0) +
    if ∀ v ∈ vertexSet G {segFst g b}, ∀ w ∈ vertexSet G {segSnd g b}, v < w then x.2 else -x.2

/-- The points on a half of a gap of the binding. -/
noncomputable def segPts (g : Fin n) (b : Bool) :
    Finset (Finset (Fin (exterior G).numVertices) × ℤ) :=
  {x ∈ P.pts | x.1 = vertexSet G {segFst g b, segSnd g b}}

/-- The interior points. -/
noncomputable def sheetPts : Finset (Fin n × ℤ) :=
  (univ : Finset (Fin n × Bool)).biUnion fun q =>
    (segPts P q.1 q.2).image fun x => (q.1, segPlace P q.1 q.2 x)

open Classical in
variable (R) in
/-- The place in the pattern of a point of the sheet. -/
noncomputable def sheetPos : Point n → Finset (Fin (exterior G).numVertices) × ℤ
  | .inl p => if h : ∃ x, ∃ b, x ∈ segPts P p.1 b ∧ segPlace P p.1 b x = p.2 then h.choose
      else (∅, 0)
  | .inr p => if h : ∃ x ∈ P.pts, x.1 = vertexSet G {rimFst R p, rimSnd G R p} then h.choose
      else (∅, 0)

variable {P}

/-- The places on the first half come before those on the second, and differ on each half. -/
theorem segPlace_inj {g : Fin n} {b b' : Bool} {x x' : Finset (Fin (exterior G).numVertices) × ℤ}
    (hx : x ∈ segPts P g b) (hx' : x' ∈ segPts P g b')
    (h : segPlace P g b x = segPlace P g b' x') : b = b' ∧ x = x' := by
  simp only [segPts, mem_filter] at hx hx'
  have hb := le_sup (f := fun y => y.2.natAbs) hx.1
  have hb' := le_sup (f := fun y => y.2.natAbs) hx'.1
  obtain rfl : b = b' := by
    cases b <;> cases b' <;> simp [segPlace] at h ⊢ <;> split_ifs at h <;> omega
  refine ⟨rfl, Prod.ext (hx.2.trans hx'.2.symm) ?_⟩
  simp only [segPlace] at h
  split_ifs at h <;> omega

/-- Membership of the interior points. -/
theorem mem_sheetPts {p : Fin n × ℤ} :
    p ∈ sheetPts P ↔ ∃ x, ∃ b, x ∈ segPts P p.1 b ∧ segPlace P p.1 b x = p.2 := by
  obtain ⟨g, z⟩ := p
  simp only [sheetPts, mem_biUnion, mem_univ, true_and, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨g', b⟩, x, hx, rfl, rfl⟩
    exact ⟨x, b, hx, rfl⟩
  · rintro ⟨x, b, hx, rfl⟩
    exact ⟨(g, b), x, hx, rfl, rfl⟩

/-- An interior point is at its place on the binding. -/
theorem sheetPos_inl {g : Fin n} {b : Bool} {x : Finset (Fin (exterior G).numVertices) × ℤ}
    (hx : x ∈ segPts P g b) : sheetPos R P (.inl (g, segPlace P g b x)) = x := by
  have h : ∃ y, ∃ b', y ∈ segPts P g b' ∧ segPlace P g b' y = segPlace P g b x := ⟨x, b, hx, rfl⟩
  rw [sheetPos, dif_pos h]
  obtain ⟨b', hy, e⟩ := h.choose_spec
  exact (segPlace_inj hy hx e).2

variable (hrim : ∀ e ∈ rimEdges G R, P.count e = 1)

/-- The edges of points of the rim are crossed by the standard rim. -/
theorem rimEdge_mem (hn : 3 ≤ n) (hR : R.IsRimOf G) {p : Fin n × ℤ} (h₁ : R.lo p.1 ≤ p.2)
    (h₂ : p.2 ≤ R.hi p.1) : vertexSet G {rimFst R p, rimSnd G R p} ∈ rimEdges G R := by
  obtain ⟨a₁, a₂, a₃⟩ := isPair_rim hn hR h₁ h₂
  obtain ⟨v, hv⟩ := exists_vertexPair_eq a₁
  obtain ⟨w, hw⟩ := exists_vertexPair_eq a₂
  have he : vertexSet G {rimFst R p, rimSnd G R p} = {v, w} := by
    rw [← hv, ← hw, ← vertexSet_image (G := G) {v, w}]
    simp
  rw [he]
  obtain ⟨s, l⟩ := p
  refine mem_rimEdges.2 ⟨v, w, rfl, fun e => a₃.ne (by rw [← hv, ← hw, e]), ?_, ?_,
    {sideGap G R s}, ?_, .inl ⟨_, mem_singleton_self _, ?_⟩⟩
  · refine mem_faces_exterior.2 ⟨insert_nonempty _ _, ?_, fun a ha b hb => ?_⟩
    · rw [coe_pair, Set.image_pair, hv, hw]
      exact IsChain.pair a₃.le
    · simp only [mem_insert, mem_singleton] at ha hb
      have hwv : (vertexPair G w).1 = (vertexPair G v).1 := by rw [hv, hw]; rfl
      have hvw : (vertexPair G v).2 ⊆ (vertexPair G w).2 := by rw [hv, hw]; exact a₃.le.2
      have hvv : (vertexPair G v).1 ⊆ (vertexPair G v).2 := hv ▸ a₁.2.2.2
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [hvv, hvv.trans hvw, hwv.le.trans hvv, (hwv.le.trans hvv).trans hvw]
  · rw [hw]
    show (rimFst R (s, l)).1.Nonempty
    unfold rimFst
    split_ifs <;> simp
  · rw [hv]
    dsimp only [rimFst] at h₁ h₂ ⊢
    split_ifs with e₁ e₂
    · rw [e₁, ← rowOfLevel_eq]
      exact .startArc s
    · rw [e₂, ← rowOfLevel_eq, ← rowOfLevel_eq]
      exact .stopArc s
    · rw [← rowOfLevel_eq]
      exact .page s l (by omega) (by omega)
  · rw [hw]
    ext c
    have hg := mem_gapFace_sideGap G R s
    simp only [mem_gapFace, Sum.inl.injEq] at hg
    simp only [rimSnd, rimFst, mem_toLeft, mem_union, mem_gapFace, Sum.inl.injEq, mem_insert,
      mem_singleton]
    refine ⟨fun h => ?_, .inl⟩
    rcases h with h | h
    · exact h
    · split_ifs at h <;> simp at h <;> exact h ▸ hg

include hrim

/-- A point of the rim is at the one point on its edge. -/
theorem sheetPos_inr (hn : 3 ≤ n) (hR : R.IsRimOf G) {p : Fin n × ℤ} (h₁ : R.lo p.1 ≤ p.2)
    (h₂ : p.2 ≤ R.hi p.1) :
    sheetPos R P (.inr p) ∈ P.pts ∧
      (sheetPos R P (.inr p)).1 = vertexSet G {rimFst R p, rimSnd G R p} ∧
      ∀ x ∈ P.pts, x.1 = vertexSet G {rimFst R p, rimSnd G R p} → x = sheetPos R P (.inr p) := by
  obtain ⟨y, hy⟩ := card_eq_one.1 (hrim _ (rimEdge_mem hn hR h₁ h₂))
  have hyy := mem_filter.1 (hy.symm ▸ mem_singleton_self y)
  have h : ∃ x ∈ P.pts, x.1 = vertexSet G {rimFst R p, rimSnd G R p} := ⟨y, hyy⟩
  rw [sheetPos, dif_pos h]
  refine ⟨h.choose_spec.1, h.choose_spec.2, fun x hx hxe => ?_⟩
  have e₁ := hy ▸ mem_filter.2 (⟨hx, hxe⟩ : x ∈ P.pts ∧ _)
  have e₂ := hy ▸ mem_filter.2 (⟨h.choose_spec.1, h.choose_spec.2⟩ : h.choose ∈ P.pts ∧ _)
  rw [mem_singleton.1 e₁, mem_singleton.1 e₂]

/-- Different points of the sheet are at different places. -/
theorem sheetPos_injOn (hn : 3 ≤ n) (hR : R.IsRimOf G) :
    Set.InjOn (sheetPos R P) {p | ∃ k, p ∈ R.levelPts (sheetPts P) k} := by
  have hseg : ∀ p ∈ sheetPts P, ∃ b, sheetPos R P (.inl p) ∈ segPts P p.1 b ∧
      segPlace P p.1 b (sheetPos R P (.inl p)) = p.2 := fun p hp => by
    obtain ⟨g, z⟩ := p
    obtain ⟨x, b, hx, hz⟩ := mem_sheetPts.1 hp
    dsimp only at hx hz ⊢
    subst hz
    exact ⟨b, by rw [sheetPos_inl hx]; exact ⟨hx, rfl⟩⟩
  have hmix : ∀ p ∈ sheetPts P, ∀ q : Fin n × ℤ, R.lo q.1 ≤ q.2 → q.2 ≤ R.hi q.1 →
      sheetPos R P (.inl p) ≠ sheetPos R P (.inr q) := fun p hp q h₁ h₂ e => by
    obtain ⟨b, hb, -⟩ := hseg p hp
    obtain ⟨-, he, -⟩ := sheetPos_inr hrim hn hR h₁ h₂
    rw [← e] at he
    obtain ⟨a₁, a₂, a₃⟩ := isPair_rim hn hR h₁ h₂
    obtain ⟨c₁, c₂, -⟩ := isPair_seg hn G p.1 b
    have hS : ({segFst p.1 b, segSnd p.1 b} : Finset _) = {rimFst R q, rimSnd G R q} := by
      rw [← image_vertexSet (G := G) (S := {segFst p.1 b, segSnd p.1 b}) (by simp [c₁, c₂]),
        ← (mem_filter.1 hb).2, he, image_vertexSet (by simp [a₁, a₂])]
    have hmem : ((∅ : Finset (Vertex n)), gapFace p.1) ∈
        ({segFst p.1 b, segSnd p.1 b} : Finset _) := by cases b <;> simp [segFst, segSnd]
    rw [hS] at hmem
    have hne : (rimFst R q).1 ≠ ∅ := by unfold rimFst; split_ifs <;> simp
    simp only [mem_insert, mem_singleton, Prod.ext_iff, rimSnd] at hmem
    exact hmem.elim (fun h => hne h.1.symm) fun h => hne h.1.symm
  rintro (p | p) ⟨k, hp⟩ (q | q) ⟨k', hq⟩ e
  · rw [R.inl_mem_levelPts] at hp hq
    obtain ⟨b, hb, hz⟩ := hseg p hp
    obtain ⟨b', hb', hz'⟩ := hseg q hq
    rw [← e] at hb' hz'
    obtain ⟨hpq, rfl⟩ := seg_inj hn ((mem_filter.1 hb).2.symm.trans (mem_filter.1 hb').2)
    rw [← hpq] at hz'
    exact congrArg _ (Prod.ext hpq (hz.symm.trans hz'))
  · rw [R.inl_mem_levelPts] at hp
    obtain ⟨h, -⟩ := (R.inr_mem_levelPts _ _).1 hq
    exact absurd e (hmix p hp q h.1 h.2)
  · rw [R.inl_mem_levelPts] at hq
    obtain ⟨h, -⟩ := (R.inr_mem_levelPts _ _).1 hp
    exact absurd e.symm (hmix q hq p h.1 h.2)
  · obtain ⟨hp', -⟩ := (R.inr_mem_levelPts _ _).1 hp
    obtain ⟨hq', -⟩ := (R.inr_mem_levelPts _ _).1 hq
    refine congrArg _ (rimEdge_injective hn hR hp' hq' ?_)
    rw [← (sheetPos_inr hrim hn hR hp'.1 hp'.2).2.1, e,
      (sheetPos_inr hrim hn hR hq'.1 hq'.2).2.1]

end LowDimensionalTopology.GridJoin
