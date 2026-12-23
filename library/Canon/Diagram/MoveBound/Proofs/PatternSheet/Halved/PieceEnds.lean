/-
The ends of the boundary pieces of a pattern on the exterior of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.RimCases
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Part

/-!
# The pieces of the boundary and their ends

In the boundary of a slab the triangles with a given least vertex of the arcs form a piece.  A
pattern with one point on each edge crossed by the rim and none on the other boundary edges ends in
such a piece at the points of the rim that touch it: at the two caps of a column in that slab, or
where the piece of a column meets that of the arc at its start or stop.

## Main definitions

* `LowDimensionalTopology.GridJoin.piecePart`: the piece of a vertex in a slab.
* `LowDimensionalTopology.GridJoin.Touches`: the pieces at a point of the rim.

## Main results

* `LowDimensionalTopology.GridJoin.isEnd_piecePart_iff`: the ends of a piece.
-/

open Canon Canon.TetraComplex Finset LowDimensionalTopology.Matching

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Rim n}
  {x y z z' : Finset (Vertex n) × Finset (Vertex n)}

/-- An edge between vertices of a triangle is two pairs in order. -/
theorem exists_edge_pairs {F e : Finset (Fin (exterior G).numVertices)}
    (hF : F ∈ (exterior G).complex.faces) (he : e.card = 2) (hsub : e ⊆ F) :
    ∃ x y, IsPair G x ∧ IsPair G y ∧ x < y ∧ y.1 ⊆ x.2 ∧ e = vertexSet G {x, y} := by
  obtain ⟨-, hch, hcr⟩ := mem_faces_exterior.1 hF
  obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.1 he
  have hv : v ∈ F := hsub (mem_insert_self _ _)
  have hw : w ∈ F := hsub (mem_insert_of_mem (mem_singleton_self _))
  rcases hch.total (Set.mem_image_of_mem _ hv) (Set.mem_image_of_mem _ hw) with h | h
  · exact ⟨_, _, isPair_vertexPair G v, isPair_vertexPair G w,
      lt_of_le_of_ne h ((vertexPair_injective G).ne hvw), hcr w hw v hv,
      by rw [← vertexSet_image (G := G) {v, w}]; simp⟩
  · exact ⟨_, _, isPair_vertexPair G w, isPair_vertexPair G v,
      lt_of_le_of_ne h ((vertexPair_injective G).ne hvw.symm), hcr v hv w hw,
      by rw [← vertexSet_image (G := G) {v, w}, pair_comm v w]; simp⟩

/-- The third vertex of a triangle at an edge is determined by it. -/
theorem third_inj (hx : IsPair G x) (hy : IsPair G y) (hz : IsPair G z)
    (hzx : z ≠ x) (hzy : z ≠ y) (h : vertexSet G {x, y, z} = vertexSet G {x, y, z'}) : z = z' := by
  have h' := (vertexSet_subset_iff (G := G) (S := {x, y, z}) (T := {x, y, z'})
    (by simp [hx, hy, hz])).1 h.le (by simp : z ∈ ({x, y, z} : Finset _))
  simpa [hzx, hzy] using h'

/-- A third pair is a pair. -/
theorem IsThird.isPair {j : Fin n} (h : IsThird G j x y z) : IsPair G z := by
  rcases h with h | h | h
  exacts [h.pair₁, h.pair₂, h.pair₃]

/-- An edge lies in the triangle of a third pair. -/
theorem vertexSet_pair_subset (hx : IsPair G x) (hy : IsPair G y) (z : _) :
    vertexSet G {x, y} ⊆ vertexSet G {x, y, z} :=
  (vertexSet_subset_iff (by simp [hx, hy])).2 (by simp [insert_subset_iff])

variable {P : (exterior G).tetraComplex.Pattern}
  (htri : ∀ F, F ∈ (exterior G).tetraComplex.triangles ↔
    F ∈ (exterior G).complex.faces ∧ F.card = 3)
  (hn : 3 ≤ n)

open Classical in
variable (P) in
/-- The triangles of the boundary in a slab with a given vertex of the arcs as first member. -/
noncomputable def piecePart (v : Vertex n) (j : ZMod n) : PatternPart P where
  tris := (bdryTris G j).filter fun F => ∃ u ∈ F, (vertexPair G u).1 = {v}
  subset_triangles := (filter_subset _ _).trans (filter_subset _ _)
  card_le_two _ hx := (card_le_card (filter_subset_filter _
    ((filter_subset _ _).trans subset_union_right))).trans
      (card_sphereTris_le htri hn j (P.card_fst hx))

/-- Membership of a piece. -/
theorem mem_piecePart {v : Vertex n} {j : ZMod n} {F : Finset (Fin (exterior G).numVertices)} :
    F ∈ (piecePart P htri hn v j).tris ↔
      F ∈ bdryTris G j ∧ ∃ u ∈ F, (vertexPair G u).1 = {v} := by
  classical
  simp [piecePart]

include htri

/-- A triangle of the boundary of a slab at an edge, by its third pair. -/
theorem exists_bdry_third {j : ZMod n} {F : Finset (Fin (exterior G).numVertices)}
    (hF : F ∈ bdryTris G j) (hx : IsPair G x) (hy : IsPair G y) (hxy : x < y)
    (he : vertexSet G {x, y} ⊆ F) :
    ∃ z, IsThird G (rowOf j) x y z ∧ F = vertexSet G {x, y, z} ∧
      ∀ w ∈ ({x, y, z} : Finset _), w.1 ≠ ∅ ∧ w.2.toRight ⊆ {rowOf j, rowOf j + 1} := by
  obtain ⟨z, hz, rfl⟩ := exists_third htri (mem_union_right _ hF) hx hy hxy he
  refine ⟨z, hz, rfl, fun w hw => ?_⟩
  have hwp : IsPair G w := by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [hx, hy, hz.isPair]
  obtain ⟨u, hu⟩ := exists_vertexPair_eq hwp
  exact hu ▸ (mem_bdryTris.1 hF).2 u (by simp only [mem_vertexSet, hu, hw])

/-- Over a single vertex of the arcs all triangles at an edge have that vertex least. -/
theorem mem_piecePart_iff_of_singleton {v w : Vertex n} {j : ZMod n}
    {F : Finset (Fin (exterior G).numVertices)} (hF : F ∈ bdryTris G j) (hx : IsPair G x)
    (hy : IsPair G y) (hxy : x < y) (he : vertexSet G {x, y} ⊆ F) (hw : x.1 = {w}) :
    F ∈ (piecePart P htri hn v j).tris ↔ v = w := by
  rw [mem_piecePart]
  constructor
  · rintro ⟨-, u, hu, huv⟩
    obtain ⟨z, hz, rfl, hall⟩ := exists_bdry_third htri hF hx hy hxy he
    have hu' : vertexPair G u ∈ ({x, y, z} : Finset _) := mem_vertexSet.1 hu
    have key : (vertexPair G u).1 ⊆ x.1 ∨ x.1 ⊆ (vertexPair G u).1 := by
      simp only [mem_insert, mem_singleton] at hu'
      rcases hu' with e | e | e <;> rw [e]
      · exact .inl subset_rfl
      · exact .inr hxy.le.1
      · rcases hz with h | h | h
        exacts [.inl h.lt₁.le.1, .inr h.lt₁.le.1, .inr (h.lt₁.trans h.lt₂).le.1]
    rw [huv, hw, singleton_subset_iff, singleton_subset_iff, mem_singleton, mem_singleton] at key
    exact key.elim id Eq.symm
  · rintro rfl
    obtain ⟨u, hu⟩ := exists_vertexPair_eq hx
    exact ⟨hF, u, he (by simp [hu]), hu ▸ hw⟩

omit htri in
variable (R) in
/-- The pieces at a point of the rim. -/
def Touches (p : Fin n × ℤ) (v : Vertex n) (j : ZMod n) : Prop :=
  if p.2 = R.lo p.1 then (v = .inl p.1 ∨ v = .inr (rowOf (p.2 : ZMod n))) ∧ j = p.2
  else if p.2 = R.hi p.1 then (v = .inl p.1 ∨ v = .inr (rowOf (p.2 : ZMod n))) ∧ j = p.2 - 1
  else v = .inl p.1 ∧ (j = p.2 ∨ j = p.2 - 1)

/-- At the edge at a start or stop each piece at it has one triangle, the other pieces none. -/
theorem anchor_filter_iff (hR : R.IsRimOf G) {p : Fin n × ℤ} (hp : R.lo p.1 ≤ p.2 ∧ p.2 ≤ R.hi p.1)
    {i : ZMod n} (hx : rimFst R p =
      ({.inl p.1, .inr (rowOf (p.2 : ZMod n))}, insert (.inl p.1) (slabFace (rowOf i))))
    {v : Vertex n} {j : ZMod n} :
    ((piecePart P htri hn v j).tris.filter
      (vertexSet G {rimFst R p, rimSnd G R p} ⊆ ·)).card = 1 ↔
    (v = .inl p.1 ∨ v = .inr (rowOf (p.2 : ZMod n))) ∧ j = i := by
  obtain ⟨a₁, a₂, a₃⟩ := isPair_rim hn hR hp.1 hp.2
  set x := rimFst R p with hxdef
  set y := rimSnd G R p
  have hy1 : y.1 = x.1 := rfl
  have hxd : x.1.card = 2 ∧ x.2.card = 3 := by
    rw [hx]
    refine ⟨card_pair (by simp), ?_⟩
    rw [card_insert_of_notMem (by simp)]
    simp [slabFace, (add_one_ne hn _).symm]
  have hxR : x.2.toRight = {rowOf i, rowOf i + 1} := by
    rw [hx]
    ext c
    simp
  have hy2 : y.2.card = 4 := by
    have h₁ := card_le_four_of_mem_joinFaces a₂.2.1
    have h₂ := pairDims_lt a₃
    have h₃ := card_le_card a₃.le.2
    rw [hy1] at h₂
    omega
  have hyR : y.2.toRight ⊆ {rowOf i, rowOf i + 1} := by
    show (gapFace (sideGap G R p.1) ∪ x.2).toRight ⊆ _
    intro c hc
    rw [hx] at hc
    simpa using hc
  -- every triangle is got by dropping one vertex of the arc
  have only : ∀ F ∈ (piecePart P htri hn v j).tris, vertexSet G {x, y} ⊆ F →
      F = vertexSet G {x, y, ({v}, x.2)} ∧ v ∈ x.1 ∧ j = i := fun F hF he => by
    obtain ⟨hFb, u, hu, huv⟩ := (mem_piecePart htri hn).1 hF
    obtain ⟨z, hz, rfl, hall⟩ := exists_bdry_third htri hFb a₁ a₂ a₃ he
    obtain ⟨hz1, hzu, hzx⟩ : z.1.card = 1 ∧ z.2 = x.2 ∧ z.1 ⊆ x.1 := by
      rcases hz with h | h | h <;> have hd := h.dims <;>
        simp only [pairDims, Prod.mk.injEq, hy1] at hd
      · exact ⟨by omega, eq_of_subset_of_card_le h.lt₁.le.2 (by omega), h.lt₁.le.1⟩
      · omega
      · omega
    have hu' : vertexPair G u ∈ ({x, y, z} : Finset _) := mem_vertexSet.1 hu
    simp only [mem_insert, mem_singleton] at hu'
    have hzv : z.1 = {v} := by
      rcases hu' with e | e | e
      · have := hxd.1
        rw [← e, huv] at this
        simp at this
      · have := hxd.1
        rw [← hy1, ← e, huv] at this
        simp at this
      · rw [← e, huv]
    refine ⟨by rw [show z = ({v}, x.2) from Prod.ext hzv hzu],
      hzx (hzv ▸ mem_singleton_self v), ?_⟩
    have hsub := (hall x (mem_insert_self _ _)).2
    rw [hxR] at hsub
    refine rowOf_injective (eq_of_pair_eq hn (eq_of_subset_of_card_le hsub ?_)).symm
    rw [card_pair (add_one_ne hn _).symm, card_pair (add_one_ne hn _).symm]
  constructor
  · intro h
    obtain ⟨F, hF⟩ := card_eq_one.1 h
    obtain ⟨hF, he⟩ := mem_filter.1 (hF.symm ▸ mem_singleton_self F)
    obtain ⟨-, hv, hji⟩ := only F hF he
    rw [hx] at hv
    exact ⟨by simpa using hv, hji⟩
  · rintro ⟨hv, rfl⟩
    have hvx : v ∈ x.1 := by rw [hx]; simpa using hv
    have hz : IsPair G ({v}, x.2) :=
      ⟨.inr (singleton_mem_arcFaces G v), a₁.2.1, a₁.2.2.1,
        singleton_subset_iff.2 (a₁.2.2.2 hvx)⟩
    have hlt : (({v}, x.2) : Finset (Vertex n) × Finset (Vertex n)) < x :=
      lt_of_le_of_ne ⟨singleton_subset_iff.2 hvx, subset_rfl⟩ fun e => by
        have := hxd.1
        rw [← e] at this
        simp at this
    have hmem : vertexSet G {x, y, ({v}, x.2)} ∈ (piecePart P htri hn v j).tris := by
      refine (mem_piecePart htri hn).2 ⟨?_, ?_⟩
      rotate_left
      · obtain ⟨u, hu⟩ := exists_vertexPair_eq hz
        exact ⟨u, by simp [hu], by rw [hu]⟩
      rw [pair_comm y, insert_comm x]
      exact vertexSet_mem_bdryTris htri hz a₁ a₂ hlt a₃ (hy1.subset.trans a₁.2.2.2) (by simp) hyR
    have hsub := vertexSet_pair_subset a₁ a₂ ({v}, x.2)
    refine card_eq_one.2 ⟨vertexSet G {x, y, ({v}, x.2)}, eq_singleton_iff_unique_mem.2
      ⟨?_, fun F hF => ?_⟩⟩
    · exact mem_filter.2 ⟨hmem, hsub⟩
    · exact (only F (mem_filter.1 hF).1 (mem_filter.1 hF).2).1

/-- At a cap the piece of its column has one triangle in each of the two slabs at it. -/
theorem cap_filter_iff (hR : R.IsRimOf G) {s : Fin n} {l : ℤ} (h₁ : R.lo s < l) (h₂ : l < R.hi s)
    {v : Vertex n} {j : ZMod n} :
    ((piecePart P htri hn v j).tris.filter
      (vertexSet G {rimFst R (s, l), rimSnd G R (s, l)} ⊆ ·)).card = 1 ↔
    v = .inl s ∧ (j = l ∨ j = (l : ZMod n) - 1) := by
  obtain ⟨a₁, a₂, a₃⟩ := isPair_rim (p := (s, l)) hn hR h₁.le h₂.le
  have hx : rimFst R (s, l) = ({.inl s}, {.inl s, .inr (rowOf (l : ZMod n))}) := by
    simp [rimFst, h₁.ne', h₂.ne]
  set x := rimFst R (s, l)
  set y := rimSnd G R (s, l)
  have hy : y = ({.inl s}, gapFace (sideGap G R s) ∪ x.2) := Prod.ext (by
    show x.1 = _
    rw [hx]) rfl
  have hyR : y.2.toRight = {rowOf (l : ZMod n)} := by
    rw [hy, hx]
    ext c
    simp
  have hy3 : y.2.card = 3 := by
    refine le_antisymm (card_le_three_of_page a₂.2.1 hyR.le) ?_
    have := pairDims_lt a₃
    have h₂ : x.2.card = 2 := by rw [hx]; exact card_pair (by simp)
    have h₃ : y.1.card = x.1.card := by rw [hy, hx]
    omega
  have only : ∀ F ∈ (piecePart P htri hn v j).tris, vertexSet G {x, y} ⊆ F →
      F = vertexSet G {x, y, (y.1, y.2 ∪ slabFace (rowOf j))} ∧ v = .inl s ∧
        (j = l ∨ j = (l : ZMod n) - 1) := fun F hF he => by
    have hFb := ((mem_piecePart htri hn).1 hF).1
    have hv := (mem_piecePart_iff_of_singleton htri hn hFb a₁ a₂ a₃ he (congrArg Prod.fst hx)).1 hF
    obtain ⟨z, hz, rfl, hall⟩ := exists_bdry_third htri hFb a₁ a₂ a₃ he
    have hx1 : x.1.card = 1 := by rw [hx]; rfl
    have hy1 : y.1.card = 1 := by rw [hy]; rfl
    have hzp := hall z (by simp)
    obtain ⟨hz1, hz2, hyz⟩ : z.1.card = 1 ∧ z.2.card = 4 ∧ y < z := by
      rcases hz with h | h | h <;> have hd := h.dims <;> simp only [pairDims, Prod.mk.injEq] at hd
      · have := card_pos.2 (nonempty_iff_ne_empty.2 hzp.1)
        omega
      · omega
      · exact ⟨by omega, by omega, h.lt₂⟩
    have hze : z = (y.1, y.2 ∪ slabFace (rowOf j)) := Prod.ext
      (eq_of_subset_of_card_le hyz.le.1 (by omega)).symm
      (eq_union_slabFace hn a₂.2.1 hy3 hyz.le.2 hz.isPair.2.1 hz2 hyR.le hzp.2)
    refine ⟨by rw [hze], hv, ?_⟩
    have hr := (hall y (by simp)).2
    rw [hyR, singleton_subset_iff, mem_insert, mem_singleton, ← rowOf_add_one,
      rowOf_injective.eq_iff, rowOf_injective.eq_iff] at hr
    rcases hr with h | h
    · exact .inl h.symm
    · exact .inr (eq_sub_of_add_eq h.symm)
  constructor
  · intro h
    obtain ⟨F, hF⟩ := card_eq_one.1 h
    obtain ⟨hF, he⟩ := mem_filter.1 (hF.symm ▸ mem_singleton_self F)
    exact (only F hF he).2
  · rintro ⟨rfl, hj⟩
    have hrow : (.inr (rowOf (l : ZMod n)) : Vertex n) ∈ slabFace (rowOf j) := by
      rcases hj with rfl | rfl <;> simp [← rowOf_add_one]
    have hz : IsPair G (y.1, y.2 ∪ slabFace (rowOf j)) := by
      refine ⟨a₂.1, mem_joinFaces.2 ⟨(mem_joinFaces.1 a₂.2.1).1.mono subset_union_left,
        sideGap G R s, rowOf j, union_subset ?_ subset_union_right⟩,
        notMem_arcFaces_slab hn G subset_union_right, a₂.2.2.2.trans subset_union_left⟩
      rw [hy, hx]
      refine union_subset subset_union_left (insert_subset ?_ (singleton_subset_iff.2 ?_))
      · exact mem_union_left _ (mem_gapFace_sideGap G R s)
      · exact mem_union_right _ hrow
    have hlt : y < (y.1, y.2 ∪ slabFace (rowOf j)) :=
      lt_of_le_of_ne ⟨subset_rfl, subset_union_left⟩ fun e => by
        have h₁ : (.inr (rowOf j) : Vertex n) ∈ y.2 := by
          rw [(Prod.ext_iff.1 e).2]
          exact mem_union_right _ (by simp)
        have h₂ : (.inr (rowOf j + 1) : Vertex n) ∈ y.2 := by
          rw [(Prod.ext_iff.1 e).2]
          exact mem_union_right _ (by simp)
        rw [← mem_toRight, hyR, mem_singleton] at h₁ h₂
        exact add_one_ne hn _ (h₂.trans h₁.symm)
    have hF : vertexSet G {x, y, (y.1, y.2 ∪ slabFace (rowOf j))} ∈ bdryTris G j := by
      refine vertexSet_mem_bdryTris htri a₁ a₂ hz a₃ hlt
        (show y.1 ⊆ x.2 by rw [hy, hx]; simp) (by rw [hx]; simp) ?_
      intro c hc
      rcases mem_union.1 (mem_toRight.1 hc) with h | h
      · rw [← mem_toRight, hyR, mem_singleton] at h
        subst h
        simpa using hrow
      · simpa using h
    refine card_eq_one.2 ⟨_, eq_singleton_iff_unique_mem.2
      ⟨mem_filter.2 ⟨(mem_piecePart_iff_of_singleton htri hn hF a₁ a₂ a₃
        (vertexSet_pair_subset a₁ a₂ _) (congrArg Prod.fst hx)).2 rfl,
        vertexSet_pair_subset a₁ a₂ _⟩,
        fun F hF => (only F (mem_filter.1 hF).1 (mem_filter.1 hF).2).1⟩⟩

/-- No path ends on an edge of the rim that lies in one slab over a vertex. -/
theorem double_filter_ne_one (hx : IsPair G x) (hy : IsPair G y) (hxy : x < y) (hcr : y.1 ⊆ x.2)
    (hc : x.1.card = 1) {i : Fin n} (hi : y.2.toRight = {i, i + 1}) {v : Vertex n} {j : ZMod n} :
    ((piecePart P htri hn v j).tris.filter (vertexSet G {x, y} ⊆ ·)).card ≠ 1 := by
  intro h
  obtain ⟨F, hF⟩ := card_eq_one.1 h
  obtain ⟨hFp, he⟩ := mem_filter.1 (hF.symm ▸ mem_singleton_self F)
  have hFb := ((mem_piecePart htri hn).1 hFp).1
  obtain ⟨w, hw⟩ := card_eq_one.1 hc
  obtain rfl := (mem_piecePart_iff_of_singleton htri hn hFb hx hy hxy he hw).1 hFp
  obtain ⟨z₀, -, -, hall⟩ := exists_bdry_third htri hFb hx hy hxy he
  obtain rfl : i = rowOf j := eq_of_pair_eq hn (eq_of_subset_of_card_le
    (hi ▸ (hall y (by simp)).2)
    (by rw [card_pair (add_one_ne hn _).symm, card_pair (add_one_ne hn _).symm]))
  obtain ⟨z₁, z₂, hne, hz⟩ := exists_two_in_slab hn hx hy hxy hcr hc hi
  have hmem : ∀ z ∈ ({z₁, z₂} : Finset _),
      vertexSet G {x, y, z} ∈ (piecePart P htri hn v j).tris.filter (vertexSet G {x, y} ⊆ ·) := by
    intro z hzm
    obtain ⟨-, -, h3, hsub⟩ := hz z hzm
    have hxne : x.1 ≠ ∅ := fun e => by simp [e] at hc
    have hzne : z.1 ≠ ∅ := fun e => hxne (subset_empty.1 (e ▸ hsub))
    have hb : vertexSet G {x, y, z} ∈ bdryTris G j := by
      rcases h3 with h | h | h
      · rw [pair_comm y, insert_comm x]
        exact vertexSet_mem_bdryTris htri h.pair₁ hx hy h.lt₁ hxy h.cross hzne hi.le
      · rw [pair_comm y]
        exact vertexSet_mem_bdryTris htri hx h.pair₂ hy h.lt₁ h.lt₂ h.cross hxne hi.le
      · obtain ⟨hk, -⟩ | ⟨hk, -⟩ := h.dims
        · obtain ⟨k, hk', hk⟩ := hk
          exact vertexSet_mem_bdryTris htri hx hy h.pair₃ hxy h.lt₂ h.cross hxne
            (hk.trans (by rcases hk' with rfl | rfl <;> simp))
        · exact vertexSet_mem_bdryTris htri hx hy h.pair₃ hxy h.lt₂ h.cross hxne hk
    exact mem_filter.2 ⟨(mem_piecePart_iff_of_singleton htri hn hb hx hy hxy
      (vertexSet_pair_subset hx hy _) hw).2 rfl, vertexSet_pair_subset hx hy _⟩
  have e₁ := hmem z₁ (by simp)
  have e₂ := hmem z₂ (by simp)
  rw [hF, mem_singleton] at e₁ e₂
  obtain ⟨n₁, n₂, h3, -⟩ := hz z₁ (by simp)
  exact hne (third_inj hx hy h3.isPair n₁ n₂ (e₁.trans e₂.symm))

/-- **The ends of a piece are the points of the rim that touch it.** -/
theorem isEnd_piecePart_iff (hR : R.IsRimOf G) (hrim : ∀ e ∈ rimEdges G R, P.count e = 1)
    (hout : ∀ e ∈ (exterior G).tetraComplex.edges, (∀ u ∈ e, (vertexPair G u).1 ≠ ∅) →
      e ∉ rimEdges G R → P.count e = 0)
    {v : Vertex n} {j : ZMod n} (x : Finset (Fin (exterior G).numVertices) × ℤ) :
    (piecePart P htri hn v j).IsEnd x ↔ ∃ p, (R.lo p.1 ≤ p.2 ∧ p.2 ≤ R.hi p.1) ∧
      Touches R p v j ∧ x = sheetPos R P (.inr p) := by
  have key : ∀ p : Fin n × ℤ, R.lo p.1 ≤ p.2 ∧ p.2 ≤ R.hi p.1 →
      (((piecePart P htri hn v j).tris.filter
        (vertexSet G {rimFst R p, rimSnd G R p} ⊆ ·)).card = 1 ↔ Touches R p v j) := by
    rintro ⟨s, l⟩ hp
    unfold Touches
    dsimp only at hp ⊢
    split_ifs with e₁ e₂
    · exact anchor_filter_iff htri hn hR hp (by simp [rimFst, e₁])
    · exact anchor_filter_iff htri hn hR hp (i := (l : ZMod n) - 1)
        (by simp [rimFst, e₂, (R.lo_lt_hi s).ne'])
    · exact cap_filter_iff htri hn hR (lt_of_le_of_ne hp.1 (Ne.symm e₁))
        (lt_of_le_of_ne hp.2 e₂)
  constructor
  · rintro ⟨hx, hcard⟩
    obtain ⟨F, hF⟩ := card_eq_one.1 hcard
    obtain ⟨hFp, he⟩ := mem_filter.1 (hF.symm ▸ mem_singleton_self F)
    have hFb := ((mem_piecePart htri hn).1 hFp).1
    have hrimx : x.1 ∈ rimEdges G R := by
      by_contra h
      have h0 := hout x.1 (P.mem_edges x hx) (fun u hu => ((mem_bdryTris.1 hFb).2 u (he hu)).1) h
      exact notMem_empty x (card_eq_zero.1 h0 ▸ mem_filter.2 ⟨hx, rfl⟩)
    obtain ⟨a, b, ha, hb, hab, hcr, -, hxe, hp⟩ := rimEdge_cases hn hrimx
    rcases hp with ⟨p, hp, rfl, rfl⟩ | ⟨hc, i, hi⟩
    · exact ⟨p, hp, (key p hp).1 (hxe ▸ hcard),
        (sheetPos_inr hrim hn hR hp.1 hp.2).2.2 x hx hxe⟩
    · exact absurd (hxe ▸ hcard) (double_filter_ne_one htri hn ha hb hab hcr hc hi)
  · rintro ⟨p, hp, ht, rfl⟩
    obtain ⟨h₁, h₂, -⟩ := sheetPos_inr hrim hn hR hp.1 hp.2
    exact ⟨h₁, h₂ ▸ (key p hp).2 ht⟩

end LowDimensionalTopology.GridJoin
