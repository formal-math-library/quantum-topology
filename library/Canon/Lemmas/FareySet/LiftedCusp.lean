/-
The cusps of the covering space glued from the lifted faces of an ideal triangulation.
-/
import Canon.Lemmas.FareySet.LiftedSection
import Canon.Lemmas.FareySet.SurfaceLift
import Canon.Lemmas.Surface.IdealRealization.Cusp

/-!
# The cusps of the space glued from the lifted faces

Let `c0 f` be a lift of every face `f` of an ideal triangulation of a surface: a corner of a
labelling of pairs of cusps, such that the corners of the translates `g • c0 f` are pairwise
different (`FareySet.IsFaceSection`).  The space glued from the translates
(`Canon/Lemmas/FareySet/UniversalCover.lean`) is then a surface triangulated by ideal triangles
whose missing vertices are cusps: the vertex `k` of the copy `(g, f)` is the cusp
`cornerVertex (g • c0 f) k`, the three vertices of a lifted face are different cusps, and glued
sides have the same ends.

So the cusps name the vertices of the lifted faces compatibly with the gluing
(`Surface.IdealRealization.IsVertexLabelling`), and the neighbourhoods of a cusp in the glued
space are the filters of `Canon/Lemmas/Surface/IdealRealization/Cusp.lean`: they are proper,
pairwise disjoint, the projection to the surface leaves every compact set along them, and the
lift of a face tends to the cusps at its three vertices.  This file adds that they are permuted
by the group as the cusps are, and that every cusp is a vertex of a lifted face.

## Main definitions and statements

* `FareySet.IsFaceSection G label c0`: the triangles `c0 f` are lifts of faces with pairwise
  different translates.
* `FareySet.IsFaceSection.vertex_eq_of_glued`: two glued sides have the same ends, in opposite
  orders.
* `FareySet.IsFaceSection.isVertexLabelling`: the cusps name the vertices of the lifted faces
  compatibly with the gluing.
* `FareySet.IsFaceSection.map_smul_cusp`: a deck transformation carries the neighbourhoods of a
  cusp to the neighbourhoods of its translate.
* `FareySet.IdealTriangulation.exists_isCorner_of_cusp`: every cusp is a vertex of a lifted face.
-/

open Surface Surface.IdealRealization Filter Topology

namespace FareySet

open IdealTriangulation

variable {G C ι F : Type*} [Group G] [MulAction G C] [CircularOrder C]

/-- The triangles of cusps `c0 f` are *lifts of faces* for the labelling `label`, with pairwise
different translates: the group permutes the pairs of cusps with an index, two such pairs do not
cross, every `c0 f` is a corner of the labelling, and the corners of the translates `g • c0 f`
are pairwise different. -/
structure IsFaceSection (G : Type*) [Group G] [MulAction G C] (label : Sym2 C → Option ι)
    (c0 : F → C × C × C) : Prop where
  /-- The pairs of cusps with an index are permuted by the group. -/
  label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s
  /-- Two pairs of cusps with an index do not cross. -/
  not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t
  /-- Every chosen triangle is a corner of the labelling. -/
  isCorner : ∀ f, IsCorner label (c0 f).1 (c0 f).2.1 (c0 f).2.2
  /-- The corners of the translates of the chosen triangles are pairwise different. -/
  injective : ∀ (g g' : G) (f f' : F) (k k' : Fin 3),
    cornerAt (g • c0 f) k = cornerAt (g' • c0 f') k' → g = g' ∧ f = f' ∧ k = k'

/-- A translate of a corner of a labelling permuted by the group is a corner of it. -/
theorem IdealTriangulation.isCorner_smul [IsFareyAction G C] {label : Sym2 C → Option ι}
    (hl : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s) (g : G)
    {v x y : C} (h : IsCorner label v x y) : IsCorner label (g • v) (g • x) (g • y) := by
  have e : ∀ a b : C, label s(g • a, g • b) = label s(a, b) := fun a b => by
    rw [← hl g s(a, b), Sym2.map_mk]
  exact ⟨(sbtw_smul_iff g).2 h.1, by rw [e]; exact h.2.1, by rw [e]; exact h.2.2.1,
    by rw [e]; exact h.2.2.2⟩

/-- **Every cusp is a vertex of a lifted face.**  In a labelling in which pairs with an index do
not cross, a pair crosses finitely many of them, and a pair of distinct cusps without index
crosses one, every cusp is one of the three cusps of some corner, as soon as there are three
cusps. -/
theorem IdealTriangulation.exists_isCorner_of_cusp {label : Sym2 C → Option ι}
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (exists_three : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c) (c : C) :
    ∃ v x y : C, IsCorner label v x y ∧ (v = c ∨ x = c ∨ y = c) := by
  obtain ⟨a, b, c', hab, hbc, hac⟩ := exists_three
  obtain ⟨d, hd⟩ : ∃ d, c ≠ d := by
    by_cases h : c = a
    · exact ⟨b, h ▸ hab⟩
    · exact ⟨a, h⟩
  by_cases hl : (label s(c, d)).isSome
  · obtain ⟨e, hec, hed⟩ : ∃ e, c ≠ e ∧ e ≠ d := by
      by_cases h1 : a = c ∨ a = d
      · by_cases h2 : b = c ∨ b = d
        · refine ⟨c', ?_, ?_⟩
          · rintro rfl
            rcases h1 with rfl | rfl
            · exact hac rfl
            · rcases h2 with rfl | rfl
              · exact hbc rfl
              · exact hab rfl
          · rintro rfl
            rcases h1 with rfl | rfl
            · rcases h2 with rfl | rfl
              · exact hab rfl
              · exact hbc rfl
            · exact hac rfl
        · push Not at h2
          exact ⟨b, h2.1.symm, h2.2⟩
      · push Not at h1
        exact ⟨a, h1.1.symm, h1.2⟩
    rcases sbtw_or_sbtw hec hd hed with h | h
    · obtain ⟨z, hz, h1, h2⟩ := exists_face_of_label not_crosses finite_crosses exists_crosses
        hl h
      exact ⟨c, z, d, ⟨hz, h1, h2, by rw [Sym2.eq_swap]; exact hl⟩, Or.inl rfl⟩
    · obtain ⟨z, hz, h1, h2⟩ := exists_face_of_label not_crosses finite_crosses exists_crosses
        (x := d) (y := c) (by rw [Sym2.eq_swap]; exact hl) h.cyclic_left
      exact ⟨d, z, c, ⟨hz, h1, h2, hl⟩, Or.inr (Or.inr rfl)⟩
  · obtain ⟨u, v, hu, hv, huv, hcu, hcv⟩ := exists_first_crossed_of_label not_crosses
      finite_crosses exists_crosses hd (Option.not_isSome_iff_eq_none.mp hl)
    exact ⟨c, u, v, ⟨sbtw_trans_right hu hv.cyclic_right, hcu, huv,
      by rw [Sym2.eq_swap]; exact hcv⟩, Or.inl rfl⟩

namespace IsFaceSection

variable [IsFareyAction G C] {label : Sym2 C → Option ι} {c0 : F → C × C × C}

/-- The corners of the lifted faces are corners of the labelling. -/
theorem isCorner_cornerAt (h : IsFaceSection G label c0) (p : G × F) (k : Fin 3) :
    IsCorner label (cornerAt (p.1 • c0 p.2) k).1 (cornerAt (p.1 • c0 p.2) k).2.1
      (cornerAt (p.1 • c0 p.2) k).2.2 :=
  IdealTriangulation.isCorner_cornerAt
    (p := p.1 • c0 p.2) (isCorner_smul h.label_smul p.1 (h.isCorner p.2)) k

/-- The three vertices of a lifted face follow each other counterclockwise. -/
theorem sbtw_cornerVertex (h : IsFaceSection G label c0) (p : G × F) (k : Fin 3) :
    sbtw (cornerVertex (p.1 • c0 p.2) k) (cornerVertex (p.1 • c0 p.2) (k + 1))
      (cornerVertex (p.1 • c0 p.2) (k + 2)) :=
  (h.isCorner_cornerAt p k).1

/-- Two consecutive vertices of a lifted face are different. -/
theorem cornerVertex_ne_add_one (h : IsFaceSection G label c0) (p : G × F) (k : Fin 3) :
    cornerVertex (p.1 • c0 p.2) k ≠ cornerVertex (p.1 • c0 p.2) (k + 1) := fun e => by
  have h' := h.sbtw_cornerVertex p k
  rw [e] at h'
  exact sbtw_irrefl_left h'

/-- The vertices `k` and `k + 2` of a lifted face are different. -/
theorem cornerVertex_ne_add_two (h : IsFaceSection G label c0) (p : G × F) (k : Fin 3) :
    cornerVertex (p.1 • c0 p.2) k ≠ cornerVertex (p.1 • c0 p.2) (k + 2) := fun e => by
  have h' := h.sbtw_cornerVertex p k
  rw [e] at h'
  exact sbtw_irrefl_left_right h'

/-- **Glued sides have the same ends.**  If the side `k` of a lifted face and the side `l` of
another one, or another side of the same one, span the same pair of cusps, then the vertex `k`
of the first is the vertex `l + 1` of the second and the vertex `k + 1` of the first is the
vertex `l` of the second: the two faces lie on the two sides of the pair. -/
theorem vertex_eq_of_glued (h : IsFaceSection G label c0) {p q : G × F} {k l : Fin 3}
    (hne : (p, k) ≠ (q, l)) (hs : liftedSide G c0 p k = liftedSide G c0 q l) :
    cornerVertex (p.1 • c0 p.2) k = cornerVertex (q.1 • c0 q.2) (l + 1) ∧
      cornerVertex (p.1 • c0 p.2) (k + 1) = cornerVertex (q.1 • c0 q.2) l := by
  rcases Sym2.eq_iff.1 hs with ⟨e1, e2⟩ | e
  · exfalso
    have hp := h.isCorner_cornerAt p k
    have hq := h.isCorner_cornerAt q l
    have e3 : (cornerAt (q.1 • c0 q.2) l).2.2 = (cornerAt (p.1 • c0 p.2) k).2.2 := by
      refine IsCorner.unique h.not_crosses hq ?_
      have e1' : (cornerAt (p.1 • c0 p.2) k).1 = (cornerAt (q.1 • c0 q.2) l).1 := e1
      have e2' : (cornerAt (p.1 • c0 p.2) k).2.1 = (cornerAt (q.1 • c0 q.2) l).2.1 := e2
      rw [← e1', ← e2']
      exact hp
    have e4 : cornerAt (p.1 • c0 p.2) k = cornerAt (q.1 • c0 q.2) l :=
      Prod.ext e1 (Prod.ext e2 e3.symm)
    obtain ⟨a, b, c⟩ := h.injective _ _ _ _ _ _ e4
    exact hne (Prod.ext (Prod.ext a b) c)
  · exact e

/-- The cusps at the vertices of the lifted faces name these vertices compatibly with the gluing
of the sides: the three vertices of a lifted face are different cusps, and glued sides have the
same ends. -/
theorem isVertexLabelling (h : IsFaceSection G label c0) :
    IsVertexLabelling (liftedSide G c0) fun p k => cornerVertex (p.1 • c0 p.2) k where
  injective p := by
    have h0 := h.cornerVertex_ne_add_one p
    have h2 := h.cornerVertex_ne_add_two p
    intro k l e
    by_contra hkl
    obtain rfl | rfl : l = k + 1 ∨ l = k + 2 := by
      revert hkl
      fin_cases k <;> fin_cases l <;> decide
    · exact h0 k e
    · exact h2 k e
  eq_of_side_eq _ _ _ _ hne hs := h.vertex_eq_of_glued hne hs

/-- The height at a translate of a cusp, at the translate of a point, is the height at the cusp
at the point. -/
theorem cuspHeight_smul (h : IsFaceSection G label c0) (g : G) (v : C)
    (z : IdealRealization (liftedSide G c0)) :
    h.isVertexLabelling.cuspHeight (g • v) (g • z) = h.isVertexLabelling.cuspHeight v z := by
  classical
  obtain ⟨p, x, rfl⟩ := exists_rep z
  rw [smul_mk_liftedSide, IsVertexLabelling.cuspHeight_mk, IsVertexLabelling.cuspHeight_mk]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_smul, cornerVertex_smul, smul_left_cancel_iff]

/-- A deck transformation carries the neighbourhoods of a cusp to the neighbourhoods of its
translate. -/
theorem map_smul_cusp (h : IsFaceSection G label c0) (g : G) (v : C) :
    map (fun z : IdealRealization (liftedSide G c0) => g • z) (h.isVertexLabelling.cusp v) =
      h.isVertexLabelling.cusp (g • v) := by
  have key : h.isVertexLabelling.cuspHeight v =
      h.isVertexLabelling.cuspHeight (g • v) ∘ fun z => g • z :=
    funext fun z => (h.cuspHeight_smul g v z).symm
  unfold IsVertexLabelling.cusp
  rw [key, ← comap_comap, map_comap_of_surjective (MulAction.surjective g)]

end IsFaceSection

end FareySet
