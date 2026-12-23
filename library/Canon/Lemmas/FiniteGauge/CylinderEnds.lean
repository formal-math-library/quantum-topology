/-
The two ends of a triangulated cylinder carry exactly the given triangulation.
-/
import Canon.FiniteGauge.Cylinder
import Canon.Lemmas.Triangulation.HomologyVanishing
import Canon.Lemmas.Triangulation.LocalClass

/-!
# The ends of a triangulated cylinder

A triangulated cylinder over a triangulation `T` of `X` contains a bottom and a top copy of every
simplex of `T`, at the heights `0` and `1`.  Conversely the part of the cylinder at height `0`
consists of bottom copies only, and likewise at height `1`:

* `TriangulationB.Cylinder.exists_eq_map_bottom`, `TriangulationB.Cylinder.exists_eq_map_top`: a
  simplex of the cylinder that has a point at height `0` (at height `1`) with positive
  barycentric coordinates is the bottom (top) copy of a simplex of `T`.
* `TriangulationB.Cylinder.snd_vertex_eq_zero_iff`, `TriangulationB.Cylinder.snd_vertex_eq_one_iff`:
  a vertex of the cylinder is at height `0` (at height `1`) exactly when it is a bottom (top)
  vertex.
* `TriangulationB.Cylinder.disjoint_range_bottom_top`,
  `TriangulationB.Cylinder.two_mul_numVertices_le`: bottom and top vertices are different, so the
  cylinder has at least twice as many vertices as `T`.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- Every point of a triangulated space is a point of a simplex all of whose barycentric
coordinates at that point are positive (its carrier). -/
theorem exists_toSingular_eq_pos (T : TriangulationB X) (x : X) :
    ∃ (d : ℕ) (s : T.Simplex d) (q : stdSimplex ℝ (Fin (d + 1))),
      (∀ i, 0 < q i) ∧ s.toSingular q = x := by
  classical
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
  obtain ⟨s', hs', hy'⟩ := Set.mem_iUnion₂.1 y.2
  set S : Finset (Fin T.numVertices) :=
    Finset.univ.filter fun i => (y : Fin T.numVertices → ℝ) i ≠ 0
  have hSs : S ⊆ s' := fun i hi =>
    AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hy' (Finset.mem_filter.1 hi).2
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∀ i, (y : Fin T.numVertices → ℝ) i = 0 := fun i => by
      by_contra hi
      have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      rw [h] at this
      exact absurd this (Finset.notMem_empty _)
    have h1 : ∑ i, (y : Fin T.numVertices → ℝ) i = 1 := hy'.1.2
    rw [Finset.sum_eq_zero fun i _ => h0 i] at h1
    exact zero_ne_one h1
  have hSmem : S ∈ T.faces := T.down_closed s' hs' S hSs hSne
  obtain ⟨d, hd⟩ : ∃ d, S.card = d + 1 := ⟨S.card - 1, (Nat.succ_pred_eq_of_pos hSne.card_pos).symm⟩
  let s : T.Simplex d := ⟨S, hSmem, hd⟩
  have hyS : (y : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s.1 :=
    ⟨hy'.1, fun i hi => by
      by_contra h
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
  obtain ⟨q, hq⟩ := s.mem_range_toSingular hyS
  refine ⟨d, s, q, fun j => ?_, hq⟩
  have h1 : (stdSimplex.map s.vertex q : Fin T.numVertices → ℝ) = y :=
    congrArg (fun z : T.complex.stdRealization => (z : Fin T.numVertices → ℝ))
      (T.toHomeomorph.injective hq)
  have h2 := congrFun h1 (s.vertex j)
  rw [s.map_vertex_apply] at h2
  have h3 : (y : Fin T.numVertices → ℝ) (s.vertex j) ≠ 0 :=
    (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem s.1 s.2.2 j)).2
  exact lt_of_le_of_ne (q.2.1 j) (by rw [h2]; exact h3.symm)


/-- The vertex `w` of a triangulation, as a `0`-simplex. -/
def vertexSimplex (W : TriangulationB X) (w : Fin W.numVertices) : W.Simplex 0 :=
  ⟨{w}, W.complex.singleton_mem w, Finset.card_singleton w⟩

/-- The singular simplex of a vertex is the point of that vertex. -/
theorem toSingular_vertexSimplex (W : TriangulationB X) (w : Fin W.numVertices)
    (p : stdSimplex ℝ (Fin 1)) :
    (W.vertexSimplex w).toSingular p = W.toHomeomorph (W.complex.vertex w) := by
  classical
  refine congrArg W.toHomeomorph (Subtype.ext (funext fun j => ?_))
  have hmem := AbstractSimplicialComplex.map_mem_closedFace (W.vertexSimplex w).vertex
    (s := ({w} : Finset (Fin W.numVertices))) (Finset.orderEmbOfFin_mem _ _) p
  show (stdSimplex.map (W.vertexSimplex w).vertex p : Fin W.numVertices → ℝ) j = _
  rw [AbstractSimplicialComplex.vertex_apply]
  by_cases hj : j = w
  · subst hj
    rw [if_pos rfl]
    have hsum := hmem.1.2
    rw [Finset.sum_eq_single j (fun i _ hi => hmem.2 i (by simpa using hi))
      (fun h => absurd (Finset.mem_univ _) h)] at hsum
    exact hsum
  · rw [if_neg hj]
    exact hmem.2 j (by simpa using hj)

/-- The unique point of the standard `0`-simplex has a positive coordinate. -/
theorem stdSimplex_fin_one_pos (p : stdSimplex ℝ (Fin 1)) (i : Fin 1) : 0 < p i := by
  have h := p.2.2
  rw [Fin.sum_univ_one] at h
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  exact lt_of_lt_of_eq one_pos h.symm

namespace Cylinder

variable {T : TriangulationB X}

/-- The bottom copy of a simplex of `T` lies at height `0`. -/
theorem snd_toSingular_map_bottom (C : T.Cylinder) {d : ℕ} (s : T.Simplex d)
    (p : stdSimplex ℝ (Fin (d + 1))) : ((s.map C.bottom C.bottom_mem).toSingular p).2 = 0 := by
  rw [C.toSingular_bottom]

/-- The top copy of a simplex of `T` lies at height `1`. -/
theorem snd_toSingular_map_top (C : T.Cylinder) {d : ℕ} (s : T.Simplex d)
    (p : stdSimplex ℝ (Fin (d + 1))) : ((s.map C.top C.top_mem).toSingular p).2 = 1 := by
  rw [C.toSingular_top]

/-- The bottom end of a triangulated cylinder carries exactly the triangulation `T`: a simplex
of the cylinder that has a point at height `0` with positive barycentric coordinates is the
bottom copy of a simplex of `T`. -/
theorem exists_eq_map_bottom (C : T.Cylinder) {e : ℕ} (t : C.toTriangulationB.Simplex e)
    (p : stdSimplex ℝ (Fin (e + 1))) (hp : ∀ i, 0 < p i) (h : (t.toSingular p).2 = 0) :
    ∃ s : T.Simplex e, t = s.map C.bottom C.bottom_mem := by
  obtain ⟨d, s, q, hq, hx⟩ := T.exists_toSingular_eq_pos (t.toSingular p).1
  have h1 : t.toSingular p = (s.map C.bottom C.bottom_mem).toSingular q := by
    rw [C.toSingular_bottom, hx, ← h]
  have h2 := Simplex.coe_eq_of_toSingular_eq hp hq h1
  have hde : e = d := by
    have := congrArg Finset.card h2
    rw [t.2.2, (s.map C.bottom C.bottom_mem).2.2] at this
    omega
  subst hde
  exact ⟨s, Subtype.ext h2⟩

/-- The top end of a triangulated cylinder carries exactly the triangulation `T`. -/
theorem exists_eq_map_top (C : T.Cylinder) {e : ℕ} (t : C.toTriangulationB.Simplex e)
    (p : stdSimplex ℝ (Fin (e + 1))) (hp : ∀ i, 0 < p i) (h : (t.toSingular p).2 = 1) :
    ∃ s : T.Simplex e, t = s.map C.top C.top_mem := by
  obtain ⟨d, s, q, hq, hx⟩ := T.exists_toSingular_eq_pos (t.toSingular p).1
  have h1 : t.toSingular p = (s.map C.top C.top_mem).toSingular q := by
    rw [C.toSingular_top, hx, ← h]
  have h2 := Simplex.coe_eq_of_toSingular_eq hp hq h1
  have hde : e = d := by
    have := congrArg Finset.card h2
    rw [t.2.2, (s.map C.top C.top_mem).2.2] at this
    omega
  subst hde
  exact ⟨s, Subtype.ext h2⟩


/-- A vertex of a triangulated cylinder lies at height `0` exactly when it is the bottom copy
of a vertex of `T`. -/
theorem snd_vertex_eq_zero_iff (C : T.Cylinder) (w : Fin C.toTriangulationB.numVertices) :
    (C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex w)).2 = 0 ↔
      w ∈ Set.range C.bottom := by
  let p : stdSimplex ℝ (Fin 1) := stdSimplex.vertex 0
  rw [← C.toTriangulationB.toSingular_vertexSimplex w p]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := C.exists_eq_map_bottom (C.toTriangulationB.vertexSimplex w) p
      (stdSimplex_fin_one_pos p) h
    have h1 : ({w} : Finset (Fin C.toTriangulationB.numVertices)) =
        s.1.map C.bottom.toEmbedding := congrArg Subtype.val hs
    have h2 : w ∈ s.1.map C.bottom.toEmbedding := h1 ▸ Finset.mem_singleton_self w
    obtain ⟨v, -, hv⟩ := Finset.mem_map.1 h2
    exact ⟨v, hv⟩
  · rintro ⟨v, rfl⟩
    have h1 : C.toTriangulationB.vertexSimplex (C.bottom v) =
        (T.vertexSimplex v).map C.bottom C.bottom_mem := Subtype.ext (by
      show ({C.bottom v} : Finset _) = Finset.map C.bottom.toEmbedding {v}
      rw [Finset.map_singleton]
      rfl)
    rw [h1]
    exact C.snd_toSingular_map_bottom _ _

/-- A vertex of a triangulated cylinder lies at height `1` exactly when it is the top copy of a
vertex of `T`. -/
theorem snd_vertex_eq_one_iff (C : T.Cylinder) (w : Fin C.toTriangulationB.numVertices) :
    (C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex w)).2 = 1 ↔
      w ∈ Set.range C.top := by
  let p : stdSimplex ℝ (Fin 1) := stdSimplex.vertex 0
  rw [← C.toTriangulationB.toSingular_vertexSimplex w p]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := C.exists_eq_map_top (C.toTriangulationB.vertexSimplex w) p
      (stdSimplex_fin_one_pos p) h
    have h1 : ({w} : Finset (Fin C.toTriangulationB.numVertices)) =
        s.1.map C.top.toEmbedding := congrArg Subtype.val hs
    have h2 : w ∈ s.1.map C.top.toEmbedding := h1 ▸ Finset.mem_singleton_self w
    obtain ⟨v, -, hv⟩ := Finset.mem_map.1 h2
    exact ⟨v, hv⟩
  · rintro ⟨v, rfl⟩
    have h1 : C.toTriangulationB.vertexSimplex (C.top v) =
        (T.vertexSimplex v).map C.top C.top_mem := Subtype.ext (by
      show ({C.top v} : Finset _) = Finset.map C.top.toEmbedding {v}
      rw [Finset.map_singleton]
      rfl)
    rw [h1]
    exact C.snd_toSingular_map_top _ _

/-- No vertex of a triangulated cylinder is both a bottom and a top vertex. -/
theorem disjoint_range_bottom_top (C : T.Cylinder) :
    Disjoint (Set.range C.bottom) (Set.range C.top) := by
  rw [Set.disjoint_left]
  intro w hb ht
  have h0 := (C.snd_vertex_eq_zero_iff w).2 hb
  have h1 := (C.snd_vertex_eq_one_iff w).2 ht
  exact zero_ne_one (h0.symm.trans h1)

/-- A triangulated cylinder over `T` has at least twice as many vertices as `T`. -/
theorem two_mul_numVertices_le (C : T.Cylinder) :
    2 * T.numVertices ≤ C.toTriangulationB.numVertices := by
  classical
  have hdisj : Disjoint (Finset.univ.map C.bottom.toEmbedding)
      (Finset.univ.map C.top.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro w hb ht
    obtain ⟨v, -, hv⟩ := Finset.mem_map.1 hb
    obtain ⟨v', -, hv'⟩ := Finset.mem_map.1 ht
    exact Set.disjoint_left.1 C.disjoint_range_bottom_top ⟨v, hv⟩ ⟨v', hv'⟩
  have h := Finset.card_le_univ
    (Finset.univ.map C.bottom.toEmbedding ∪ Finset.univ.map C.top.toEmbedding)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin] at h
  omega

end Cylinder

end TriangulationB
