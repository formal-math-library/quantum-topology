/-
The surface under a lifted triangulation: corner numbers, adjacency matrix and boundary edges.
-/
import Canon.Lemmas.FareySet.SurfaceBoundary
import Canon.Lemmas.FareySet.SurfaceUnique

/-!
# What a lifted triangulation says about the surface under it

Let the ideal triangulation `T` on a Farey set be the lift of an ideal triangulation `T₀` of a
space through a map `π` of the corners, in the sense of the four clauses of
`FareySet.IdealTriangulation.HasCornerMap`: any triangulated space under the labelled pairs,
not only the one glued from the lifted faces.  Then the combinatorics of `T₀` are read off `T`.

* `FareySet.IdealTriangulation.cornerCount_eq_ncard_of_corner_map`: the corner numbers of `T` are
  the numbers of corners of the faces of `T₀` between two edges.
* `FareySet.IdealTriangulation.adjacency_eq_edgeForm_of_corner_map`: the adjacency matrix of `T`
  is the matrix of the edge form of the table of sides of `T₀`.
* `FareySet.IdealTriangulation.forall_exists_sbtw_iff_not_isBoundaryEdge_of_corner_map`: an edge
  has cusps on both sides of its lifts exactly when it is not a boundary edge of `T₀`.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The corner numbers of the surface under a lift.  Let the ideal triangulation `T` be the lift
of the ideal triangulation `T₀` of a space through the corner map `π`, in the sense of the four
clauses of `FareySet.IdealTriangulation.HasCornerMap`.  Then the number of corners of `T`
between the edges `i` and `j` is the number of corners `(f, k)` of the faces of `T₀` with the
side `k` of `f` on the edge `i` and the side `k + 2` on the edge `j`. -/
theorem cornerCount_eq_ncard_of_corner_map (T : IdealTriangulation G p cusp ι)
    {S : Type*} [TopologicalSpace S] {n : ℕ} (T₀ : Surface.IdealTriangulation S (Fin n) ι)
    (π : C × C × C → Fin n × Fin 3)
    (h1 : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner T.label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (i j : ι) :
    T.cornerCount i j =
      {c : Fin n × Fin 3 | T₀.side c.1 c.2 = i ∧ T₀.side c.1 (c.2 + 2) = j}.ncard := by
  -- a corner between `i` and `j` is a corner, and its image lies between `i` and `j`
  have hcor : ∀ {p : C × C × C}, p ∈ T.cornerSet i j → IsCorner T.label p.1 p.2.1 p.2.2 := by
    rintro ⟨v, x, y⟩ ⟨hs, hi, hj, he⟩
    exact ⟨hs, by rw [hi]; rfl, he, by rw [Sym2.eq_swap, hj]; rfl⟩
  have hmem : ∀ {p : C × C × C}, p ∈ T.cornerSet i j →
      T₀.side (π p).1 (π p).2 = i ∧ T₀.side (π p).1 ((π p).2 + 2) = j := by
    rintro ⟨v, x, y⟩ hp
    have hc := hcor hp
    obtain ⟨-, hi, hj, -⟩ := hp
    refine ⟨Option.some_injective _ ((h1 v x y hc).symm.trans hi), ?_⟩
    have e : π (y, v, x) = ((π (v, x, y)).1, (π (v, x, y)).2 + 2) := by
      rw [h2 x y v hc.rotate, h2 v x y hc, add_assoc]
      rfl
    have hl := h1 y v x hc.rotate.rotate
    rw [e, Sym2.eq_swap] at hl
    exact Option.some_injective _ (hl.symm.trans hj)
  unfold cornerCount
  refine Set.ncard_congr (fun _ hq => π hq.choose) ?_ ?_ ?_
  · intro q hq
    exact hmem hq.choose_spec.1
  · intro q q' hq hq' he
    obtain ⟨hp, hpq⟩ := hq.choose_spec
    obtain ⟨hp', hpq'⟩ := hq'.choose_spec
    obtain ⟨g, hg⟩ := (h4 _ _ _ _ _ _ (hcor hp) (hcor hp')).mp he
    rw [← hpq, ← hpq']
    exact (Quotient.sound (s := MulAction.orbitRel G (C × C × C)) ⟨g, hg⟩).symm
  · rintro c ⟨hci, hcj⟩
    obtain ⟨v, x, y, hc, rfl⟩ := h3 c
    have hp : (v, x, y) ∈ T.cornerSet i j := by
      refine ⟨hc.1, by rw [h1 v x y hc, hci], ?_, hc.2.2.1⟩
      have e : π (y, v, x) = ((π (v, x, y)).1, (π (v, x, y)).2 + 2) := by
        rw [h2 x y v hc.rotate, h2 v x y hc, add_assoc]
        rfl
      have hl := h1 y v x hc.rotate.rotate
      rw [e, hcj, Sym2.eq_swap] at hl
      exact hl
    have hq : Quotient.mk (MulAction.orbitRel G (C × C × C)) (v, x, y) ∈
        (fun p : C × C × C => Quotient.mk (MulAction.orbitRel G (C × C × C)) p) ''
          T.cornerSet i j := ⟨_, hp, rfl⟩
    refine ⟨_, hq, ?_⟩
    obtain ⟨hp', hpq'⟩ := hq.choose_spec
    obtain ⟨g, hg⟩ := Quotient.exact hpq'
    exact ((h4 _ _ _ _ _ _ hc (hcor hp')).mpr ⟨g, hg⟩).symm

/-- The adjacency matrix of the surface under a lift: for a lift `T` of the ideal triangulation
`T₀` through the corner map `π`, the adjacency matrix of `T` is the matrix of the edge form of
the table of sides of `T₀`. -/
theorem adjacency_eq_edgeForm_of_corner_map [DecidableEq ι] (T : IdealTriangulation G p cusp ι)
    {S : Type*} [TopologicalSpace S] {n : ℕ} (T₀ : Surface.IdealTriangulation S (Fin n) ι)
    (π : C × C × C → Fin n × Fin 3)
    (h1 : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner T.label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (i j : ι) :
    T.adjacency i j = Surface.edgeForm T₀.side (Pi.single i 1) (Pi.single j 1) := by
  rw [adjacency, T.cornerCount_eq_ncard_of_corner_map T₀ π h1 h2 h3 h4,
    T.cornerCount_eq_ncard_of_corner_map T₀ π h1 h2 h3 h4, Surface.edgeForm_single_eq_ncard_sub]

/-- Inner edges and boundary edges of the surface under a lift.  Let the ideal triangulation `T`
be the lift of the ideal triangulation `T₀` of a space through the corner map `π`, in the sense
of the four clauses of `FareySet.IdealTriangulation.HasCornerMap`.  Then an edge of `T` has
cusps on both sides of each of its lifts exactly when it is not a boundary edge of `T₀`. -/
theorem forall_exists_sbtw_iff_not_isBoundaryEdge_of_corner_map (T : IdealTriangulation G p cusp ι)
    {S : Type*} [TopologicalSpace S] {n : ℕ} (T₀ : Surface.IdealTriangulation S (Fin n) ι)
    (π : C × C × C → Fin n × Fin 3)
    (h1 : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner T.label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (i : ι) :
    (∀ a b : C, T.label s(a, b) = some i → ∃ c : C, sbtw a c b) ↔ ¬ T₀.IsBoundaryEdge i := by
  have := T.isFareyAction
  have hcor : ∀ {v x y : C}, (v, x, y) ∈ T.faceCorners → IsCorner T.label v x y :=
    fun h => T.mem_faceCorners_iff.mp h
  have hcor' : ∀ {i j : ι} {p : C × C × C}, p ∈ T.cornerSet i j →
      IsCorner T.label p.1 p.2.1 p.2.2 := fun {i j p} h => hcor ⟨i, j, h⟩
  refine T.forall_exists_sbtw_iff_not_isBoundaryEdge (side := T₀.side)
    (T₀.congr T₀.toHomeomorph.symm) π rfl ?_ ?_ ?_ ?_ i
  · rintro i j ⟨v, x, y⟩ hp
    have hc := hcor' hp
    have hm := T.mem_cornerSet_iff.mp hp
    refine ⟨Option.some_injective _ ((h1 v x y hc).symm.trans hm.2.1), ?_⟩
    have e : π (y, v, x) = ((π (v, x, y)).1, (π (v, x, y)).2 + 2) := by
      rw [h2 x y v hc.rotate, h2 v x y hc, add_assoc]
      rfl
    have hl := h1 y v x hc.rotate.rotate
    rw [e, Sym2.eq_swap, hm.2.2.1] at hl
    exact (Option.some_injective _ hl).symm
  · rintro i j ⟨v, x, y⟩ g hp
    have hc := hcor' hp
    have hc' : IsCorner T.label (g • v) (g • x) (g • y) :=
      hcor ((T.smul_mem_faceCorners_iff g (q := (v, x, y))).mpr ⟨i, j, hp⟩)
    exact ((h4 v x y _ _ _ hc hc').mpr ⟨g, rfl⟩).symm
  · intro c
    obtain ⟨v, x, y, hc, hπ⟩ := h3 c
    obtain ⟨i, j, hp⟩ := T.mem_faceCorners_iff.mpr hc
    exact ⟨i, j, (v, x, y), hp, hπ⟩
  · rintro i j i' j' ⟨v, x, y⟩ ⟨v', x', y'⟩ hp hp' he
    exact (h4 v x y v' x' y' (hcor' hp) (hcor' hp')).mp he

end IdealTriangulation

end FareySet
