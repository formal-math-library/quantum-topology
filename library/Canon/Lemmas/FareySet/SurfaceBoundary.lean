import Canon.Lemmas.FareySet.SurfaceQuotient

/-!
# The boundary edges of the surface glued from an ideal triangulation

An ideal triangulation `T` on a Farey set covers the ideal triangulation of the surface glued
from finitely many triangles (`FareySet.IdealTriangulation.exists_surface_lift`).  This file
compares the two descriptions of the boundary.  An edge of the glued triangulation is a boundary
edge when it is a side of a triangle only once (`Surface.IdealTriangulation.IsBoundaryEdge`); an
edge of `T` lies in the boundary when a lift of it has no cusp on one of its sides.

A lift `{a, b}` of an edge with cusps on both sides has a face on each side, and no element of
the group maps the corner `(a, b, y)` of the one to the corner `(b, a, z)` of the other, since it
would exchange `a` and `b`; so the edge is a side of two triangles.  Conversely two corners whose
first sides are lifts of the same edge and which are not in one orbit differ by an element of
the group that exchanges the ends of the first side, and then the lift has a face, hence a cusp,
on each side.

## Main results

* `FareySet.IdealTriangulation.forall_exists_sbtw_iff_not_isBoundaryEdge`: for a map from the
  corners of the lifted triangulation onto the corners of the triangles that keeps the indices of
  the sides, is invariant under the group and identifies only corners in one orbit, every lift
  of an edge has cusps on both sides exactly when the edge is not a boundary edge of the glued
  triangulation.
* `FareySet.IdealTriangulation.exists_surface_lift_isBoundaryEdge`: the glued surface of
  `exists_surface_lift` has this property.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*}
variable (T : IdealTriangulation G p cusp ι)

/-- Inner edges and boundary edges.  Let `π` map the corners of the lifted triangulation onto
the corners of the triangles of a table `side`, keeping the indices of the sides, invariant
under the group and identifying two corners only when an element of the group maps one to the
other.  Then every lift of the edge `i` has a cusp strictly between its ends, in both
directions, exactly when `i` is not a boundary edge of an ideal triangulation `T₀` with the
table `side`: when it is not a side of exactly one triangle, and of that triangle only once. -/
theorem forall_exists_sbtw_iff_not_isBoundaryEdge {n : ℕ} {side : Fin n → Fin 3 → ι}
    (T₀ : Surface.IdealTriangulation (Surface.IdealRealization side) (Fin n) ι)
    (π : C × C × C → Fin n × Fin 3) (hside : T₀.side = side)
    (hπ : ∀ i j p, p ∈ T.cornerSet i j →
      side (π p).1 (π p).2 = i ∧ side (π p).1 ((π p).2 + 2) = j)
    (hinv : ∀ i j p (g : G), p ∈ T.cornerSet i j → π (g • p) = π p)
    (hsurj : ∀ c, ∃ i j, ∃ p ∈ T.cornerSet i j, π p = c)
    (hinj : ∀ i j i' j' p p', p ∈ T.cornerSet i j → p' ∈ T.cornerSet i' j' → π p = π p' →
      ∃ g : G, g • p = p')
    (i : ι) :
    (∀ a b : C, T.label s(a, b) = some i → ∃ c : C, sbtw a c b) ↔ ¬ T₀.IsBoundaryEdge i := by
  have hP : ∀ v x y, (v, x, y) ∈ T.faceCorners → T.label s(v, x) = some i →
      side (π (v, x, y)).1 (π (v, x, y)).2 = i := by
    rintro v x y ⟨i', j', hc⟩ hl
    have hi' : i' = i := Option.some.inj ((T.mem_cornerSet_iff.mp hc).2.1.symm.trans hl)
    subst hi'
    exact (hπ _ _ _ hc).1
  constructor
  · intro hin hb
    obtain ⟨v, x, y, hc, hl⟩ := T.exists_mem_faceCorners_label i
    obtain ⟨c, hcx⟩ := hin v x hl
    have hedge : T.IsEdge s(v, x) := T.isEdge_of_label_eq_some hl
    obtain ⟨z, hz, h1, h2⟩ := T.exists_face hedge hcx
    have hl' : T.label s(x, v) = some i := by rwa [Sym2.eq_swap]
    have hc' : (x, v, z) ∈ T.faceCorners :=
      T.mem_faceCorners_iff.mpr ⟨hz.cyclic_right, by rwa [Sym2.eq_swap], h1, h2⟩
    have hpp : π (v, x, y) = π (x, v, z) := by
      refine hb.unique ?_ ?_
      · rw [hside]
        exact hP v x y hc hl
      · rw [hside]
        exact hP x v z hc' hl'
    obtain ⟨i₁, j₁, hc₁⟩ := hc
    obtain ⟨i₂, j₂, hc₂⟩ := hc'
    obtain ⟨g, hg⟩ := hinj _ _ _ _ _ _ hc₁ hc₂ hpp
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk.injEq, Prod.mk.injEq] at hg
    have hg1 : g = 1 := eq_one_of_map_smul_eq (s := s(v, x)) (by simpa using hedge.ne) (by
      rw [Sym2.map_mk, hg.1, hg.2.1, Sym2.eq_swap])
    rw [hg1, one_smul] at hg
    exact hedge.ne hg.1
  · intro hnb
    by_contra hnin
    apply hnb
    obtain ⟨v, x, y, hc, hl⟩ := T.exists_mem_faceCorners_label i
    refine ⟨π (v, x, y), ?_, ?_⟩
    · change T₀.side _ _ = i
      rw [hside]
      exact hP v x y hc hl
    · intro p₁ hp₁
      change T₀.side _ _ = i at hp₁
      rw [hside] at hp₁
      obtain ⟨i', j', ⟨v', x', y'⟩, hq, rfl⟩ := hsurj p₁
      have hi' : i' = i := (hπ _ _ _ hq).1.symm.trans hp₁
      subst hi'
      have hl' : T.label s(v', x') = some i' := (T.mem_cornerSet_iff.mp hq).2.1
      have hc' : (v', x', y') ∈ T.faceCorners := ⟨_, _, hq⟩
      obtain ⟨g, hg | hg⟩ := T.exists_smul_of_label_eq hc hc' hl hl'
      · obtain ⟨i₁, j₁, hc₁⟩ := hc
        rw [← hg]
        exact hinv _ _ _ g hc₁
      · exfalso
        apply hnin
        have h1 : g • (v, x, y) ∈ T.faceCorners := (T.smul_mem_faceCorners_iff g).mpr hc
        rw [Prod.smul_mk, Prod.smul_mk, hg.1, hg.2] at h1
        have hs1 : sbtw x' v' (g • y) := (T.mem_faceCorners_iff.mp h1).1
        have hs2 : sbtw v' x' y' := (T.mem_faceCorners_iff.mp hc').1
        intro a b hab
        obtain ⟨k, hk | hk⟩ := T.exists_smul_eq_mk hl' hab
        · refine ⟨k • (g • y), ?_⟩
          rw [← hk.1, ← hk.2]
          exact (sbtw_smul_iff k).mpr hs1.cyclic_left
        · refine ⟨k • y', ?_⟩
          rw [← hk.1, ← hk.2]
          exact (sbtw_smul_iff k).mpr hs2.cyclic_left

/-- The surface glued from an ideal triangulation with finitely many edges, with its boundary:
the labelling `side`, the ideal triangulation `T₀` of `Surface.IdealRealization side` and the
map `π` of corners are those of `exists_surface_lift`, and an edge is not a boundary edge of
`T₀` exactly when every lift of it has a cusp strictly between its ends, in both directions. -/
theorem exists_surface_lift_isBoundaryEdge [Finite ι] [DecidableEq ι] :
    ∃ (n : ℕ) (side : Fin n → Fin 3 → ι)
      (T₀ : Surface.IdealTriangulation (Surface.IdealRealization side) (Fin n) ι)
      (π : C × C × C → Fin n × Fin 3),
      T₀.side = side ∧
      (∀ i j, T.adjacency i j = Surface.edgeForm side (Pi.single i 1) (Pi.single j 1)) ∧
      (∀ i j p, p ∈ T.cornerSet i j →
        side (π p).1 (π p).2 = i ∧ side (π p).1 ((π p).2 + 2) = j) ∧
      (∀ i j p (g : G), p ∈ T.cornerSet i j → π (g • p) = π p) ∧
      (∀ c, ∃ i j, ∃ p ∈ T.cornerSet i j, π p = c) ∧
      (∀ i j i' j' p p', p ∈ T.cornerSet i j → p' ∈ T.cornerSet i' j' → π p = π p' →
        ∃ g : G, g • p = p') ∧
      ∀ i, (∀ a b : C, T.label s(a, b) = some i → ∃ c : C, sbtw a c b) ↔
        ¬ T₀.IsBoundaryEdge i := by
  obtain ⟨n, side, T₀, π, hside, hadj, hπ, hinv, -, hsurj, hinj, -⟩ := T.exists_surface_lift
  exact ⟨n, side, T₀, π, hside, hadj, hπ, hinv, hsurj, hinj,
    T.forall_exists_sbtw_iff_not_isBoundaryEdge T₀ π hside hπ hinv hsurj hinj⟩

end IdealTriangulation

end FareySet
