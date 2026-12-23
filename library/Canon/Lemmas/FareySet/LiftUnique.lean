/-
Uniqueness of the lifts of the faces of an ideal triangulation to the universal cover, and of
the triangulation of the surface under it.
-/
import Canon.Lemmas.FareySet.Faces
import Canon.Lemmas.FareySet.LiftRigid

/-!
# The lifts of the faces of an ideal triangulation are unique

An ideal triangulation `T : FareySet.IdealTriangulation G p cusp ι` is recorded in the universal
cover `p : E → S` of the surface: its last law gives an ideal triangulation `T₀` of `S`, a map
`π` of the corners of the lifted faces onto the corners of the faces of `T₀`, and for every
corner `(v, x, y)` a continuous lift to `E` of the characteristic map of the face under it,
which runs into the cusps `v`, `x`, `y` at the three vertices of the triangle.

This file shows that nothing in this is a choice, beyond the triangulation `T₀` itself, which is
determined up to a homeomorphism of `S` that lifts to `E`, commutes there with the deck
transformations and respects the cusps:

* a continuous map of the ideal triangle to `E` runs into at most one cusp at each vertex;
* two lifts of one map which run into the same cusps at two vertices are equal, so the lift of
  the face under a corner is unique;
* two triangulations of `S` of which `T` is the lift, with their maps of corners, differ by a
  homeomorphism of `S` with a lift to `E` as above.

## Main statements

* `FareySet.IdealTriangulation.eq_of_tendsto_vertexFilter`: a map runs into one cusp at a vertex.
* `FareySet.IdealTriangulation.lift_eq_of_tendsto_cusp`: a lift is determined by two of its
  cusps.
* `FareySet.IdealTriangulation.lift_smul`: the translate of a lift is the lift at the translated
  corner.
* `FareySet.IdealTriangulation.exists_lift_mem_range`: the lifted faces cover the universal
  cover.
* `FareySet.IdealTriangulation.exists_lift_tendsto_cusp`: every cusp is approached by a lifted
  face.
* `FareySet.IdealTriangulation.exists_homeomorph_lift`: the triangulation of the surface under
  an ideal triangulation is unique up to a homeomorphism which lifts to the universal cover,
  commutes with the deck transformations and respects the cusps.
-/

open Filter Topology Surface

namespace FareySet

namespace IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The neighbourhoods of a vertex of the ideal triangle form a proper filter. -/
theorem neBot_vertexFilter (j : Fin 3) : (vertexFilter j).NeBot :=
  neBot_comap_coord j

/-- A map of the ideal triangle to the universal cover runs into at most one cusp at each
vertex. -/
theorem eq_of_tendsto_vertexFilter (T : IdealTriangulation G p cusp ι) {L : idealTriangle → E}
    {k : Fin 3} {v w : C} (hv : Tendsto L (vertexFilter k) (cusp v))
    (hw : Tendsto L (vertexFilter k) (cusp w)) : v = w := by
  by_contra hvw
  have := neBot_vertexFilter k
  exact hv.not_tendsto (T.disjoint_cusp v w hvw) hw

/-- **A lift of a face is determined by two of its cusps.**  Two continuous maps of the ideal
triangle to the universal cover with the same projection to the surface, which run into the same
cusp at the vertex `k` and into the same cusp, another one, at the vertex `k + 1`, are equal. -/
theorem lift_eq_of_tendsto_cusp (T : IdealTriangulation G p cusp ι) {L L' : idealTriangle → E}
    (hL : Continuous L) (hL' : Continuous L') (hLL' : ∀ z, p (L z) = p (L' z)) {k : Fin 3}
    {v x : C} (hvx : v ≠ x) (hv : Tendsto L (vertexFilter k) (cusp v))
    (hv' : Tendsto L' (vertexFilter k) (cusp v)) (hx : Tendsto L (vertexFilter (k + 1)) (cusp x))
    (hx' : Tendsto L' (vertexFilter (k + 1)) (cusp x)) : L = L' :=
  FareySet.lift_eq_of_tendsto_cusp T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp
    T.eq_one_of_smul_eq hL hL' hLL' hvx hv hv' hx hx'

/-- **The deck transformations permute the lifts of the faces as they permute the corners.**
Let the lifted faces of `T` modulo the group be the faces of the ideal triangulation `T₀` of the
surface, through the map `π` of corners.  If `L` is a lift of the face under the corner
`(v, x, y)` which runs into the cusps `v`, `x`, `y` at the vertices of the triangle, then its
translate by an element `g` of the group is a lift of the face under the corner
`(g • v, g • x, g • y)`, the same face, which runs into the cusps `g • v`, `g • x`, `g • y`. -/
theorem lift_smul (T : IdealTriangulation G p cusp ι) {n : ℕ}
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (g : G) {v x y : C} (h : IsCorner T.label v x y) {L : idealTriangle → E} (hL : Continuous L)
    (hp : ∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z)
    (tv : Tendsto L (vertexFilter (π (v, x, y)).2) (cusp v))
    (tx : Tendsto L (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x))
    (ty : Tendsto L (vertexFilter ((π (v, x, y)).2 + 2)) (cusp y)) :
    Continuous (fun z => g • L z) ∧
      (∀ z, p (g • L z) = T₀.faceMap (π (g • v, g • x, g • y)).1 z) ∧
      Tendsto (fun z => g • L z) (vertexFilter (π (g • v, g • x, g • y)).2) (cusp (g • v)) ∧
      Tendsto (fun z => g • L z) (vertexFilter ((π (g • v, g • x, g • y)).2 + 1))
        (cusp (g • x)) ∧
      Tendsto (fun z => g • L z) (vertexFilter ((π (g • v, g • x, g • y)).2 + 2))
        (cusp (g • y)) := by
  have hg : IsCorner T.label (g • v) (g • x) (g • y) := by
    have := T.isFareyAction
    exact isCorner_smul T.label_smul g h
  have e : π (g • v, g • x, g • y) = π (v, x, y) :=
    ((h4 v x y _ _ _ h hg).mpr ⟨g, rfl⟩).symm
  have hcs := T.isQuotientCoveringMap.toContinuousConstSMul
  have hmap : ∀ {l : Filter idealTriangle} {c : C}, Tendsto L l (cusp c) →
      Tendsto (fun z => g • L z) l (cusp (g • c)) := by
    intro l c ht
    rw [← T.map_smul_cusp]
    exact tendsto_map.comp ht
  rw [e]
  exact ⟨hL.const_smul g, fun z => by rw [T.isQuotientCoveringMap.map_smul, hp], hmap tv,
    hmap tx, hmap ty⟩

/-- **The lifted faces cover the universal cover.**  Let `T` be the lift of the ideal
triangulation `T₀` of the surface through the map `π` of corners, every corner having a lift of
the face under it which runs into its three cusps.  Then every point of the universal cover lies
on the lift of a face at some corner of `T`. -/
theorem exists_lift_mem_range (T : IdealTriangulation G p cusp ι) {n : ℕ}
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3)
    (h3 : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (h5 : ∀ v x y : C, IsCorner T.label v x y → ∃ L : idealTriangle → E, Continuous L ∧
      (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
      Tendsto L (vertexFilter (π (v, x, y)).2) (cusp v) ∧
      Tendsto L (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x) ∧
      Tendsto L (vertexFilter ((π (v, x, y)).2 + 2)) (cusp y))
    (e : E) :
    ∃ (v x y : C) (L : idealTriangle → E), IsCorner T.label v x y ∧ Continuous L ∧
      (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
      Tendsto L (vertexFilter (π (v, x, y)).2) (cusp v) ∧
      Tendsto L (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x) ∧
      Tendsto L (vertexFilter ((π (v, x, y)).2 + 2)) (cusp y) ∧ e ∈ Set.range L := by
  obtain ⟨f, z, hz⟩ := T₀.exists_faceMap_eq (p e)
  obtain ⟨v, x, y, h, hπ⟩ := h3 (f, 0)
  obtain ⟨L, hL, hp, tv, tx, ty⟩ := h5 v x y h
  have hpe : p e = p (L z) := by rw [hp, hπ, hz]
  obtain ⟨g, hg⟩ := T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp hpe
  have hg' : g • L z = e := hg
  have hgc : IsCorner T.label (g • v) (g • x) (g • y) := by
    have := T.isFareyAction
    exact isCorner_smul T.label_smul g h
  obtain ⟨c1, c2, c3, c4, c5⟩ := T.lift_smul T₀ π h4 g h hL hp tv tx ty
  exact ⟨g • v, g • x, g • y, fun z => g • L z, hgc, c1, c2, c3, c4, c5, z, hg'⟩

/-- **Every cusp is approached by a lifted face.**  Let `T` be the lift of the ideal
triangulation `T₀` of the surface through the map `π` of corners, every corner having a lift of
the face under it which runs into its three cusps.  Then for every cusp `c` there is a lift of a
face of `T₀` which runs into `c` at one of the vertices of the triangle. -/
theorem exists_lift_tendsto_cusp (T : IdealTriangulation G p cusp ι) {n : ℕ}
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3)
    (h5 : ∀ v x y : C, IsCorner T.label v x y → ∃ L : idealTriangle → E, Continuous L ∧
      (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
      Tendsto L (vertexFilter (π (v, x, y)).2) (cusp v) ∧
      Tendsto L (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x) ∧
      Tendsto L (vertexFilter ((π (v, x, y)).2 + 2)) (cusp y))
    (c : C) :
    ∃ (f : Fin n) (k : Fin 3) (L : idealTriangle → E), Continuous L ∧
      (∀ z, p (L z) = T₀.faceMap f z) ∧ Tendsto L (vertexFilter k) (cusp c) := by
  obtain ⟨v, x, y, h, hc⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
    T.exists_crosses T.exists_three c
  obtain ⟨L, hL, hp, tv, tx, ty⟩ := h5 v x y h
  rcases hc with rfl | rfl | rfl
  · exact ⟨_, _, L, hL, hp, tv⟩
  · exact ⟨_, _, L, hL, hp, tx⟩
  · exact ⟨_, _, L, hL, hp, ty⟩

/-- **The triangulation of the surface under an ideal triangulation is unique up to a
homeomorphism which lifts to the universal cover and respects the cusps.**  Let `T` be the lift
of the ideal triangulation `T₀` of the surface `S` through the map `π` of corners, and also of
the ideal triangulation `T₀'` of `S` through the map `π'`: in both cases the four properties of
a map of corners hold, and every corner `(v, x, y)` has a continuous lift of the face under it
which runs into the cusps `v`, `x`, `y` at the vertices of the triangle.

Then there are homeomorphisms `Φ` of `S` and `Φ'` of the universal cover `E` with
`p ∘ Φ' = Φ ∘ p`, such that `Φ'` commutes with the deck transformations, `Φ` maps the edge of
index `i` of `T₀` onto the edge of index `i` of `T₀'` and the face of `T₀` under a corner onto
the face of `T₀'` under the same corner, and `Φ'` carries every lift of a face of `T₀` which
runs into the cusps `v` and `x` of a corner `(v, x, y)` to a map which runs into the cusps `v`,
`x`, `y`. -/
theorem exists_homeomorph_lift (T : IdealTriangulation G p cusp ι) {n n' : ℕ}
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) (T₀' : Surface.IdealTriangulation S (Fin n') ι)
    (π : C × C × C → Fin n × Fin 3) (π' : C × C × C → Fin n' × Fin 3)
    (h1 : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner T.label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (h5 : ∀ v x y : C, IsCorner T.label v x y → ∃ L : idealTriangle → E, Continuous L ∧
      (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
      Tendsto L (vertexFilter (π (v, x, y)).2) (cusp v) ∧
      Tendsto L (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x) ∧
      Tendsto L (vertexFilter ((π (v, x, y)).2 + 2)) (cusp y))
    (h1' : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (T₀'.side (π' (v, x, y)).1 (π' (v, x, y)).2))
    (h2' : ∀ v x y : C, IsCorner T.label v x y →
      π' (x, y, v) = ((π' (v, x, y)).1, (π' (v, x, y)).2 + 1))
    (h3' : ∀ c : Fin n' × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π' (v, x, y) = c)
    (h4' : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π' (v, x, y) = π' (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (h5' : ∀ v x y : C, IsCorner T.label v x y → ∃ L : idealTriangle → E, Continuous L ∧
      (∀ z, p (L z) = T₀'.faceMap (π' (v, x, y)).1 z) ∧
      Tendsto L (vertexFilter (π' (v, x, y)).2) (cusp v) ∧
      Tendsto L (vertexFilter ((π' (v, x, y)).2 + 1)) (cusp x) ∧
      Tendsto L (vertexFilter ((π' (v, x, y)).2 + 2)) (cusp y)) :
    ∃ (Φ : S ≃ₜ S) (Φ' : E ≃ₜ E),
      (∀ e, p (Φ' e) = Φ (p e)) ∧ (∀ (g : G) (e : E), Φ' (g • e) = g • Φ' e) ∧
      (∀ i : ι, Φ '' T₀.edgeSet i = T₀'.edgeSet i) ∧
      ∀ v x y : C, IsCorner T.label v x y →
        Φ '' T₀.faceSet (π (v, x, y)).1 = T₀'.faceSet (π' (v, x, y)).1 ∧
        ∀ L : idealTriangle → E, Continuous L → (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) →
          Tendsto L (vertexFilter (π (v, x, y)).2) (cusp v) →
          Tendsto L (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x) →
          Tendsto (fun z => Φ' (L z)) (vertexFilter (π (v, x, y)).2) (cusp v) ∧
            Tendsto (fun z => Φ' (L z)) (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x) ∧
            Tendsto (fun z => Φ' (L z)) (vertexFilter ((π (v, x, y)).2 + 2)) (cusp y) :=
  have := T.isFareyAction
  exists_homeomorph_lift_of_corner_maps T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp
    T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp T.label_smul
    T.label_eq_none_of_isDiag T.not_crosses T.finite_crosses T.exists_crosses T₀ T₀' π π' h1 h2
    h3 h4 h5 h1' h2' h3' h4' h5'

end IdealTriangulation

end FareySet
