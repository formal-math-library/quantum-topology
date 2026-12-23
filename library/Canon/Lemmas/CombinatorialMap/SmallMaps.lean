import Canon.Lemmas.CombinatorialMap.EdgeWord
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Small combinatorial maps

Cell decompositions of the sphere and of the torus with few darts, given by tables, for use as
examples. Four are trivalent: the theta graph on the sphere, the theta graph on the torus, the
tetrahedron and the theta graph on the torus with one vertex cut off. Three are not: a single
edge, a loop and the figure eight on the sphere, whose vertices have one, two and four darts.

In all of them the darts are numbered so that `flip` exchanges the two ends of an edge and `rot`
turns counterclockwise; vertices, edges and faces are numbered in the order of their least dart.

For each trivalent map the file proves that the surface is connected, and computes the products
of flat functions along closed edge paths: on the two maps of the sphere every such product is
trivial, on the torus a sign that changes across one edge has product `-1` along a loop, and on
the truncated theta graph every product along the triangle is trivial.
-/

namespace CombinatorialMapB

/-- The theta graph on the sphere: two vertices joined by three edges, with three faces of two
sides each. Darts `0, 1, 2` are at the vertex `0`, darts `3, 4, 5` at the vertex `1`, and `flip`
adds `3`; the faces have darts `{0, 4}`, `{1, 5}` and `{2, 3}`. -/
def thetaSphere : CombinatorialMapB (Fin 6) (Fin 2) (Fin 3) (Fin 3) :=
  ofTables ⟨![1, 2, 0, 5, 3, 4], ![2, 0, 1, 4, 5, 3], by decide, by decide⟩
    ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩
    ![0, 0, 0, 1, 1, 1] ![0, 1, 2, 0, 1, 2] ![0, 1, 2, 2, 0, 1] 6
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The theta graph on the torus: two vertices joined by three edges, with a single face of six
sides. It differs from `thetaSphere` only in the cyclic order at the vertex `1`. -/
def thetaTorus : CombinatorialMapB (Fin 6) (Fin 2) (Fin 3) (Fin 1) :=
  ofTables ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩
    ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩
    ![0, 0, 0, 1, 1, 1] ![0, 1, 2, 0, 1, 2] ![0, 0, 0, 0, 0, 0] 6
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The tetrahedron: four vertices, six edges and four triangular faces on the sphere. Darts
`3 v, 3 v + 1, 3 v + 2` are at the vertex `v`; the faces have darts `{0, 5, 6}`, `{1, 8, 9}`,
`{2, 11, 3}` and `{4, 10, 7}`. -/
def tetrahedron : CombinatorialMapB (Fin 12) (Fin 4) (Fin 6) (Fin 4) :=
  ofTables ⟨![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9], ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10],
      by decide, by decide⟩
    ⟨![3, 6, 9, 0, 11, 7, 1, 5, 10, 2, 8, 4], ![3, 6, 9, 0, 11, 7, 1, 5, 10, 2, 8, 4],
      by decide, by decide⟩
    ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3] ![0, 1, 2, 0, 3, 4, 1, 4, 5, 2, 5, 3]
    ![0, 1, 2, 2, 3, 0, 0, 3, 1, 1, 3, 2] 12
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The theta graph on the torus with the vertex `0` cut off: four vertices, six edges, a
triangular face with darts `{6, 7, 8}` (face `1`) and a face of nine sides (face `0`), which lies
on both sides of the edges `0, 1, 2`. The dart `i < 3` starts at the corner `i` of the triangle
and ends at the vertex `3`; the dart `6 + i` runs from the corner `i` to the corner `i + 1`. -/
def truncatedThetaTorus : CombinatorialMapB (Fin 12) (Fin 4) (Fin 6) (Fin 2) :=
  ofTables ⟨![6, 7, 8, 4, 5, 3, 11, 9, 10, 1, 2, 0], ![11, 9, 10, 5, 3, 4, 0, 1, 2, 7, 8, 6],
      by decide, by decide⟩
    ⟨![3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8], ![3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8],
      by decide, by decide⟩
    ![0, 1, 2, 3, 3, 3, 0, 1, 2, 1, 2, 0] ![0, 1, 2, 0, 1, 2, 3, 4, 5, 3, 4, 5]
    ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0] 12
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A single edge on the sphere: two vertices with one dart each, one edge and one face. -/
def segmentSphere : CombinatorialMapB (Fin 2) (Fin 2) (Fin 1) (Fin 1) :=
  ofTables ⟨![0, 1], ![0, 1], by decide, by decide⟩ ⟨![1, 0], ![1, 0], by decide, by decide⟩
    ![0, 1] ![0, 0] ![0, 0] 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A loop on the sphere: one vertex with two darts, one edge and two faces. -/
def loopSphere : CombinatorialMapB (Fin 2) (Fin 1) (Fin 1) (Fin 2) :=
  ofTables ⟨![1, 0], ![1, 0], by decide, by decide⟩ ⟨![1, 0], ![1, 0], by decide, by decide⟩
    ![0, 0] ![0, 0] ![0, 1] 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The figure eight on the sphere: one vertex with four darts, two loops that do not cross and
three faces. -/
def figureEightSphere : CombinatorialMapB (Fin 4) (Fin 1) (Fin 2) (Fin 3) :=
  ofTables ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩
    ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
    ![0, 0, 0, 0] ![0, 0, 1, 1] ![0, 1, 2, 1] 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### The theta graph on the sphere -/

/-- The surface of `thetaSphere` is connected. -/
theorem thetaSphere_connected (d d' : Fin 6) :
    ∃ s ∈ Subgroup.closure {thetaSphere.rot, thetaSphere.flip}, s d = d' :=
  connected_of_parent thetaSphere 0 ![0, 0, 1, 0, 1, 3] ![0, 1, 2, 1, 2, 2] (by decide) d d'

/-- On the theta graph on the sphere, every flat function has trivial product along every closed
edge path. -/
theorem thetaSphere_holonomy {G : Type*} [Group G] {c : Fin 6 → G} (hc : thetaSphere.IsFlat c)
    {γ : List (Fin 6)} {v : Fin 2} (h : thetaSphere.IsPath γ v v) : (γ.map c).prod = 1 := by
  have f0 : c 3 = (c 0)⁻¹ := hc.1 0
  have f1 : c 4 = (c 1)⁻¹ := hc.1 1
  have f2 : c 5 = (c 2)⁻¹ := hc.1 2
  have c0 : c 0 * c 4 = 1 := by simpa using hc.prod_cycle 0 2 [0, 4] (by decide) (by decide)
  have c1 : c 1 * c 5 = 1 := by simpa using hc.prod_cycle 1 2 [1, 5] (by decide) (by decide)
  have e1 : c 1 = c 0 := by rw [f1] at c0; exact (mul_inv_eq_one.mp c0).symm
  have e2 : c 2 = c 1 := by rw [f2] at c1; exact (mul_inv_eq_one.mp c1).symm
  have key := h.prod_map_eq_of_potential (c := c) (g := ![1, c 0]) ?_
  · simpa using key
  · intro d _
    fin_cases d <;> simp [thetaSphere, ofTables, f0, f1, f2, e1, e2]

/-! ### The theta graph on the torus -/

/-- The surface of `thetaTorus` is connected. -/
theorem thetaTorus_connected (d d' : Fin 6) :
    ∃ s ∈ Subgroup.closure {thetaTorus.rot, thetaTorus.flip}, s d = d' :=
  connected_of_parent thetaTorus 0 ![0, 0, 1, 0, 1, 2] ![0, 1, 2, 1, 2, 3] (by decide) d d'

/-- On the theta graph on the torus, the sign that is `-1` on the two darts of the edge `0` and
`1` elsewhere is flat: the single face runs along each edge twice. -/
theorem thetaTorus_isFlat_sign : thetaTorus.IsFlat (![-1, 1, 1, -1, 1, 1] : Fin 6 → ℤˣ) :=
  isFlat_of_checks thetaTorus _ 7 (by decide) (by decide)

/-- On the theta graph on the torus, the darts `0` and `4` form a closed edge path: out along the
edge `0` and back along the edge `1`. -/
theorem thetaTorus_isPath_loop : thetaTorus.IsPath [0, 4] 0 0 :=
  ⟨rfl, rfl, rfl⟩

/-! ### The tetrahedron -/

/-- The surface of `tetrahedron` is connected. -/
theorem tetrahedron_connected (d d' : Fin 12) :
    ∃ s ∈ Subgroup.closure {tetrahedron.rot, tetrahedron.flip}, s d = d' :=
  connected_of_parent tetrahedron 0 ![0, 0, 1, 0, 3, 4, 1, 6, 7, 2, 9, 4]
    ![0, 1, 2, 1, 2, 3, 2, 3, 4, 3, 4, 3] (by decide) d d'

/-- On the tetrahedron, every flat function has trivial product along every closed edge path. -/
theorem tetrahedron_holonomy {G : Type*} [Group G] {c : Fin 12 → G} (hc : tetrahedron.IsFlat c)
    {γ : List (Fin 12)} {v : Fin 4} (h : tetrahedron.IsPath γ v v) : (γ.map c).prod = 1 := by
  have e3 : c 3 = (c 0)⁻¹ := hc.1 0
  have e6 : c 6 = (c 1)⁻¹ := hc.1 1
  have e9 : c 9 = (c 2)⁻¹ := hc.1 2
  have f5 : c 7 = (c 5)⁻¹ := hc.1 5
  have f8 : c 10 = (c 8)⁻¹ := hc.1 8
  have f11 : c 4 = (c 11)⁻¹ := hc.1 11
  have c0 : c 0 * (c 5 * c 6) = 1 := by
    simpa using hc.prod_cycle 0 3 [0, 5, 6] (by decide) (by decide)
  have c1 : c 1 * (c 8 * c 9) = 1 := by
    simpa using hc.prod_cycle 1 3 [1, 8, 9] (by decide) (by decide)
  have c2 : c 2 * (c 11 * c 3) = 1 := by
    simpa using hc.prod_cycle 2 3 [2, 11, 3] (by decide) (by decide)
  have e5 : c 5 = (c 0)⁻¹ * c 1 := by
    rw [eq_mul_inv_of_mul_eq (eq_inv_of_mul_eq_one_right c0), e6, inv_inv]
  have e8 : c 8 = (c 1)⁻¹ * c 2 := by
    rw [eq_mul_inv_of_mul_eq (eq_inv_of_mul_eq_one_right c1), e9, inv_inv]
  have e11 : c 11 = (c 2)⁻¹ * c 0 := by
    rw [eq_mul_inv_of_mul_eq (eq_inv_of_mul_eq_one_right c2), e3, inv_inv]
  have key := h.prod_map_eq_of_potential (c := c) (g := ![1, c 0, c 1, c 2]) ?_
  · simpa using key
  · intro d _
    fin_cases d <;> simp [tetrahedron, ofTables, e3, e6, e9, f5, f8, f11, e5, e8, e11]

/-! ### The theta graph on the torus with a vertex cut off -/

/-- The surface of `truncatedThetaTorus` is connected. -/
theorem truncatedThetaTorus_connected (d d' : Fin 12) :
    ∃ s ∈ Subgroup.closure {truncatedThetaTorus.rot, truncatedThetaTorus.flip}, s d = d' :=
  connected_of_parent truncatedThetaTorus 0 ![0, 9, 5, 0, 3, 4, 0, 1, 11, 6, 8, 6]
    ![0, 3, 4, 1, 2, 3, 1, 4, 3, 2, 4, 2] (by decide) d d'

/-- On the truncated theta graph on the torus, every flat function has trivial product along
every closed edge path that runs only along the three edges of the triangle. -/
theorem truncatedThetaTorus_holonomy_triangle {G : Type*} [Group G] {c : Fin 12 → G}
    (hc : truncatedThetaTorus.IsFlat c) {γ : List (Fin 12)} {v : Fin 4}
    (h : truncatedThetaTorus.IsPath γ v v)
    (hγ : ∀ d ∈ γ, truncatedThetaTorus.face d = 1 ∨
      truncatedThetaTorus.face (truncatedThetaTorus.flip d) = 1) : (γ.map c).prod = 1 := by
  have e9 : c 9 = (c 6)⁻¹ := hc.1 6
  have e10 : c 10 = (c 7)⁻¹ := hc.1 7
  have e11 : c 11 = (c 8)⁻¹ := hc.1 8
  have c6 : c 6 * (c 7 * c 8) = 1 := by
    simpa using hc.prod_cycle 6 3 [6, 7, 8] (by decide) (by decide)
  have e8 : c 8 = (c 6 * c 7)⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [mul_assoc])
  have key := h.prod_map_eq_of_potential (c := c) (g := ![1, c 6, c 6 * c 7, 1]) ?_
  · simpa using key
  · intro d hd
    have hface := hγ d hd
    revert hface
    fin_cases d <;> simp [truncatedThetaTorus, ofTables, e9, e10, e11, e8]

/-- On the truncated theta graph on the torus, the sign that is `-1` on the two darts of the
edge `0` and `1` elsewhere is flat: the face of nine sides runs along that edge twice and the
triangle does not meet it. -/
theorem truncatedThetaTorus_isFlat_sign :
    truncatedThetaTorus.IsFlat (![-1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1] : Fin 12 → ℤˣ) :=
  isFlat_of_checks truncatedThetaTorus _ 13 (by decide) (by decide)

/-- On the truncated theta graph on the torus, the darts `0`, `4`, `9` form a closed edge path:
out along the edge `0`, back along the edge `1`, and home along a side of the triangle. -/
theorem truncatedThetaTorus_isPath_loop : truncatedThetaTorus.IsPath [0, 4, 9] 0 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

end CombinatorialMapB
