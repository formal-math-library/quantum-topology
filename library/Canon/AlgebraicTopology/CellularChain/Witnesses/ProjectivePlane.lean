/-
The cellular chains of the double cover of the real projective plane.
-/
import Canon.Lemmas.Triangulation.CoveringComplexBasis
import Canon.Lemmas.Triangulation.CoveringComplexChain
import Canon.Lemmas.Triangulation.FacetComplex
import Mathlib.Data.ZMod.Basic

/-!
# The double cover of the real projective plane

The real projective plane has a triangulation with six vertices `0, …, 5` and ten triangles: five
around the vertex `0`, over the pentagon `1, 2, 3, 4, 5`, and five more on the vertices of the
pentagon.  Colouring the five diagonals of the pentagon by the generator `t` of the group with two
elements, and every other pair of vertices by `1`, gives a flat colouring, whose covering complex
is the sphere over the projective plane.

The cellular chain complex of this covering is a complex of modules over the group ring
`ℤ[ℤ/2]`.  This file computes two differentials in it.  The ten lifted triangles, suitably
translated, add up to a chain `hemisphere` whose boundary is `1 + t` times the chain `equator`,
a lift of the projective line, and the boundary of `equator` is `1 - t` times the lifted vertex
`vertex`: on these chains the complex is `ℤ[ℤ/2] ← ℤ[ℤ/2] ← ℤ[ℤ/2]`, with the differentials
`1 - t` and `1 + t`.  Each of the three chains generates a free module of rank one: no element of
the group ring other than `0` annihilates it.
-/

open AbstractSimplicialComplex

namespace Topology.CWComplex.ProjectivePlane

/-- The triangles of the triangulation of the real projective plane with six vertices, each with
its vertices in increasing order. -/
def facets : Fin 10 → Fin 3 → Fin 6 :=
  ![![0, 1, 2], ![0, 2, 3], ![0, 3, 4], ![0, 4, 5], ![0, 1, 5],
    ![1, 2, 4], ![2, 3, 5], ![1, 3, 4], ![2, 4, 5], ![1, 3, 5]]

/-- The triangulation of the real projective plane with six vertices and the ten triangles of
`facets`. -/
def complex : AbstractSimplicialComplex (Fin 6) :=
  ofFacets facets (by decide)

/-- The generator of the group with two elements, written multiplicatively. -/
def t : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd 1

/-- The colouring of the pairs of vertices by the group with two elements: the generator on the
five pairs `{1, 3}`, `{1, 4}`, `{2, 4}`, `{2, 5}`, `{3, 5}`, and `1` on every other pair. -/
def colour (i j : Fin 6) : Multiplicative (ZMod 2) :=
  if ({i, j} : Finset (Fin 6)) ∈
      ({{1, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}} : Finset (Finset (Fin 6))) then t
  else 1

/-- A set of vertices is a face of the complex exactly when it is not empty and lies in one of
the ten triangles. -/
theorem mem_faces_iff (s : Finset (Fin 6)) :
    s ∈ complex.faces ↔ s.Nonempty ∧ ∃ i, ∀ v ∈ s, ∃ j, facets i j = v :=
  Iff.rfl

/-- The colouring is flat: on the vertices `i`, `j`, `k` of a face, the colour of `i`, `k` is
the product of the colours of `i`, `j` and of `j`, `k`. -/
theorem colour_flat :
    ∀ s ∈ complex.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, colour i j * colour j k = colour i k := by
  intro s hs i hi j hj k hk
  have key : ∀ (r : Fin 10) (a b e : Fin 3),
      colour (facets r a) (facets r b) * colour (facets r b) (facets r e) =
        colour (facets r a) (facets r e) := by
    decide
  obtain ⟨-, r, hr⟩ := (mem_faces_iff s).mp hs
  obtain ⟨a, rfl⟩ := hr i hi
  obtain ⟨b, rfl⟩ := hr j hj
  obtain ⟨e, rfl⟩ := hr k hk
  exact key r a b e

/-- The module of cellular chains of dimension `d` of the covering complex, over the group ring
of the group with two elements. -/
noncomputable abbrev Chain (d : ℕ) : ModuleCat (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) :=
  letI := (selfTriangulation complex).cwComplex
  (coveringCellularChainComplex (isQuotientCoveringMap_coveringProj (K := complex) colour_flat)).X d

/-- The differential of the cellular chain complex of the covering complex, from the chains of
dimension `d + 1` to the chains of dimension `d`. -/
noncomputable abbrev boundary (d : ℕ) :
    Chain (d + 1) →ₗ[MonoidAlgebra ℤ (Multiplicative (ZMod 2))] Chain d :=
  letI := (selfTriangulation complex).cwComplex
  ((coveringCellularChainComplex
    (isQuotientCoveringMap_coveringProj (K := complex) colour_flat)).d (d + 1) d).hom

/-- A hemisphere of the covering sphere: the sum of lifts of the ten triangles, each with the
sign and the translation for which the edges inside the hemisphere cancel in its boundary. -/
noncomputable def hemisphere : Chain 2 :=
  simplexCell complex colour_flat ![0, 1, 2] + simplexCell complex colour_flat ![0, 2, 3] +
    simplexCell complex colour_flat ![0, 3, 4] + simplexCell complex colour_flat ![0, 4, 5] -
    simplexCell complex colour_flat ![0, 1, 5] - simplexCell complex colour_flat ![1, 2, 4] -
    simplexCell complex colour_flat ![2, 3, 5] -
    MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) t •
      simplexCell complex colour_flat ![1, 3, 4] -
    MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) t •
      simplexCell complex colour_flat ![2, 4, 5] -
    simplexCell complex colour_flat ![1, 3, 5]

/-- Half of the equator of the covering sphere: a sum of lifts of the five diagonals of the
pentagon, a path from the lift `(3, t)` of the vertex `3` to the lift `(3, 1)`. -/
noncomputable def equator : Chain 1 :=
  -simplexCell complex colour_flat ![2, 4] + simplexCell complex colour_flat ![1, 4] -
    simplexCell complex colour_flat ![3, 5] + simplexCell complex colour_flat ![2, 5] -
    simplexCell complex colour_flat ![1, 3]

/-- The lift `(3, 1)` of the vertex `3`. -/
noncomputable def vertex : Chain 0 :=
  simplexCell complex colour_flat ![3]

/-- The boundary of a lifted triangle with the vertices `a < b < e`: the colour of `a`, `b` times
the lifted edge `b e`, minus the lifted edge `a e`, plus the lifted edge `a b`. -/
theorem boundary_triangle (a b e : Fin 6) (hab : a < b) (hbe : b < e)
    (hf : ({a, b, e} : Finset (Fin 6)) ∈ complex.faces) :
    boundary 1 (simplexCell complex colour_flat ![a, b, e]) =
      MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) (colour a b) •
          simplexCell complex colour_flat ![b, e] -
        simplexCell complex colour_flat ![a, e] + simplexCell complex colour_flat ![a, b] :=
  d_simplexCell_triangle complex colour_flat a b e hab hbe hf

/-- The boundary of a lifted edge with the vertices `a < b`: the colour of `a`, `b` times the
lifted vertex `b`, minus the lifted vertex `a`. -/
theorem boundary_edge (a b : Fin 6) (hab : a < b)
    (hf : ({a, b} : Finset (Fin 6)) ∈ complex.faces) :
    boundary 0 (simplexCell complex colour_flat ![a, b]) =
      MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) (colour a b) •
          simplexCell complex colour_flat ![b] -
        simplexCell complex colour_flat ![a] :=
  d_simplexCell_edge complex colour_flat a b hab hf

/-- In the group ring, the square of the generator is `1`. -/
theorem of_t_mul_of_t :
    MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) t *
      MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) t = 1 := by
  rw [← map_mul, show t * t = 1 from by decide, map_one]

/-- The boundary of the hemisphere is `1 + t` times the half equator: the hemisphere is bounded
by the whole equator, the half equator followed by its translate. -/
theorem boundary_hemisphere :
    boundary 1 hemisphere = (1 + MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) t) • equator := by
  unfold hemisphere equator
  simp only [map_add, map_sub, map_smul]
  rw [boundary_triangle 0 1 2 (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_triangle 0 2 3 (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_triangle 0 3 4 (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_triangle 0 4 5 (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_triangle 0 1 5 (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_triangle 1 2 4 (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_triangle 2 3 5 (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_triangle 1 3 4 (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_triangle 2 4 5 (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_triangle 1 3 5 (by decide) (by decide) ((mem_faces_iff _).mpr (by decide))]
  have c01 : colour 0 1 = 1 := by decide
  have c02 : colour 0 2 = 1 := by decide
  have c03 : colour 0 3 = 1 := by decide
  have c04 : colour 0 4 = 1 := by decide
  have c12 : colour 1 2 = 1 := by decide
  have c23 : colour 2 3 = 1 := by decide
  have c13 : colour 1 3 = t := by decide
  have c24 : colour 2 4 = t := by decide
  rw [c01, c02, c03, c04, c12, c23, c13, c24]
  simp only [map_one, one_smul, smul_add, smul_sub, smul_neg, add_smul, smul_smul, of_t_mul_of_t]
  abel

/-- The boundary of the half equator is `1 - t` times the lifted vertex: the half equator runs
from the translate of the vertex to the vertex. -/
theorem boundary_equator :
    boundary 0 equator = (1 - MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) t) • vertex := by
  unfold equator vertex
  simp only [map_add, map_sub, map_neg]
  rw [boundary_edge 2 4 (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_edge 1 4 (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_edge 3 5 (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_edge 2 5 (by decide) ((mem_faces_iff _).mpr (by decide)),
    boundary_edge 1 3 (by decide) ((mem_faces_iff _).mpr (by decide))]
  have c24 : colour 2 4 = t := by decide
  have c14 : colour 1 4 = t := by decide
  have c35 : colour 3 5 = t := by decide
  have c25 : colour 2 5 = t := by decide
  have c13 : colour 1 3 = t := by decide
  rw [c24, c14, c35, c25, c13]
  simp only [sub_smul, one_smul]
  abel

/-- The chain `(1 - t)` times the hemisphere, the hemisphere minus its translate, is a cycle:
the whole covering sphere. -/
theorem boundary_one_sub_smul_hemisphere :
    boundary 1 ((1 - MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) t) • hemisphere) = 0 := by
  rw [map_smul, boundary_hemisphere, smul_smul]
  have h : (1 - MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) t) *
      (1 + MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) t) = 0 := by
    linear_combination -of_t_mul_of_t
  rw [h, zero_smul]

/-- A vector with a coordinate `1` in some basis is annihilated by no scalar other than `0`. -/
theorem smul_eq_zero_iff_of_repr_eq_one {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) {x : M} {i : ι} (h : b.repr x i = 1) (a : R) :
    a • x = 0 ↔ a = 0 := by
  refine ⟨fun hx => ?_, fun ha => by rw [ha, zero_smul]⟩
  have h1 : b.repr (a • x) i = 0 := by rw [hx, map_zero, Finsupp.zero_apply]
  rwa [map_smul, Finsupp.smul_apply, h, smul_eq_mul, mul_one] at h1

/-- In a basis of the lifted simplices, the coordinates of the lifted simplex with the vertices
`v 0 < ⋯ < v d`: `1` at that simplex and `0` at every simplex with another set of vertices. -/
theorem repr_simplexCell_apply {d : ℕ}
    (b : Module.Basis ((selfTriangulation complex).Simplex d)
      (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Chain d))
    (hb : ∀ s, b s = simplexCell complex colour_flat s.vertex)
    (v w : Fin (d + 1) → Fin 6) (hv : StrictMono v) (hvf : Finset.univ.image v ∈ complex.faces)
    (hw : StrictMono w) (hwf : Finset.univ.image w ∈ complex.faces) :
    b.repr (simplexCell complex colour_flat v) (simplexOfStrictMono complex w hw hwf) =
      if Finset.univ.image v = Finset.univ.image w then 1 else 0 := by
  have h : simplexCell complex colour_flat v = b (simplexOfStrictMono complex v hv hvf) := by
    rw [hb]
    exact congrArg (simplexCell complex colour_flat)
      (funext fun j => (simplexOfStrictMono_vertex complex v hv hvf j).symm)
  rw [h, Module.Basis.repr_self, Finsupp.single_apply]
  refine if_congr ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩ rfl rfl

/-- Three vertices `a < b < e` form a strictly increasing function on `Fin 3`. -/
theorem strictMono_triple {a b e : Fin 6} (hab : a < b) (hbe : b < e) :
    StrictMono ![a, b, e] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact hab | exact hbe | exact hab.trans hbe | exact absurd hij (by decide)

/-- Two vertices `a < b` form a strictly increasing function on `Fin 2`. -/
theorem strictMono_pair {a b : Fin 6} (hab : a < b) : StrictMono ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact hab | exact absurd hij (by decide)

/-- No element of the group ring other than `0` annihilates the hemisphere: the hemisphere
generates a free module of rank one over the group ring. -/
theorem smul_hemisphere_eq_zero_iff (a : MonoidAlgebra ℤ (Multiplicative (ZMod 2))) :
    a • hemisphere = 0 ↔ a = 0 := by
  obtain ⟨b, hb⟩ := exists_basis_simplexCell complex colour_flat 2
  have m : ∀ {x y z : Fin 6} (hxy : x < y) (hyz : y < z)
      (hf : Finset.univ.image ![x, y, z] ∈ complex.faces),
      b.repr (simplexCell complex colour_flat ![x, y, z])
        (simplexOfStrictMono complex ![0, 1, 2] (strictMono_triple (by decide) (by decide))
          ((mem_faces_iff _).mpr (by decide))) =
        if Finset.univ.image ![x, y, z] = Finset.univ.image (![0, 1, 2] : Fin 3 → Fin 6) then 1
        else 0 :=
    fun hxy hyz hf => repr_simplexCell_apply b hb _ _ (strictMono_triple hxy hyz) hf _ _
  refine smul_eq_zero_iff_of_repr_eq_one b (i := simplexOfStrictMono complex ![0, 1, 2]
    (strictMono_triple (by decide) (by decide)) ((mem_faces_iff _).mpr (by decide))) ?_ a
  unfold hemisphere
  simp only [map_add, map_sub, map_smul, Finsupp.add_apply, Finsupp.sub_apply,
    Finsupp.smul_apply]
  rw [m (x := 0) (y := 1) (z := 2) (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 0) (y := 2) (z := 3) (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 0) (y := 3) (z := 4) (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 0) (y := 4) (z := 5) (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 0) (y := 1) (z := 5) (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 1) (y := 2) (z := 4) (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 2) (y := 3) (z := 5) (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 1) (y := 3) (z := 4) (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 2) (y := 4) (z := 5) (by decide) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 1) (y := 3) (z := 5) (by decide) (by decide) ((mem_faces_iff _).mpr (by decide))]
  rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide)]
  simp only [smul_zero, add_zero, sub_zero]

/-- No element of the group ring other than `0` annihilates the half equator. -/
theorem smul_equator_eq_zero_iff (a : MonoidAlgebra ℤ (Multiplicative (ZMod 2))) :
    a • equator = 0 ↔ a = 0 := by
  obtain ⟨b, hb⟩ := exists_basis_simplexCell complex colour_flat 1
  have m : ∀ {x y : Fin 6} (hxy : x < y) (hf : Finset.univ.image ![x, y] ∈ complex.faces),
      b.repr (simplexCell complex colour_flat ![x, y])
        (simplexOfStrictMono complex ![1, 4] (strictMono_pair (by decide))
          ((mem_faces_iff _).mpr (by decide))) =
        if Finset.univ.image ![x, y] = Finset.univ.image (![1, 4] : Fin 2 → Fin 6) then 1
        else 0 :=
    fun hxy hf => repr_simplexCell_apply b hb _ _ (strictMono_pair hxy) hf _ _
  refine smul_eq_zero_iff_of_repr_eq_one b (i := simplexOfStrictMono complex ![1, 4]
    (strictMono_pair (by decide)) ((mem_faces_iff _).mpr (by decide))) ?_ a
  unfold equator
  simp only [map_add, map_sub, map_neg, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply]
  rw [m (x := 2) (y := 4) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 1) (y := 4) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 3) (y := 5) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 2) (y := 5) (by decide) ((mem_faces_iff _).mpr (by decide)),
    m (x := 1) (y := 3) (by decide) ((mem_faces_iff _).mpr (by decide))]
  rw [if_neg (by decide), if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  simp only [neg_zero, zero_add, add_zero, sub_zero]

/-- No element of the group ring other than `0` annihilates the lifted vertex. -/
theorem smul_vertex_eq_zero_iff (a : MonoidAlgebra ℤ (Multiplicative (ZMod 2))) :
    a • vertex = 0 ↔ a = 0 := by
  obtain ⟨b, hb⟩ := exists_basis_simplexCell complex colour_flat 0
  have h3 : StrictMono (![3] : Fin 1 → Fin 6) := Subsingleton.strictMono _
  have hf : Finset.univ.image (![3] : Fin 1 → Fin 6) ∈ complex.faces :=
    (mem_faces_iff _).mpr (by decide)
  refine smul_eq_zero_iff_of_repr_eq_one b (i := simplexOfStrictMono complex ![3] h3 hf) ?_ a
  unfold vertex
  rw [repr_simplexCell_apply b hb _ _ h3 hf h3 hf, if_pos rfl]

end Topology.CWComplex.ProjectivePlane
