/-
The integral singular homology of the six-vertex real projective plane.
-/
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.CWComplex.HemiIcosahedron
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.ReducedValues
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Lemmas.Triangulation.CellularBases
import Canon.Lemmas.Triangulation.HomologyVanishing
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.SimplicialBasis

/-!
# The homology of the six-vertex real projective plane

The realisation `HemiIcosahedron.Space` of the six-vertex triangulation of the real projective
plane is a path-connected finite CW complex whose integral singular homology is cyclic of order
two in degree one and vanishes in all higher degrees: a Moore space `M(ℤ / 2, 1)`.

The homology is computed from the cellular chain complex, which is the simplicial chain complex
of the triangulation (`TriangulationB.exists_bases_cellularChainComplexB_d`) and is the singular
homology by `Topology.RelCWComplex.exists_linearEquiv_isCellularRepresentative_id`.  In the
bases of the ten triangles, the fifteen edges and the six vertices the differentials are the
matrices `HemiIcosahedron.boundaryTwo` and `HemiIcosahedron.boundaryOne`, and the first homology
is read off from a decomposition of the identity matrix on the `1`-chains,
`HemiIcosahedron.boundaryTwo_mul_fillMatrix_add`: a `1`-cycle is a boundary plus a multiple of
the loop `01`, `13`, `30`, twice the loop is a boundary, and a functional which is even on the
boundaries takes the value `1` on the loop.

## Main results

* `HemiIcosahedron.nonempty_homology_chains_one_linearEquiv`: the first homology of the cellular
  chain complex of the six-vertex projective plane is cyclic of order two.
* `HemiIcosahedron.pathConnectedSpace`: the space is path-connected.
* `HemiIcosahedron.nonempty_reducedSingularHomology_one_addEquiv`,
  `HemiIcosahedron.subsingleton_reducedSingularHomology`: the reduced singular homology of the
  space is cyclic of order two in degree one and vanishes in the other degrees.
-/

open CategoryTheory Limits Set Topology Topology.RelCWComplex AlgebraicTopology

open scoped Matrix

namespace HemiIcosahedron

attribute [local instance] cwComplex

/-! ### The table of edges -/

/-- The fifteen edges of the six-vertex projective plane, each listed with increasing vertices:
every pair of vertices is an edge. -/
def edgeTable : Fin 15 → Fin 2 → Fin 6 :=
  ![![0, 1], ![0, 2], ![0, 3], ![0, 4], ![0, 5], ![1, 2], ![1, 3], ![1, 4], ![1, 5], ![2, 3],
    ![2, 4], ![2, 5], ![3, 4], ![3, 5], ![4, 5]]

/-- The position in the table of edges of the `i`-th face of the `k`-th triangle. -/
def faceIndex : Fin 10 → Fin 3 → Fin 15 :=
  ![![5, 1, 0], ![8, 4, 0], ![9, 2, 1], ![12, 3, 2], ![14, 4, 3], ![10, 7, 5], ![12, 7, 6],
    ![13, 8, 6], ![13, 11, 9], ![14, 11, 10]]

/-- A triangle and a position in it whose face is the `j`-th edge. -/
def edgeFace : Fin 15 → Fin 10 × Fin 3 :=
  ![(0, 2), (0, 1), (2, 1), (3, 1), (1, 1), (0, 0), (6, 2), (5, 1), (1, 0), (2, 0), (5, 0),
    (8, 1), (3, 0), (7, 0), (4, 0)]

/-- The `i`-th face of the `k`-th triangle is the edge in the row `faceIndex k i` of the table
of edges. -/
theorem facet_comp_succAbove : ∀ (k : Fin 10) (i : Fin 3),
    facet k ∘ i.succAbove = edgeTable (faceIndex k i) := by
  decide +kernel

/-- The `j`-th edge is the face of the triangle at the position given by `edgeFace j`. -/
theorem faceIndex_edgeFace : ∀ j : Fin 15, faceIndex (edgeFace j).1 (edgeFace j).2 = j := by
  decide +kernel

/-- The rows of the table of edges are pairwise distinct. -/
theorem edgeTable_injective : ∀ j j' : Fin 15, edgeTable j = edgeTable j' → j = j' := by
  decide +kernel

/-- An increasing map from two positions to three omits exactly one position. -/
theorem exists_succAbove_eq : ∀ ε : Fin 2 → Fin 3, ε 0 < ε 1 →
    ∃ i : Fin 3, ε = i.succAbove := by
  decide +kernel

/-- The `j`-th edge of the table, as a simplex of the triangulation. -/
noncomputable def edge (j : Fin 15) : triangulation.Simplex 1 :=
  (triangle (edgeFace j).1).face (edgeFace j).2

/-- The vertices of the `j`-th edge, in increasing order, are the entries of the `j`-th row of
the table of edges. -/
theorem edge_vertex (j : Fin 15) : ⇑(edge j).vertex = edgeTable j := by
  have h := (face_triangle_eq_iff (edgeFace j).1 (edgeFace j).2 (edge j)).1 rfl
  rw [← h, facet_comp_succAbove, faceIndex_edgeFace]

/-- The faces of the triangles, as rows of the table of edges. -/
theorem face_triangle (k : Fin 10) (i : Fin 3) : (triangle k).face i = edge (faceIndex k i) :=
  (face_triangle_eq_iff k i _).2 (by rw [edge_vertex, facet_comp_succAbove])

/-- Distinct rows of the table of edges are distinct edges. -/
theorem edge_injective : Function.Injective edge := fun j j' h =>
  edgeTable_injective j j' (by rw [← edge_vertex, ← edge_vertex, h])

/-- Every edge of the triangulation is a row of the table of edges. -/
theorem edge_surjective : Function.Surjective edge := by
  intro e
  obtain ⟨k, ε, hε, he⟩ :=
    TriangulationB.ofFacets.exists_vertex_eq (hV := exists_facet_eq) facet_strictMono e
  obtain ⟨i, rfl⟩ := exists_succAbove_eq ε (hε (by decide))
  refine ⟨faceIndex k i, ?_⟩
  rw [← face_triangle]
  exact (face_triangle_eq_iff k i e).2 (funext fun a => (he a).symm)

/-- The edges of the triangulation are the rows of the table of edges. -/
noncomputable def edgeEquiv : Fin 15 ≃ triangulation.Simplex 1 :=
  Equiv.ofBijective edge ⟨edge_injective, edge_surjective⟩

/-- The vertex `v`, as a simplex of the triangulation. -/
def vertexSimplex (v : Fin 6) : triangulation.Simplex 0 :=
  ⟨{v}, triangulation.singleton_mem v, Finset.card_singleton v⟩

/-- The vertices of the triangulation are the six numbers `0, …, 5`. -/
noncomputable def vertexEquiv : Fin 6 ≃ triangulation.Simplex 0 where
  toFun := vertexSimplex
  invFun s := s.vertex 0
  left_inv v := Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ _ _)
  right_inv s := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 s.2.2
    have h : s.vertex 0 ∈ s.1 := Finset.orderEmbOfFin_mem _ _ _
    rw [ha, Finset.mem_singleton] at h
    exact Subtype.ext ((congrArg (fun x => ({x} : Finset (Fin 6))) h).trans ha.symm)

/-- The vertex set of an edge consists of its two vertices. -/
theorem coe_simplex_one (s : triangulation.Simplex 1) : s.1 = {s.vertex 0, s.vertex 1} := by
  have h := Finset.map_orderEmbOfFin_univ s.1 s.2.2
  have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h2, Finset.map_insert, Finset.map_singleton] at h
  exact h.symm

/-- The first face of an edge is its greater end point. -/
theorem face_zero (s : triangulation.Simplex 1) : s.face 0 = vertexSimplex (s.vertex 1) := by
  refine Subtype.ext ?_
  change s.1.erase (s.vertex 0) = {s.vertex 1}
  rw [coe_simplex_one s]
  exact Finset.erase_insert (fun h => absurd (Finset.mem_singleton.1 h)
    (s.vertex.strictMono (by decide : (0 : Fin 2) < 1)).ne)

/-- The second face of an edge is its smaller end point. -/
theorem face_one (s : triangulation.Simplex 1) : s.face 1 = vertexSimplex (s.vertex 0) := by
  refine Subtype.ext ?_
  change s.1.erase (s.vertex 1) = {s.vertex 0}
  rw [coe_simplex_one s, Finset.pair_comm]
  exact Finset.erase_insert (fun h => absurd (Finset.mem_singleton.1 h)
    (s.vertex.strictMono (by decide : (0 : Fin 2) < 1)).ne')

/-! ### The cellular chains in the bases of the tables -/

/-- Bases of the cellular chains of degrees `2`, `1` and `0` of the six-vertex projective plane,
indexed by the rows of the tables of triangles and of edges and by the vertices, in which the
differential sends a triangle to the alternating sum of its faces and an edge to the difference
of its end points. -/
theorem exists_bases_fin :
    ∃ (c : Module.Basis (Fin 10) ℤ (chains.X 2)) (e : Module.Basis (Fin 15) ℤ (chains.X 1))
      (a : Module.Basis (Fin 6) ℤ (chains.X 0)),
      (∀ k, (chains.d 2 1).hom (c k) =
          ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • e (faceIndex k i)) ∧
        ∀ j, (chains.d 1 0).hom (e j) = a (edgeTable j 1) - a (edgeTable j 0) := by
  obtain ⟨b, hb⟩ := TriangulationB.exists_bases_cellularChainComplexB_d ℤ triangulation
  refine ⟨(b 2).reindex (TriangulationB.ofFacets.facetEquiv (hV := exists_facet_eq)
    facet_strictMono facet_injective).symm, (b 1).reindex edgeEquiv.symm,
    (b 0).reindex vertexEquiv.symm, fun k => ?_, fun j => ?_⟩
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm, TriangulationB.ofFacets.facetEquiv_apply]
    refine (hb 1 _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact congrArg (fun s => (-1 : ℤ) ^ (i : ℕ) • b 1 s) (face_triangle k i)
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    refine (hb 0 _).trans ?_
    simp only [Module.Basis.reindex_apply, Equiv.symm_symm]
    rw [Fin.sum_univ_two]
    change (-1 : ℤ) ^ (0 : ℕ) • b 0 ((edge j).face 0) +
        (-1 : ℤ) ^ (1 : ℕ) • b 0 ((edge j).face 1) =
      b 0 (vertexSimplex (edgeTable j 1)) - b 0 (vertexSimplex (edgeTable j 0))
    rw [face_zero, face_one, edge_vertex, pow_zero, one_smul, pow_one, sub_eq_add_neg]
    exact congrArg _ (neg_one_zsmul _)

/-! ### The matrices of the differentials -/

/-- The matrix of the differential from the triangles to the edges, in the bases of the
tables. -/
def boundaryTwo : Matrix (Fin 15) (Fin 10) ℤ :=
  Matrix.of fun j k => ∑ i : Fin 3, if faceIndex k i = j then (-1) ^ (i : ℕ) else 0

/-- The matrix of the differential from the edges to the vertices. -/
def boundaryOne : Matrix (Fin 6) (Fin 15) ℤ :=
  Matrix.of fun v j => (if edgeTable j 1 = v then 1 else 0) - if edgeTable j 0 = v then 1 else 0

/-- The coordinates of the loop that runs along the edges `01`, `13` and back along `03`. -/
def loop : Fin 15 → ℤ := ![1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The coordinates of a `2`-chain whose boundary is twice the loop: the ten triangles with
suitable signs. -/
def disc : Fin 10 → ℤ := ![1, 1, 1, -1, -1, -1, 1, 1, -1, 1]

/-- A functional on the `1`-chains which is even on the boundaries of the triangles and takes
the value `1` on the loop. -/
def parity : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0]

/-- A matrix which fills a `1`-cycle, up to a multiple of the loop, by a `2`-chain. -/
def fillMatrix : Matrix (Fin 10) (Fin 15) ℤ :=
  Matrix.of ![![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0]]

/-- The matrix which sends a `0`-chain to the combination of the edges from the vertex `0` with
its coordinates at the other vertices. -/
def treeMatrix : Matrix (Fin 15) (Fin 6) ℤ :=
  Matrix.of fun j v => if edgeTable j 0 = 0 ∧ edgeTable j 1 = v then 1 else 0

/-- The loop is a cycle. -/
theorem boundaryOne_mulVec_loop : boundaryOne *ᵥ loop = 0 := by
  funext v
  revert v
  decide +kernel

/-- The boundary of the `2`-chain `disc` is twice the loop. -/
theorem boundaryTwo_mulVec_disc : boundaryTwo *ᵥ disc = (2 : ℤ) • loop := by
  funext j
  revert j
  decide +kernel

/-- The functional `parity` is even on the boundary of every triangle. -/
theorem parity_vecMul_boundaryTwo : ∀ k, (parity ᵥ* boundaryTwo) k % 2 = 0 := by
  decide +kernel

/-- The functional `parity` takes the value `1` on the loop. -/
theorem parity_dotProduct_loop : parity ⬝ᵥ loop = 1 := by
  decide +kernel

/-- The entries of the decomposition `boundaryTwo_mul_fillMatrix_add` of the identity matrix. -/
theorem sum_boundaryTwo_mul_fillMatrix_add : ∀ i j : Fin 15,
    ∑ k, boundaryTwo i k * fillMatrix k j + loop i * parity j +
      ∑ v, treeMatrix i v * boundaryOne v j = if i = j then 1 else 0 := by
  decide +kernel

/-- Every `1`-chain is the sum of a boundary, a multiple of the loop and a chain that depends
only on its boundary. -/
theorem boundaryTwo_mul_fillMatrix_add :
    boundaryTwo * fillMatrix + Matrix.vecMulVec loop parity + treeMatrix * boundaryOne = 1 := by
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Matrix.one_apply]
  exact sum_boundaryTwo_mul_fillMatrix_add i j

/-! ### The first homology of the cellular chains -/

section Bases

variable {c : Module.Basis (Fin 10) ℤ (chains.X 2)} {e : Module.Basis (Fin 15) ℤ (chains.X 1)}
  {a : Module.Basis (Fin 6) ℤ (chains.X 0)}

/-- The coordinates of the boundary of a `2`-chain. -/
theorem equivFun_d_two
    (hc : ∀ k, (chains.d 2 1).hom (c k) =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • e (faceIndex k i))
    (w : chains.X 2) :
    e.equivFun ((chains.d 2 1).hom w) = boundaryTwo *ᵥ c.equivFun w := by
  have hM : LinearMap.toMatrix c e (chains.d 2 1).hom = boundaryTwo := by
    ext j k
    rw [LinearMap.toMatrix_apply, hc k]
    simp [boundaryTwo, Finsupp.single_apply]
  rw [← hM]
  exact (LinearMap.toMatrix_mulVec_repr c e _ w).symm

/-- The coordinates of the boundary of a `1`-chain. -/
theorem equivFun_d_one
    (he : ∀ j, (chains.d 1 0).hom (e j) = a (edgeTable j 1) - a (edgeTable j 0))
    (z : chains.X 1) :
    a.equivFun ((chains.d 1 0).hom z) = boundaryOne *ᵥ e.equivFun z := by
  have hM : LinearMap.toMatrix e a (chains.d 1 0).hom = boundaryOne := by
    ext v j
    rw [LinearMap.toMatrix_apply, he j]
    simp [boundaryOne, Finsupp.single_apply]
  rw [← hM]
  exact (LinearMap.toMatrix_mulVec_repr e a _ z).symm

end Bases

/-- **The first homology of the cellular chain complex of the six-vertex projective plane is
cyclic of order two**: the loop along the edges `01`, `13`, `30` is a cycle which is not a
boundary, twice the loop is a boundary, and every cycle is a boundary or differs from the loop
by a boundary. -/
theorem nonempty_homology_chains_one_linearEquiv :
    Nonempty (chains.homology 1 ≃ₗ[ℤ] ZMod 2) := by
  obtain ⟨c, e, a, hc, he⟩ := exists_bases_fin
  have hd2 := equivFun_d_two hc
  have hd1 := equivFun_d_one he
  -- the functional on the `1`-chains given by the parity
  let f : chains.X 1 →ₗ[ℤ] ZMod 2 := e.constr ℤ fun j => ((parity j : ℤ) : ZMod 2)
  have hf : ∀ z, f z = ((parity ⬝ᵥ e.equivFun z : ℤ) : ZMod 2) := fun z => by
    conv_lhs => rw [← e.sum_equivFun z]
    rw [map_sum, dotProduct, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smul, Module.Basis.constr_basis, Int.cast_mul, mul_comm]
    have h3 : ∀ (n : ℤ) (x : ZMod 2), n • x = (n : ZMod 2) * x := fun n x => zsmul_eq_mul x n
    exact h3 _ _
  have hfd : ∀ w, f ((chains.d 2 1).hom w) = 0 := fun w => by
    rw [hf, hd2, Matrix.dotProduct_mulVec, dotProduct, Int.cast_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h2 : (((parity ᵥ* boundaryTwo) k : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2
        (by exact_mod_cast Int.dvd_of_emod_eq_zero (parity_vecMul_boundaryTwo k))
    rw [Int.cast_mul, h2, zero_mul]
  -- the loop is a cycle on which the functional is `1`, and twice the loop is a boundary
  have hloop : IsCycle ℤ chains 1 (e.equivFun.symm loop) := by
    rw [isCycle_succ_iff]
    apply a.equivFun.injective
    rw [hd1, LinearEquiv.apply_symm_apply, boundaryOne_mulVec_loop, map_zero]
  have hfloop : f (e.equivFun.symm loop) = 1 := by
    rw [hf, LinearEquiv.apply_symm_apply, parity_dotProduct_loop, Int.cast_one]
  have hdisc : e.equivFun ((chains.d 2 1).hom (c.equivFun.symm disc)) = (2 : ℤ) • loop := by
    rw [hd2, LinearEquiv.apply_symm_apply, boundaryTwo_mulVec_disc]
  -- a cycle in the kernel of the functional is a boundary
  have hker : ∀ z, IsCycle ℤ chains 1 z → f z = 0 → ∃ w, (chains.d 2 1).hom w = z := by
    intro z hz hfz
    have hζ : boundaryOne *ᵥ e.equivFun z = 0 := by
      rw [← hd1, (isCycle_succ_iff ℤ 0 z).1 hz, map_zero]
    have key : e.equivFun z = boundaryTwo *ᵥ (fillMatrix *ᵥ e.equivFun z) +
        (parity ⬝ᵥ e.equivFun z) • loop := by
      have h := congrArg (fun M => M *ᵥ e.equivFun z) boundaryTwo_mul_fillMatrix_add
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.vecMulVec_mulVec, op_smul_eq_smul, hζ, Matrix.mulVec_zero, add_zero] at h
      exact h.symm
    have hm : (2 : ℤ) ∣ parity ⬝ᵥ e.equivFun z := by
      rw [hf] at hfz
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hfz
    obtain ⟨n, hn⟩ := hm
    refine ⟨c.equivFun.symm (fillMatrix *ᵥ e.equivFun z + n • disc), ?_⟩
    apply e.equivFun.injective
    rw [hd2, LinearEquiv.apply_symm_apply]
    funext j
    have hk := congrFun key j
    have hdj := congrFun boundaryTwo_mulVec_disc j
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hk hdj ⊢
    rw [hdj, hk, hn]
    ring
  -- the map induced on homology
  have hF : chains.d 2 1 ≫ ModuleCat.ofHom f = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun w => hfd w)
  have hFc : ∀ z, IsCycle ℤ chains 1 z →
      (homologyDesc ℤ 1 (ModuleCat.ofHom f) hF).hom (cycleClass ℤ chains 1 z) = f z :=
    fun z hz => homologyDesc_cycleClass ℤ 1 _ hF z hz
  refine ⟨LinearEquiv.ofBijective (homologyDesc ℤ 1 (ModuleCat.ofHom f) hF).hom
    ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ => ?_, fun y => ?_⟩⟩
  · obtain ⟨z, hz, rfl⟩ := exists_cycleClass ℤ 1 ξ
    obtain ⟨w, rfl⟩ := hker z hz ((hFc z hz).symm.trans hξ)
    exact cycleClass_d ℤ 1 w
  · fin_cases y
    · exact ⟨0, map_zero _⟩
    · exact ⟨cycleClass ℤ chains 1 (e.equivFun.symm loop), (hFc _ hloop).trans hfloop⟩

/-! ### The space is path-connected -/

/-- Every triangle has a vertex in common with the first one. -/
theorem exists_facet_zero_eq : ∀ i : Fin 10, ∃ j j', facet 0 j = facet i j' := by
  decide +kernel

/-- The six-vertex projective plane is path-connected: every closed triangle is convex and has
a vertex in common with the first one. -/
theorem pathConnectedSpace : PathConnectedSpace Space := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  have hface : ∀ i, AbstractSimplicialComplex.closedFace (Finset.univ.image (facet i)) ⊆
      (AbstractSimplicialComplex.ofFacets facet exists_facet_eq).stdRealization := fun i =>
    AbstractSimplicialComplex.closedFace_subset_realization _ (triangle i).2.1
  have hjoin : ∀ (i : Fin 10) (x y : Fin 6 → ℝ),
      x ∈ AbstractSimplicialComplex.closedFace (Finset.univ.image (facet i)) →
      y ∈ AbstractSimplicialComplex.closedFace (Finset.univ.image (facet i)) →
      JoinedIn (AbstractSimplicialComplex.ofFacets facet exists_facet_eq).stdRealization x y :=
    fun i x y hx hy =>
      (((AbstractSimplicialComplex.convex_closedFace _).isPathConnected ⟨x, hx⟩).joinedIn
        x hx y hy).mono (hface i)
  have hvertex : ∀ (i : Fin 10) (j : Fin 3), Pi.single (facet i j) (1 : ℝ) ∈
      AbstractSimplicialComplex.closedFace (Finset.univ.image (facet i)) := fun i j =>
    AbstractSimplicialComplex.single_mem_closedFace
      (Finset.mem_image_of_mem (facet i) (Finset.mem_univ j))
  refine ⟨Pi.single (facet 0 0) 1, hface 0 (hvertex 0 0), fun y hy => ?_⟩
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
  obtain ⟨i, hi⟩ := hs.2
  have hyi : y ∈ AbstractSimplicialComplex.closedFace (Finset.univ.image (facet i)) :=
    AbstractSimplicialComplex.closedFace_mono (fun v hv => by
      obtain ⟨j, hj⟩ := hi v hv
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩) hys
  obtain ⟨j, j', hjj'⟩ := exists_facet_zero_eq i
  refine (hjoin 0 _ _ (hvertex 0 0) (hvertex 0 j)).trans ?_
  rw [hjj']
  exact hjoin i _ _ (hvertex i j') hyi

/-! ### The singular homology -/

/-- A simplex of the six-vertex projective plane has at most three vertices. -/
theorem card_le_three {s : Finset (Fin 6)} (hs : s ∈ triangulation.faces) : s.card ≤ 3 := by
  obtain ⟨i, hi⟩ := hs.2
  have hsub : s ⊆ Finset.univ.image (facet i) := fun v hv => by
    obtain ⟨j, hj⟩ := hi v hv
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_image_le
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- **The first integral singular homology group of the six-vertex projective plane is cyclic
of order two.** -/
theorem nonempty_homology_one_linearEquiv :
    Nonempty ((singularChainComplexB ℤ Space).homology 1 ≃ₗ[ℤ] ZMod 2) := by
  have := TriangulationB.finite_cwComplex triangulation
  obtain ⟨e, -⟩ := exists_linearEquiv_isCellularRepresentative_id ℤ (X := Space) 1
  obtain ⟨e'⟩ := nonempty_homology_chains_one_linearEquiv
  exact ⟨e.symm.trans e'⟩

/-- The integral singular homology of the six-vertex projective plane vanishes in the degrees
from `2` on. -/
theorem subsingleton_homology_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    Subsingleton ((singularChainComplexB ℤ Space).homology k) := by
  rcases hk.eq_or_lt with rfl | hk
  · have := TriangulationB.finite_cwComplex triangulation
    obtain ⟨e, -⟩ := exists_linearEquiv_isCellularRepresentative_id ℤ (X := Space) 2
    have := ModuleCat.isZero_iff_subsingleton.1 isZero_homology_chains_two
    exact e.symm.toEquiv.subsingleton
  · exact TriangulationB.subsingleton_homology_of_card_le ℤ triangulation (d := 2)
      (fun s hs => card_le_three hs) hk

/-- The reduced integral singular homology of the six-vertex projective plane in a positive
degree is the homology of its singular chain complex. -/
noncomputable def reducedSingularHomologySuccLinearEquiv (k : ℕ) :
    TopCat.reducedSingularHomology ℤ (TopCat.of Space) (k + 1) ≃ₗ[ℤ]
      (singularChainComplexB ℤ Space).homology (k + 1) :=
  (TopCat.reducedSingularHomologySuccLinearEquiv ℤ Space k).trans
    (singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ)
      (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm (k + 1) Space)

/-- **The reduced integral homology of the six-vertex projective plane in degree one is cyclic
of order two.** -/
theorem nonempty_reducedSingularHomology_one_addEquiv :
    Nonempty (TopCat.reducedSingularHomology ℤ (TopCat.of Space) 1 ≃+ ZMod 2) := by
  obtain ⟨e⟩ := nonempty_homology_one_linearEquiv
  exact ⟨((reducedSingularHomologySuccLinearEquiv 0).trans e).toAddEquiv⟩

/-- **The reduced integral homology of the six-vertex projective plane vanishes in every degree
other than one.** -/
theorem subsingleton_reducedSingularHomology {k : ℕ} (hk : k ≠ 1) :
    Subsingleton (TopCat.reducedSingularHomology ℤ (TopCat.of Space) k) := by
  rcases k with _ | k
  · have := pathConnectedSpace
    exact TopCat.subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace ℤ Space
  · have := subsingleton_homology_of_two_le (k := k + 1) (by omega)
    exact (reducedSingularHomologySuccLinearEquiv k).toEquiv.subsingleton

end HemiIcosahedron
