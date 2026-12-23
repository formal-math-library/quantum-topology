/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Glued
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Pattern
import Canon.Lemmas.Triangulation.Realization

/-!
# Systems with the tetrahedra of a triangulation

When the tetrahedra of a system are those of a triangulation its points are read on the vertices
of the triangulation, and degrees of paths are the same on the edges of both.

## Main results

* `DefectTQFT.SurgeryHQFT.cell_eq_iff_map`: equal points of tetrahedra.
* `DefectTQFT.SurgeryHQFT.edgePath_eq_edge`: the paths of the edges.
* `DefectTQFT.SurgeryHQFT.onEdges_vertex`: the degrees on the edges.
-/

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open TetraSystem

/-- Three vertices of a tetrahedron in their order are those of a face. -/
theorem exists_succAbove_eq_of_lt {a b c : Fin 4} (hab : a < b) (hbc : b < c) :
    ∃ j : Fin 4, j.succAbove 0 = a ∧ j.succAbove 1 = b ∧ j.succAbove 2 = c := by
  revert hab hbc
  revert a b c
  decide

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {S : TriangulationB W}
  {σ : Fin T.card ≃ S.Simplex 3} (hσ : ∀ t, (σ t).toSingular = T.cell t)

include hσ in
/-- Points of the tetrahedra agree exactly for equal coordinates on the vertices. -/
theorem cell_eq_iff_map {t t' : Fin T.card} {y y' : stdSimplex ℝ (Fin 4)} :
    T.cell t y = T.cell t' y' ↔
      stdSimplex.map (σ t).vertex y = stdSimplex.map (σ t').vertex y' := by
  rw [← hσ t, ← hσ t']
  constructor
  · intro e
    have h := congrArg Subtype.val (S.toHomeomorph.injective e)
    exact stdSimplex.ext h
  · intro e
    exact congrArg S.toHomeomorph (Subtype.ext
      (congrArg (fun z : stdSimplex ℝ (Fin S.numVertices) => (z : Fin S.numVertices → ℝ)) e))

/-- Two vertices of a tetrahedron span a face of the triangulation. -/
theorem pair_mem_faces (t : Fin T.card) (a b : Fin 4) :
    ({(σ t).vertex a, (σ t).vertex b} : Finset _) ∈ S.complex.faces :=
  S.down_closed _ (σ t).2.1 _ (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
    (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _))) (Finset.insert_nonempty _ _)

include hσ in
/-- The path of an edge of a tetrahedron is that of the triangulation. -/
theorem edgePath_eq_edge (t : Fin T.card) (a b : Fin 4) (s : unitInterval) :
    S.edgePath (pair_mem_faces (σ := σ) t a b) s = T.edge t a b s := by
  rw [TetraSystem.edge_apply, ← hσ t]
  refine congrArg S.toHomeomorph (Subtype.ext (funext fun i => ?_))
  change (1 - (s : ℝ)) * (S.complex.vertex ((σ t).vertex a) : Fin S.numVertices → ℝ) i +
    (s : ℝ) * (S.complex.vertex ((σ t).vertex b) : Fin S.numVertices → ℝ) i =
      stdSimplex.map (σ t).vertex (edgeCurve a b s) i
  rw [map_edgeCurve, AbstractSimplicialComplex.vertex_apply,
    AbstractSimplicialComplex.vertex_apply]
  show _ = stdSimplex.map ![(σ t).vertex a, (σ t).vertex b]
    (stdSimplexHomeomorphUnitInterval.symm s) i
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]
  show _ = (if (σ t).vertex a = i then 1 - (s : ℝ) else 0) +
    if (σ t).vertex b = i then (s : ℝ) else 0
  simp [eq_comm]

variable {G : Type w'} [Group G] (ρ : PathDegree W G)

include hσ in
/-- The degrees on the edges are those of the tetrahedra, read backwards. -/
theorem onEdges_vertex (t : Fin T.card) (a b : Fin 4) :
    ρ.onEdges S ((σ t).vertex a) ((σ t).vertex b) = ρ.deg (T.edge t b a) := by
  rw [PathDegree.onEdges, dif_pos (pair_mem_faces t a b),
    ρ.deg_eq_of_apply_eq _ (T.edge t a b) (edgePath_eq_edge hσ t a b)]
  exact inv_eq_of_mul_eq_one_right (by rw [← ρ.deg_edge_trans, ρ.deg_edge_self])

end DefectTQFT.SurgeryHQFT

end
