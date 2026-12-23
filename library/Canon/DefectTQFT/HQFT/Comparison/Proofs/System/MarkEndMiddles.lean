/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FillingGlued
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkMiddles

/-!
# The middles of a glued system on an end

In a glued system in which the triangles of a mark of an end are free faces, the middles of edges
and faces and the vertices that lie on the end are those of the mark.

## Main results

* `FieldTheoryResults.RimSystem.exists_edgePoint_eq`: a middle of an edge on the end.
* `FieldTheoryResults.RimSystem.exists_trianglePoint_eq`: a middle of a face on the end.
* `FieldTheoryResults.RimSystem.exists_vertex_eq`: a vertex on the end.
-/

open PreAbstractSimplicialComplex Function Set HQFT HQFT.StateSum
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open Relation (EqvGen)
open scoped Manifold

universe v'

noncomputable section

namespace FieldTheoryResults.RimSystem

/-- A point of the standard simplex with a coordinate one is a vertex. -/
theorem eq_vertex_of_eq_one {n : ℕ} {y : stdSimplex ℝ (Fin n)} {i : Fin n} (h : y i = 1) :
    y = stdSimplex.vertex i := by
  refine stdSimplex.ext (funext fun l => ?_)
  rw [stdSimplex.vertex_coe]
  rcases eq_or_ne l i with rfl | hl
  · simpa using h
  · rw [Pi.single_eq_of_ne hl]
    have hle : y l + y i ≤ ∑ m, y m := by
      rw [← Finset.sum_pair hl]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ => y.2.1 m
    have hs : ∑ m, y m = 1 := y.2.2
    have h0 : 0 ≤ y l := y.2.1 l
    linarith

/-- Glued points are vertices together. -/
theorem exists_eq_one_of_eqvGen {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
    {x x' : Fin T.card × stdSimplex ℝ (Fin 4)} (h : EqvGen T.Glue x x') :
    (∃ i, x.2 i = 1) ↔ ∃ i, x'.2 i = 1 := by
  induction h with
  | rel x x' hxx' =>
    obtain ⟨j, j', q, -, hx, hx'⟩ := hxx'
    have key : ∀ {j : Fin 4},
        (∃ i, stdSimplex.map j.succAbove q i = 1) ↔ ∃ l, q l = 1 := fun {j} =>
      ⟨fun ⟨i, hi⟩ => by
        rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨l, rfl⟩
        · exact absurd ((stdSimplex.map_succAbove_apply_self i q).symm.trans hi) (by norm_num)
        · exact ⟨l, (stdSimplex.map_succAbove_apply _ q l).symm.trans hi⟩,
        fun ⟨l, hl⟩ => ⟨j.succAbove l, (stdSimplex.map_succAbove_apply _ q l).trans hl⟩⟩
    rw [hx, hx']
    exact key.trans key.symm
  | refl x => rfl
  | symm x x' _ ih => exact ih.symm
  | trans x x' x'' _ _ ih ih' => exact ih.trans ih'

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{0} X x 2}
  {N : XManifold.{0} X x 2} {B : Set W.W} {T : TetraSystem W.W B} {m : Mark x N}
  {incl : C(N.M, W.W)}
  (hfree : ∀ r : m.T.Simplex 2,
    ∃ a, T.mate a = none ∧ Orbifold.faceMapping T a = incl ∘ r.toSingular)

/-- A mark whose triangles are free faces is contained. -/
theorem containsMark_of_free
    (hfree : ∀ r : m.T.Simplex 2,
      ∃ a, T.mate a = none ∧ Orbifold.faceMapping T a = incl ∘ r.toSingular) :
    ContainsMark T m incl := fun r =>
  let ⟨a, _, ha⟩ := hfree r
  ⟨a, ha⟩

include hfree in
/-- A point of the end is a point of a free face over a triangle of the mark. -/
theorem exists_free_point (p : N.M) : ∃ (a : Fin T.card × Fin 4) (r : m.T.Simplex 2)
    (w : stdSimplex ℝ (Fin 3)), T.mate a = none ∧ r.toSingular w = p ∧
      T.cell a.1 (stdSimplex.map a.2.succAbove w) = incl p := by
  obtain ⟨ξ, rfl⟩ := m.T.toHomeomorph.surjective p
  obtain ⟨s, hs, hξ⟩ := Set.mem_iUnion₂.1 ξ.2
  obtain ⟨r, hr⟩ := exists_vertices_mem m hs
  obtain ⟨w, hw⟩ := exists_map_vertex_eq r (p := ⟨(ξ : Fin m.T.numVertices → ℝ), hξ.1⟩)
    fun v hv => by
      obtain ⟨i, rfl⟩ := hr v (by_contra fun h => hv (hξ.2 v h))
      exact Finset.orderEmbOfFin_mem _ _ i
  obtain ⟨a, ha, hface⟩ := hfree r
  have hp : r.toSingular w = m.T.toHomeomorph ξ :=
    congrArg m.T.toHomeomorph (Subtype.ext (congrArg
      (fun z : stdSimplex ℝ (Fin m.T.numVertices) => (z : Fin m.T.numVertices → ℝ)) hw))
  exact ⟨a, r, w, ha, hp, (congrFun hface w).trans (congrArg incl hp)⟩

include hfree in
/-- **A middle of a face on the end** is one of the mark. -/
theorem exists_trianglePoint_eq {y : N.M} (hy : incl y ∈ T.faceCentres) :
    ∃ f, trianglePoint m.T f = y := by
  obtain ⟨a, r, w, ha, rfl, hcell⟩ := exists_free_point hfree y
  obtain ⟨t, j, hj⟩ := T.mem_faceCentres.1 hy
  refine ⟨⟨(r.vertex 0, r.vertex 1, r.vertex 2), r.vertex.strictMono (by decide),
    r.vertex.strictMono (by decide), ?_⟩, ?_⟩
  · exact m.T.down_closed _ r.2.1 _ (by
      simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex, Finset.orderEmbOfFin_mem])
      (Finset.insert_nonempty _ _)
  have hw : w = stdSimplex.barycenter := by
    rcases T.cell_injective t a.1 _ _ (card_faceMiddle_eq_zero j) (hj.trans hcell.symm) with
      ⟨-, he⟩ | ⟨i, i', hm, hi, hi', hco⟩
    · have ha2 : a.2 = j := (faceMiddle_eq_zero_iff j a.2).1
        (he.symm ▸ stdSimplex.map_succAbove_apply_self a.2 w)
      refine stdSimplex.ext (funext fun l => ?_)
      have := DFunLike.congr_fun he (a.2.succAbove l)
      rw [faceMiddle, ← ha2] at this
      exact ((stdSimplex.map_succAbove_apply _ w l).symm.trans this.symm).trans
        (stdSimplex.map_succAbove_apply _ _ l)
    · obtain rfl := (faceMiddle_eq_zero_iff j i).1 hi
      rcases Fin.eq_self_or_eq_succAbove i' a.2 with he | ⟨l, hl⟩
      · have := T.mate_symm _ _ hm
        rw [show (a.1, i') = a from Prod.ext rfl he.symm, ha] at this
        cases this
      · have := hco l
        rw [← hl] at this
        exact absurd ((faceMiddle_eq_zero_iff i _).1
          (this.trans (stdSimplex.map_succAbove_apply_self a.2 w))) (Fin.succAbove_ne i l)
  subst hw
  refine congrArg m.T.toHomeomorph (Subtype.ext ?_)
  exact congrArg (fun g : Fin 3 → Fin m.T.numVertices =>
    (stdSimplex.map g stdSimplex.barycenter : Fin m.T.numVertices → ℝ))
    (funext fun i => by fin_cases i <;> rfl)

variable (hT : T.IsGlued)

include hfree hT in
/-- **A vertex on the end** is one of the mark. -/
theorem exists_vertex_eq {y : N.M} (hy : incl y ∈ T.vertexPoints) :
    ∃ v, m.T.vertex v = y := by
  obtain ⟨a, r, w, -, rfl, hcell⟩ := exists_free_point hfree y
  obtain ⟨t, i, hi⟩ := T.mem_vertexPoints.1 hy
  obtain ⟨l, hl⟩ := (exists_eq_one_of_eqvGen
    (hT (t, stdSimplex.vertex i) (a.1, _) (hi.trans hcell.symm))).1
      ⟨i, by simp [stdSimplex.vertex_coe]⟩
  rcases Fin.eq_self_or_eq_succAbove a.2 l with rfl | ⟨q, rfl⟩
  · exact absurd ((stdSimplex.map_succAbove_apply_self a.2 w).symm.trans hl) (by norm_num)
  rw [eq_vertex_of_eq_one ((stdSimplex.map_succAbove_apply a.2 w q).symm.trans hl)]
  refine ⟨r.vertex q, congrArg m.T.toHomeomorph (Subtype.ext (funext fun z => ?_))⟩
  show _ = (stdSimplex.map r.vertex (stdSimplex.vertex q) : Fin m.T.numVertices → ℝ) z
  rw [stdSimplex.map_vertex, AbstractSimplicialComplex.vertex_apply, stdSimplex.vertex_coe]
  simp [Pi.single_apply]

include hfree hT in
/-- **A middle of an edge on the end** is one of the mark. -/
theorem exists_edgePoint_eq {y : N.M} (hy : incl y ∈ T.edgeCentres) :
    ∃ e, edgePoint m.T e = y := by
  obtain ⟨a, r, w, -, rfl, hcell⟩ := exists_free_point hfree y
  obtain ⟨t, p, q, hpq, he⟩ := T.mem_edgeCentres.1 hy
  let ρ : PathDegree W.W Unit :=
    { deg := fun _ => (), deg_congr := fun _ => rfl, deg_trans := fun _ _ => rfl }
  obtain ⟨p', q', hpq', hw, -⟩ : () ∈ ρ.degreesAt T (a.1, stdSimplex.map a.2.succAbove w) := by
    exact (Set.ext_iff.1 (ρ.degreesAt_eqvGen (hT (t, edgeMiddle p q)
      (a.1, stdSimplex.map a.2.succAbove w) (he.trans hcell.symm))) ()).1 ⟨p, q, hpq, rfl, rfl⟩
  dsimp only at hw
  have hne : ∀ i, edgeMiddle p' q' i ≠ 0 → i ≠ a.2 := by
    rintro i hi rfl
    exact hi (hw ▸ stdSimplex.map_succAbove_apply_self _ w)
  obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq (hne p' (by simp [edgeMiddle_apply hpq'.ne]))
  obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq (hne q' (by simp [edgeMiddle_apply hpq'.ne]))
  have huv : u < v := (Fin.strictMono_succAbove a.2).lt_iff_lt.1 hpq'
  have hw' : w = edgeMiddle u v := by
    refine stdSimplex.ext (funext fun l => ?_)
    rw [← map_edgeMiddle] at hw
    exact (stdSimplex.map_succAbove_apply _ w l).symm.trans
      ((DFunLike.congr_fun hw _).trans (stdSimplex.map_succAbove_apply _ _ l))
  subst hw'
  refine ⟨⟨(r.vertex u, r.vertex v), r.vertex.strictMono huv, m.T.down_closed _ r.2.1 _ (by
    simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex, Finset.orderEmbOfFin_mem])
    (Finset.insert_nonempty _ _)⟩, congrArg m.T.toHomeomorph (Subtype.ext (congrArg
      (fun z : stdSimplex ℝ (Fin m.T.numVertices) => (z : Fin m.T.numVertices → ℝ)) ?_))⟩
  rw [map_edgeMiddle]
  rfl

end FieldTheoryResults.RimSystem

end
