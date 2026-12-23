/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkValue
import Canon.Lemmas.Triangulation.Purity

/-!
# The middles of a mark in a system

When the triangles of a mark of a surface in a cobordism are faces of a system, the middles and
vertices of the mark are middles and vertices of the system, with the degrees of the edges of the
mark and the states of its triangles.  So labels and states allowed by the system at these middles
are those of exactly one colouring of the mark.

## Main definitions

* `FieldTheoryResults.RimSystem.ContainsMark`: the triangles of a mark are faces of the system.

## Main results

* `FieldTheoryResults.RimSystem.ContainsMark.colourDeg_edgePoint`: the degree at the middle of an edge.
* `FieldTheoryResults.RimSystem.ContainsMark.stateSet_trianglePoint`: the states at that of a triangle.
* `FieldTheoryResults.RimSystem.ContainsMark.exists_isMarkValue`: the colouring of allowed values.
* `FieldTheoryResults.RimSystem.eq_of_isMarkValue`: it is unique.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function Set HQFT
  HQFT.StateSum
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open scoped Manifold

universe w w' v' v₁ u₁

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{0} X x 2}
  {N : XManifold.{0} X x 2} {B : Set W.W}

/-- The triangles of the mark `m`, carried by `incl`, are faces of the system `T`. -/
def ContainsMark (T : TetraSystem W.W B) (m : Mark x N) (incl : C(N.M, W.W)) : Prop :=
  ∀ r : m.T.Simplex 2, ∃ a, Orbifold.faceMapping T a = incl ∘ r.toSingular

/-- The vertices of a triangle of a triangulation of a surface reach every simplex of it. -/
theorem exists_vertices_mem (m : Mark x N) {s : Finset (Fin m.T.numVertices)}
    (hs : s ∈ m.T.faces) :
    ∃ r : m.T.Simplex 2, ∀ v ∈ s, ∃ i, r.vertex i = v := by
  obtain ⟨q, hq, hqc, hsq⟩ := m.isOfClass.exists_top_containing hs
  rw [finrank_euclideanSpace_fin] at hqc
  refine ⟨⟨q, hq, hqc⟩, fun v hv => ?_⟩
  have : v ∈ range (q.orderEmbOfFin hqc) := by
    rw [Finset.range_orderEmbOfFin]
    exact hsq hv
  exact this

namespace ContainsMark

variable {T : TetraSystem W.W B} {m : Mark x N} {incl : C(N.M, W.W)} (h : ContainsMark T m incl)

include h in
/-- A point of a simplex of the mark is a point of a face of the system. -/
theorem exists_cell (r : m.T.Simplex 2) :
    ∃ t : Fin T.card, ∃ j : Fin 4, ∀ z,
      incl (r.toSingular z) = T.cell t (stdSimplex.map j.succAbove z) :=
  let ⟨a, ha⟩ := h r
  ⟨a.1, a.2, fun z => (congrFun ha z).symm⟩

include h in
/-- An edge of the mark is an edge of the system. -/
theorem exists_edge (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    ∃ (t : Fin T.card) (a b : Fin 4), a < b ∧ incl (edgePoint m.T e) = T.edgeCentre t a b ∧
      ∀ s, incl (m.T.edgePath e.2.2 s) = T.edge t a b s := by
  obtain ⟨r, hr⟩ := exists_vertices_mem m e.2.2
  obtain ⟨p, hp⟩ := hr e.1.1 (Finset.mem_insert_self _ _)
  obtain ⟨q, hq⟩ := hr e.1.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨t, j, hcell⟩ := h.exists_cell r
  have hpq : p < q := r.vertex.lt_iff_lt.1 (hp ▸ hq ▸ e.2.1)
  refine ⟨t, j.succAbove p, j.succAbove q, Fin.strictMono_succAbove j hpq, ?_, fun s => ?_⟩
  · rw [edgeCentre, ← map_edgeMiddle, ← hcell]
    refine congrArg incl (congrArg m.T.toHomeomorph (Subtype.ext (congrArg
      (fun z : stdSimplex ℝ (Fin m.T.numVertices) => (z : Fin m.T.numVertices → ℝ)) ?_)))
    rw [map_edgeMiddle, edgeMiddle, hp, hq]
  · rw [edge_apply, ← map_edgeCurve, ← hcell]
    refine congrArg incl (congrArg m.T.toHomeomorph (Subtype.ext (funext fun i => ?_)))
    change (1 - (s : ℝ)) * (m.T.complex.vertex e.1.1 : Fin m.T.numVertices → ℝ) i +
      (s : ℝ) * (m.T.complex.vertex e.1.2 : Fin m.T.numVertices → ℝ) i =
        stdSimplex.map r.vertex (edgeCurve p q s) i
    rw [map_edgeCurve, AbstractSimplicialComplex.vertex_apply,
      AbstractSimplicialComplex.vertex_apply]
    show _ = stdSimplex.map ![r.vertex p, r.vertex q] (stdSimplexHomeomorphUnitInterval.symm s) i
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two,
      ← hp, ← hq]
    show _ = (if r.vertex p = i then 1 - (s : ℝ) else 0) +
      if r.vertex q = i then (s : ℝ) else 0
    simp [eq_comm]

include h in
/-- A triangle of the mark is a face of the system, with its edges. -/
theorem exists_face (f : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ∃ (t : Fin T.card) (j : Fin 4), incl (trianglePoint m.T f) = T.faceCentre t j ∧
      incl (edgePoint m.T f.edge0) = T.edgeCentre t (j.succAbove 1) (j.succAbove 2) ∧
      incl (edgePoint m.T f.edge1) = T.edgeCentre t (j.succAbove 0) (j.succAbove 2) ∧
      incl (edgePoint m.T f.edge2) = T.edgeCentre t (j.succAbove 0) (j.succAbove 1) := by
  have hmono : StrictMono ![f.1.1, f.1.2.1, f.1.2.2] := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [f.2.1, f.2.2.1]
  let r : m.T.Simplex 2 := ⟨_, f.2.2.2, Finset.card_eq_three.2 ⟨f.1.1, f.1.2.1, f.1.2.2,
    f.2.1.ne, (f.2.1.trans f.2.2.1).ne, f.2.2.1.ne, rfl⟩⟩
  have hv : ![f.1.1, f.1.2.1, f.1.2.2] = ⇑r.vertex := by
    refine Finset.orderEmbOfFin_unique r.2.2 (fun i => ?_) hmono
    fin_cases i <;> simp [r]
  obtain ⟨t, j, hcell⟩ := h.exists_cell r
  have hedge : ∀ (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) (p q : Fin 3),
      e.1 = (r.vertex p, r.vertex q) →
        incl (edgePoint m.T e) = T.edgeCentre t (j.succAbove p) (j.succAbove q) :=
    fun e p q he => by
    rw [edgeCentre, ← map_edgeMiddle, ← hcell]
    refine congrArg incl (congrArg m.T.toHomeomorph (Subtype.ext (congrArg
      (fun z : stdSimplex ℝ (Fin m.T.numVertices) => (z : Fin m.T.numVertices → ℝ)) ?_)))
    rw [map_edgeMiddle, edgeMiddle, congrArg Prod.fst he, congrArg Prod.snd he]
  refine ⟨t, j, ?_, hedge _ 1 2 ?_, hedge _ 0 2 ?_, hedge _ 0 1 ?_⟩
  · rw [faceCentre, faceMiddle, ← hcell]
    exact congrArg incl (congrArg m.T.toHomeomorph (Subtype.ext (congrArg
      (fun g : Fin 3 → Fin m.T.numVertices =>
        (stdSimplex.map g stdSimplex.barycenter : Fin m.T.numVertices → ℝ)) hv)))
  all_goals (rw [← hv]; rfl)

include h in
/-- A vertex of the mark is a vertex of the system. -/
theorem vertex_mem (v : Fin m.T.numVertices) : incl (m.T.vertex v) ∈ T.vertexPoints := by
  obtain ⟨r, hr⟩ := exists_vertices_mem m (m.T.singleton_mem v)
  obtain ⟨i, rfl⟩ := hr v (Finset.mem_singleton_self v)
  obtain ⟨t, j, hcell⟩ := h.exists_cell r
  refine T.mem_vertexPoints.2 ⟨t, j.succAbove i, ?_⟩
  rw [← stdSimplex.map_vertex j.succAbove i, ← hcell]
  refine congrArg incl (congrArg m.T.toHomeomorph (Subtype.ext (funext fun l => ?_)))
  show (stdSimplex.map r.vertex (stdSimplex.vertex i) : Fin m.T.numVertices → ℝ) l = _
  rw [stdSimplex.map_vertex, AbstractSimplicialComplex.vertex_apply, stdSimplex.vertex_coe]
  simp [Pi.single_apply]

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G) (ρ : PathDegree W.W G)
  (hρ : ∀ u v (p : Path (m.T.vertex u) (m.T.vertex v)),
    ρ.deg (p.map incl.continuous) = holonomy φ N.charMap (m.path u) (m.path v) p)

include h hρ in
/-- **The degree at the middle of an edge of the mark.** -/
theorem colourDeg_edgePoint (hT : T.IsGlued)
    (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    colourDeg ρ T (incl (edgePoint m.T e)) = m.deg φ e.1.1 e.1.2 := by
  obtain ⟨t, a, b, hab, he, hs⟩ := h.exists_edge e
  rw [he, colourDeg_edgeCentre ρ T hT hab, Mark.deg, edgeDegree_of_mem φ _ _ _ e.2.2, ← hρ,
    ρ.deg_eq_of_apply_eq ((m.T.edgePath e.2.2).map incl.continuous) (T.edge t a b) hs]
  exact (inv_eq_of_mul_eq_one_right (by rw [← ρ.deg_edge_trans, ρ.deg_edge_self])).symm

variable {J I₀ : Type*} (st : J → J → J → Finset I₀)

include h in
/-- **The states at the middle of a triangle of the mark.** -/
theorem stateSet_trianglePoint (χ : W.W → J)
    (f : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    stateSet T st χ (incl (trianglePoint m.T f)) = st (χ (incl (edgePoint m.T f.edge0)))
      (χ (incl (edgePoint m.T f.edge1))) (χ (incl (edgePoint m.T f.edge2))) := by
  obtain ⟨t, j, hf, h₀, h₁, h₂⟩ := h.exists_face f
  rw [hf, h₀, h₁, h₂, stateSet_faceCentre]

end ContainsMark

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ) {m : Mark x N} {incl : C(N.M, W.W)}

/-- The values at the middles of a mark determine the colouring. -/
theorem eq_of_isMarkValue {c c' : m.Col φ R} {χ : W.W → R.Label} {s : W.W → ℕ}
    (hc : IsMarkValue φ R m incl c χ s) (hc' : IsMarkValue φ R m incl c' χ s) : c = c' := by
  obtain ⟨ℓ, σ⟩ := c
  obtain ⟨ℓ', σ'⟩ := c'
  obtain rfl : ℓ = ℓ' := funext fun e =>
    eq_of_heq (Sigma.mk.inj ((hc.1 e).symm.trans (hc'.1 e))).2
  exact Sigma.ext rfl (heq_of_eq (funext fun t => Fin.ext ((hc.2 t).symm.trans (hc'.2 t))))

variable {T : TetraSystem W.W B} (h : ContainsMark T m incl) (hT : T.IsGlued)
  (ρ : PathDegree W.W G)
  (hρ : ∀ u v (p : Path (m.T.vertex u) (m.T.vertex v)),
    ρ.deg (p.map incl.continuous) = holonomy φ N.charMap (m.path u) (m.path v) p)

include h hT hρ in
/-- **Allowed values at the middles of a mark are those of a colouring.** -/
theorem ContainsMark.exists_isMarkValue {χ : W.W → R.Label} {s : W.W → ℕ}
    (hχ : ∀ e, χ (incl (edgePoint m.T e)) ∈
      R.labelsOfDegree (colourDeg ρ T (incl (edgePoint m.T e))))
    (hs : ∀ f, s (incl (trianglePoint m.T f)) ∈
      stateSet T (fun a b e => Finset.range (R.rank a b e)) χ (incl (trianglePoint m.T f))) :
    ∃ c : m.Col φ R, IsMarkValue φ R m incl c χ s := by
  have hdeg : ∀ e, (χ (incl (edgePoint m.T e))).1 = m.deg φ e.1.1 e.1.2 := fun e =>
    (R.mem_labelsOfDegree.1 (hχ e)).trans (h.colourDeg_edgePoint φ ρ hρ hT e)
  let ℓ : m.EdgeColouring φ R := fun e => Fin.cast (congrArg R.n (hdeg e))
    (χ (incl (edgePoint m.T e))).2
  have hℓ : ∀ e, χ (incl (edgePoint m.T e)) = m.label φ R ℓ e := fun e =>
    Sigma.ext (hdeg e) ((Fin.heq_ext_iff (congrArg R.n (hdeg e))).2 rfl)
  have hlt : ∀ f, s (incl (trianglePoint m.T f)) <
      R.rank (m.label φ R ℓ f.edge0) (m.label φ R ℓ f.edge1) (m.label φ R ℓ f.edge2) := fun f => by
    have := hs f
    rw [h.stateSet_trianglePoint, Finset.mem_range, hℓ, hℓ, hℓ] at this
    exact this
  exact ⟨⟨ℓ, fun f => ⟨_, hlt f⟩⟩, hℓ, fun _ => rfl⟩

end FieldTheoryResults.RimSystem

end
