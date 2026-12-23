import Canon.Export.Higher.MappingPathSpace
import Canon.Lemmas.SSet.ArrowVertex
import Canon.Lemmas.SSet.IsofibrationExamples

/-!
# Tests for invertible paths and the mapping path object

* `mem_invertiblePaths_zero_iff`, `exists_mem_of_degenerate`: a vertex is an invertible edge,
  for example a degenerate one.
* `exists_not_mem_invertiblePaths`: the nondegenerate edge of `Δ[1]` is none.
* `exists_edge_invertiblePaths`: the subcomplex is full: it has an edge between two different
  constant paths of `Δ[1]`.
* `nonempty_vertices_equiv`: vertices of the mapping path object are a point and an invertible
  edge out of its image; `surjective_start`: every point is a start.
* `subsingleton_vertices_const`: over the initial vertex of `Δ[1]` there is only the constant
  path.
-/

namespace Export.MappingPathSpaceSanity

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

universe u

variable {X Y : SSet.{u}}

/-- A vertex is an invertible path exactly when its edge is invertible. -/
theorem mem_invertiblePaths_zero_iff (v : ((ihom Δ[1]).obj Y) _⦋0⦌) :
    v ∈ (invertiblePaths Y).obj (op ⦋0⦌) ↔ IsInvertibleEdge Y (edgeOfArrowVertex v) := by
  constructor
  · intro h
    have h' := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h'
  · intro h g
    rw [show g = 𝟙 _ from Subsingleton.elim _ _, op_id, Functor.map_id_apply]
    exact h

/-- The degenerate edge at each point is an invertible path. -/
theorem exists_mem_of_degenerate (y : Y _⦋0⦌) :
    ∃ v ∈ (invertiblePaths Y).obj (op ⦋0⦌), edgeOfArrowVertex v = Y.σ 0 y := by
  refine ⟨ArrowVertex.ofEdge (Y.σ 0 y), ?_, ArrowVertex.edgeOfArrowVertex_ofEdge _⟩
  rw [mem_invertiblePaths_zero_iff, ArrowVertex.edgeOfArrowVertex_ofEdge]
  exact isInvertibleEdge_degenerateEdge Y y

/-- An invertible edge of `Δ[1]` has equal end points. -/
lemma ends_eq_of_isInvertibleEdge (e : (Δ[1] : SSet.{u}) _⦋1⦌) (h : IsInvertibleEdge Δ[1] e) :
    (Δ[1] : SSet.{u}).δ 1 e = (Δ[1] : SSet.{u}).δ 0 e := by
  obtain ⟨I⟩ := h
  have h₁ := (stdSimplex.asOrderHom I.inv.edge).monotone (Fin.zero_le 1)
  have h₂ := (stdSimplex.asOrderHom e).monotone (Fin.zero_le 1)
  refine SSet.stdSimplex.ext _ _ fun (j : Fin 1) ↦ le_antisymm ?_ ?_
  · fin_cases j
    exact h₂
  · fin_cases j
    exact (congrArg (fun z ↦ stdSimplex.asOrderHom z 0) I.inv.src_eq).symm.le.trans
      (h₁.trans (congrArg (fun z ↦ stdSimplex.asOrderHom z 0) I.inv.tgt_eq).le)

/-- The nondegenerate edge of `Δ[1]` is not an invertible path. -/
theorem exists_not_mem_invertiblePaths :
    ∃ v : ((ihom Δ[1]).obj (Δ[1] : SSet.{u})) _⦋0⦌,
      v ∉ (invertiblePaths (Δ[1] : SSet.{u})).obj (op ⦋0⦌) := by
  refine ⟨ArrowVertex.ofEdge (stdSimplex.edge 1 0 1 (Fin.zero_le _)), fun h ↦ ?_⟩
  rw [mem_invertiblePaths_zero_iff, ArrowVertex.edgeOfArrowVertex_ofEdge] at h
  exact absurd (congrArg (fun z ↦ stdSimplex.asOrderHom z 0) (ends_eq_of_isInvertibleEdge _ h))
    (show ¬ ((0 : Fin 2) = 1) by decide)

/-- The edge of a constant arrow is degenerate. -/
lemma edgeOfArrowVertex_constArrow (y : Y _⦋0⦌) :
    edgeOfArrowVertex ((constArrow Y).app (op ⦋0⦌) y) = Y.σ 0 y := by
  rw [edgeOfArrowVertex, ← yonedaEquiv_symm_comp, uncurry_natural_left,
    constArrow, uncurry_curry, whiskerLeft_snd, lift_snd_assoc]
  refine (congrArg yonedaEquiv (show stdSimplex.isTerminalObj₀.from Δ[1] ≫ yonedaEquiv.symm y =
    const y from ?_)).trans ?_
  · rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 0)), const_comp]
    refine congrArg const ?_
    exact (congrArg (fun z ↦ (yonedaEquiv.symm y).app (op ⦋0⦌) z)
      (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))).trans
      (yonedaEquiv.apply_symm_apply y)
  · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ Y.map φ.op y) (Subsingleton.elim _ _)

/-- The invertible paths in `Δ[1]` have an edge between two different constant paths. -/
theorem exists_edge_invertiblePaths :
    ∃ s ∈ (invertiblePaths (Δ[1] : SSet.{u})).obj (op ⦋1⦌),
      ((ihom Δ[1]).obj (Δ[1] : SSet.{u})).δ 1 s ≠ ((ihom Δ[1]).obj (Δ[1] : SSet.{u})).δ 0 s := by
  refine ⟨(constArrow _).app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (Fin.zero_le _)), fun g ↦ ?_, ?_⟩
  · rw [← NatTrans.naturality_apply, Set.mem_ofPred_eq, edgeOfArrowVertex_constArrow]
    exact isInvertibleEdge_degenerateEdge _ _
  · intro h
    rw [SimplicialObject.δ_def, SimplicialObject.δ_def, ← NatTrans.naturality_apply,
      ← NatTrans.naturality_apply] at h
    have h' := congrArg (fun v ↦ stdSimplex.asOrderHom (edgeOfArrowVertex v) 0) h
    simp only [edgeOfArrowVertex_constArrow] at h'
    exact absurd h' (show ¬ ((0 : Fin 2) = 1) by decide)

/-- The two components of a vertex: a point and an invertible edge out of its image. -/
noncomputable def vertexPair (f : X ⟶ Y) (v : (mappingPathSpace f) _⦋0⦌) :
    {p : X _⦋0⦌ × Y _⦋1⦌ // IsInvertibleEdge Y p.2 ∧ Y.δ 1 p.2 = f.app _ p.1} := by
  let a : X _⦋0⦌ := (pullback.fst f ((invertiblePaths Y).ι ≫ evalArrow Y 0)).app _ v
  let b : ((invertiblePaths Y : SSet.{u})) _⦋0⦌ :=
    (pullback.snd f ((invertiblePaths Y).ι ≫ evalArrow Y 0)).app _ v
  have hc : f.app _ a = (evalArrow Y 0).app _ b.1 :=
    ArrowVertex.pullback_vertex_condition (f := f) (g := (invertiblePaths Y).ι ≫ evalArrow Y 0) v
  exact ⟨(a, edgeOfArrowVertex b.1), (mem_invertiblePaths_zero_iff b.1).1 b.2,
    ((ArrowVertex.evalAt_zero_app b.1).symm.trans hc.symm)⟩

/-- A vertex is determined by its pair, and every such pair occurs. -/
lemma bijective_vertexPair (f : X ⟶ Y) : Function.Bijective (vertexPair f) := by
  constructor
  · intro v w h
    have h₁ : (pullback.fst f ((invertiblePaths Y).ι ≫ evalArrow Y 0)).app _ v =
        (pullback.fst f ((invertiblePaths Y).ι ≫ evalArrow Y 0)).app _ w :=
      congrArg (fun p ↦ p.1.1) h
    have h₂ : ((pullback.snd f ((invertiblePaths Y).ι ≫ evalArrow Y 0)).app (op ⦋0⦌) v).1 =
        ((pullback.snd f ((invertiblePaths Y).ι ≫ evalArrow Y 0)).app (op ⦋0⦌) w).1 := by
      apply ArrowVertex.equivEdge.injective
      exact congrArg (fun p ↦ p.1.2) h
    exact ArrowVertex.pullback_vertex_ext h₁ (Subtype.ext h₂)
  · rintro ⟨⟨a, e⟩, he, hs⟩
    have hm : ArrowVertex.ofEdge e ∈ (invertiblePaths Y).obj (op ⦋0⦌) := by
      rw [mem_invertiblePaths_zero_iff, ArrowVertex.edgeOfArrowVertex_ofEdge]
      exact he
    have hc : f.app _ a = ((invertiblePaths Y).ι ≫ evalArrow Y 0).app _ ⟨_, hm⟩ :=
      hs.symm.trans (((ArrowVertex.evalAt_zero_app (ArrowVertex.ofEdge e)).trans
        (congrArg (Y.δ 1) (ArrowVertex.edgeOfArrowVertex_ofEdge e))).symm)
    refine ⟨ArrowVertex.pullbackMk (f := f) (g := (invertiblePaths Y).ι ≫ evalArrow Y 0) a
      ⟨_, hm⟩ hc, Subtype.ext (Prod.ext (ArrowVertex.fst_pullbackMk a _ hc) ?_)⟩
    have hz := ArrowVertex.snd_pullbackMk (f := f)
      (g := (invertiblePaths Y).ι ≫ evalArrow Y 0) a ⟨ArrowVertex.ofEdge e, hm⟩ hc
    exact (congrArg (fun z : (invertiblePaths Y : SSet.{u}) _⦋0⦌ ↦ edgeOfArrowVertex z.1) hz).trans
      (ArrowVertex.edgeOfArrowVertex_ofEdge e)

/-- A vertex is a point together with an invertible edge out of its image. -/
noncomputable def vertexEquiv (f : X ⟶ Y) :
    (mappingPathSpace f) _⦋0⦌ ≃
      {p : X _⦋0⦌ × Y _⦋1⦌ // IsInvertibleEdge Y p.2 ∧ Y.δ 1 p.2 = f.app _ p.1} :=
  Equiv.ofBijective (vertexPair f) (bijective_vertexPair f)

/-- The vertices are the pairs of a point and an invertible edge out of its image, and `start`
takes the point. -/
theorem nonempty_vertices_equiv (f : X ⟶ Y) :
    ∃ e : (mappingPathSpace f) _⦋0⦌ ≃
        {p : X _⦋0⦌ × Y _⦋1⦌ // IsInvertibleEdge Y p.2 ∧ Y.δ 1 p.2 = f.app _ p.1},
      ∀ v, (mappingPathSpace.start f).app _ v = (e v).1.1 :=
  ⟨vertexEquiv f, fun _ ↦ rfl⟩

/-- Every point of `X` is the start of a vertex, by the constant path. -/
theorem surjective_start (f : X ⟶ Y) :
    Function.Surjective ((mappingPathSpace.start f).app (op ⦋0⦌)) := fun x ↦ by
  obtain ⟨v, hv⟩ := (bijective_vertexPair f).2 ⟨(x, Y.σ 0 (f.app _ x)),
    isInvertibleEdge_degenerateEdge _ _, ConcreteCategory.congr_hom (Y.δ_comp_σ_succ (i := 0)) _⟩
  exact ⟨v, congrArg (fun p ↦ p.1.1) hv⟩

/-- Over the initial vertex of `Δ[1]` the mapping path object has one vertex. -/
theorem subsingleton_vertices_const :
    Subsingleton ((mappingPathSpace
      (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) _⦋0⦌) := by
  refine ⟨fun v w ↦ (vertexEquiv _).injective (Subtype.ext (Prod.ext ?_ ?_))⟩
  · exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  · refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
    have hz : ∀ p : {p : (Δ[0] : SSet.{u}) _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋1⦌ //
        IsInvertibleEdge Δ[1] p.2 ∧ (Δ[1] : SSet.{u}).δ 1 p.2 =
          (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _ p.1}, ∀ k,
        stdSimplex.asOrderHom p.1.2 k = 0 := by
      rintro p k
      have h0 : stdSimplex.asOrderHom p.1.2 0 = 0 :=
        congrArg (fun z ↦ stdSimplex.asOrderHom z 0)
          (p.2.2.trans (ArrowVertex.const_app _ p.1.1))
      fin_cases k
      · exact h0
      · exact (congrArg (fun z ↦ stdSimplex.asOrderHom z 0)
          (ends_eq_of_isInvertibleEdge _ p.2.1)).symm.trans h0
    exact (hz _ j).trans (hz _ j).symm

end Export.MappingPathSpaceSanity
