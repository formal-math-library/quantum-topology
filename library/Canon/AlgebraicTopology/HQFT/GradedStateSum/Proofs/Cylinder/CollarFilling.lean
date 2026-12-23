/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.CollaredMatrix
import Canon.Lemmas.HQFT.StateSum.Cylinder.CollarEnds
import Canon.Lemmas.HQFT.StateSum.Cylinder.CollarPaths
import Canon.Lemmas.HQFT.StateSum.Existence.GlueValue
import Canon.Lemmas.StateSum.Graded.GhostCone

/-!
# The collar fills the cylinder

For every mark of an X-surface the cylinder over the surface has a filling between two copies of
the mark whose value is that of the collar of the mark.  Each end of this filling contains with
some vertices every simplex that they span, and the other neighbours of a vertex of an end come
after it.

## Main results

* `HQFT.StateSum.Mark.exists_collarFilling`
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open PreAbstractSimplicialComplex.CollarVertex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ) {M : XManifold.{u} X x 2} (m : Mark x M)

/-- The collar as a filling of the cylinder, for fundamental signs. -/
def Mark.collarFilling {ε : m.collarTriangulation.Simplex 3 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle
      (InstantonFloer.OrientedCylinder.orientation M.orientation).toOrientation
      (m.collarTriangulation.signedChain ε)) : Filling M.cylinderCobordism m m where
  T := m.collarTriangulation
  isOfClass := m.isOfClass_collarTriangulation
  sign := ε
  isFundamentalCycle := hε
  ι₀ := m.collarBottom
  ι₁ := m.collarTop
  injective₀ := (m.strictMono_collarEnd bottom_strictMono m.collarVertex_collarBottom).injective
  injective₁ := (m.strictMono_collarEnd top_strictMono m.collarVertex_collarTop).injective
  lt₀ _ _ h _ := m.strictMono_collarEnd bottom_strictMono m.collarVertex_collarBottom h
  lt₁ _ _ h _ := m.strictMono_collarEnd top_strictMono m.collarVertex_collarTop h
  mem₀ _ hs := m.image_collarEnd_mem (e := bottom) (fun _ => rfl) (fun _ _ h => by simp at h)
    (Or.inl fun _ _ h => by simp at h) m.collarVertex_collarBottom hs
  mem₁ _ hs := m.image_collarEnd_mem (e := top) (fun _ => rfl) (fun _ _ h => by simp at h)
    (Or.inr fun _ _ h => by simp at h) m.collarVertex_collarTop hs
  apply₀ := m.apply_collarBottom
  apply₁ := m.apply_collarTop
  path := m.collarPath
  path₀ v := m.collarPath_homotopic (v := v) (by rw [m.collarVertex_collarBottom]; rfl)
  path₁ v := m.collarPath_homotopic (v := v) (by rw [m.collarVertex_collarTop]; rfl)

variable {ε : m.collarTriangulation.Simplex 3 → ℤˣ}
  (hε : Manifold.IsFundamentalCycle
    (InstantonFloer.OrientedCylinder.orientation M.orientation).toOrientation
    (m.collarTriangulation.signedChain ε))

/-- The numbered vertices of the collar rename its triangulation to its complex. -/
theorem Mark.isOrdEmbedding_collarVertex :
    IsOrdEmbedding m.T.complex.collarVertex
      m.collarTriangulation.complex.toPreAbstractSimplicialComplex m.collarComplex :=
  ⟨m.T.complex.collarVertex.injective, fun _ _ h _ => m.T.complex.collarVertex.lt_iff_lt.2 h,
    fun _ hs => hs⟩

open Classical in
theorem Mark.collarEdgeWeight_comp (c₀ c₁ : m.Col φ R)
    (e : (m.collarFilling hε).T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    m.collarEdgeWeight φ R c₀ c₁ (m.T.complex.collarVertex e.1.1)
        (m.T.complex.collarVertex e.1.2) =
      (m.collarFilling hε).edgeWeight φ R c₀ c₁ e.1.1 e.1.2 := by
  have hb : Function.Injective fun e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
      ((CollarVertex.bottom e.1.1, CollarVertex.bottom e.1.2) :
        CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices) ×
          CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices)) :=
    (bottom_injective.prodMap bottom_injective).comp Subtype.val_injective
  have ht : Function.Injective fun e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
      ((CollarVertex.top e.1.1, CollarVertex.top e.1.2) :
        CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices) ×
          CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices)) :=
    (top_injective.prodMap top_injective).comp Subtype.val_injective
  funext j
  by_cases h₀ : e ∈ Set.range (OrdEdge.push (m.collarFilling hε).isOrdEmbedding₀)
  · obtain ⟨e', rfl⟩ := h₀
    refine Eq.trans ?_ ((m.collarFilling hε).edgeWeight_ι₀ φ R c₀ c₁ e' j).symm
    show m.collarEdgeWeight φ R c₀ c₁ (m.T.complex.collarVertex (m.collarBottom e'.1.1))
      (m.T.complex.collarVertex (m.collarBottom e'.1.2)) j = _
    rw [m.collarVertex_collarBottom, m.collarVertex_collarBottom]
    exact congrFun (hb.extend_apply _ _ e') j
  by_cases h₁ : e ∈ Set.range (OrdEdge.push (m.collarFilling hε).isOrdEmbedding₁)
  · obtain ⟨e', rfl⟩ := h₁
    refine Eq.trans ?_ ((m.collarFilling hε).edgeWeight_ι₁ φ R c₀ c₁ e' j).symm
    show m.collarEdgeWeight φ R c₀ c₁ (m.T.complex.collarVertex (m.collarTop e'.1.1))
      (m.T.complex.collarVertex (m.collarTop e'.1.2)) j = _
    rw [m.collarVertex_collarTop, m.collarVertex_collarTop]
    refine (congrFun (Function.extend_apply' _ _ _ fun ⟨e'', he''⟩ => ?_) j).trans
      (congrFun (ht.extend_apply _ _ e') j)
    simp at he''
  rw [(m.collarFilling hε).edgeWeight_of_notMem φ R c₀ c₁ e h₀ h₁ j]
  have hdeg : (m.collarFilling hε).deg φ e.1.1 e.1.2 =
      m.collarDeg φ (m.T.complex.collarVertex e.1.1) (m.T.complex.collarVertex e.1.2) :=
    m.edgeDegree_collarPath φ e.2.2
  rw [hdeg]
  refine (congrFun (Function.extend_apply' _ _ _ fun ⟨e', he'⟩ => h₀ ⟨e', Subtype.ext ?_⟩)
    j).trans (congrFun (Function.extend_apply' _ _ _ fun ⟨e', he'⟩ => h₁ ⟨e', Subtype.ext ?_⟩) j)
  · refine Prod.ext (m.T.complex.collarVertex.injective ?_)
      (m.T.complex.collarVertex.injective ?_)
    exacts [(m.collarVertex_collarBottom _).trans (congrArg Prod.fst he'),
      (m.collarVertex_collarBottom _).trans (congrArg Prod.snd he')]
  · refine Prod.ext (m.T.complex.collarVertex.injective ?_)
      (m.T.complex.collarVertex.injective ?_)
    exacts [(m.collarVertex_collarTop _).trans (congrArg Prod.fst he'),
      (m.collarVertex_collarTop _).trans (congrArg Prod.snd he')]

theorem Mark.collarTriangleWeight_comp (c₀ c₁ : m.Col φ R)
    (t : (m.collarFilling hε).T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    m.collarTriangleWeight φ R c₀ c₁ (m.T.complex.collarVertex t.1.1)
        (m.T.complex.collarVertex t.1.2.1) (m.T.complex.collarVertex t.1.2.2) =
      (m.collarFilling hε).triangleWeight φ R c₀ c₁ t.1.1 t.1.2.1 t.1.2.2 := by
  classical
  have hb : Function.Injective fun t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
      ((CollarVertex.bottom t.1.1, CollarVertex.bottom t.1.2.1, CollarVertex.bottom t.1.2.2) :
        CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices) ×
          CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices) ×
          CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices)) :=
    (bottom_injective.prodMap (bottom_injective.prodMap bottom_injective)).comp
      Subtype.val_injective
  have ht : Function.Injective fun t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
      ((CollarVertex.top t.1.1, CollarVertex.top t.1.2.1, CollarVertex.top t.1.2.2) :
        CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices) ×
          CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices) ×
          CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices)) :=
    (top_injective.prodMap (top_injective.prodMap top_injective)).comp Subtype.val_injective
  funext i
  by_cases h₀ : t ∈ Set.range (OrdTriangle.push (m.collarFilling hε).isOrdEmbedding₀)
  · obtain ⟨t', rfl⟩ := h₀
    refine Eq.trans ?_ ((m.collarFilling hε).triangleWeight_ι₀ φ R c₀ c₁ t' i).symm
    show m.collarTriangleWeight φ R c₀ c₁ (m.T.complex.collarVertex (m.collarBottom t'.1.1))
      (m.T.complex.collarVertex (m.collarBottom t'.1.2.1))
      (m.T.complex.collarVertex (m.collarBottom t'.1.2.2)) i = _
    rw [m.collarVertex_collarBottom, m.collarVertex_collarBottom, m.collarVertex_collarBottom]
    exact congrFun (hb.extend_apply _ _ t') i
  by_cases h₁ : t ∈ Set.range (OrdTriangle.push (m.collarFilling hε).isOrdEmbedding₁)
  · obtain ⟨t', rfl⟩ := h₁
    refine Eq.trans ?_ ((m.collarFilling hε).triangleWeight_ι₁ φ R c₀ c₁ t' i).symm
    show m.collarTriangleWeight φ R c₀ c₁ (m.T.complex.collarVertex (m.collarTop t'.1.1))
      (m.T.complex.collarVertex (m.collarTop t'.1.2.1))
      (m.T.complex.collarVertex (m.collarTop t'.1.2.2)) i = _
    rw [m.collarVertex_collarTop, m.collarVertex_collarTop, m.collarVertex_collarTop]
    refine (congrFun (Function.extend_apply' _ _ _ fun ⟨t'', ht''⟩ => ?_) i).trans
      (congrFun (ht.extend_apply _ _ t') i)
    simp at ht''
  rw [(m.collarFilling hε).triangleWeight_of_notMem φ R c₀ c₁ t h₀ h₁ i]
  refine (congrFun (Function.extend_apply' _ _ _ fun ⟨t', ht'⟩ => h₀ ⟨t', Subtype.ext ?_⟩)
    i).trans (congrFun (Function.extend_apply' _ _ _ fun ⟨t', ht'⟩ => h₁ ⟨t', Subtype.ext ?_⟩) i)
  · refine Prod.ext (m.T.complex.collarVertex.injective ?_)
      (Prod.ext (m.T.complex.collarVertex.injective ?_) (m.T.complex.collarVertex.injective ?_))
    exacts [(m.collarVertex_collarBottom _).trans (congrArg Prod.fst ht'),
      (m.collarVertex_collarBottom _).trans (congrArg (fun p => p.2.1) ht'),
      (m.collarVertex_collarBottom _).trans (congrArg (fun p => p.2.2) ht')]
  · refine Prod.ext (m.T.complex.collarVertex.injective ?_)
      (Prod.ext (m.T.complex.collarVertex.injective ?_) (m.T.complex.collarVertex.injective ?_))
    exacts [(m.collarVertex_collarTop _).trans (congrArg Prod.fst ht'),
      (m.collarVertex_collarTop _).trans (congrArg (fun p => p.2.1) ht'),
      (m.collarVertex_collarTop _).trans (congrArg (fun p => p.2.2) ht')]

/-- The value of the collar filling is that of the collar. -/
theorem Mark.value_collarFilling :
    cylValue φ R (m.collarFilling hε) = m.collarValue φ R := by
  ext c₁ c₀
  show (m.collarFilling hε).value φ R c₁ c₀ = _
  refine congrArg₂ (· * ·) ?_ ?_
  · congr 1
    show m.collarTriangulation.numVertices - m.T.numVertices = _
    rw [m.numVertices_collarTriangulation, Nat.add_sub_cancel_left]
  symm
  refine _root_.StateSum.positionalSum_eq_of_forall_exists_image
    m.isOrdEmbedding_collarVertex (fun t ht => m.T.complex.exists_image_collarVertex_eq ht)
    (fun σ => ?_) (m.collarEdgeWeight_comp φ R hε c₀ c₁)
    (m.collarTriangleWeight_comp φ R hε c₀ c₁)
  obtain ⟨s, hs⟩ := TriangulationB.exists_simplex_toFun σ
  refine Iff.trans ?_ ((TriangulationB.toFun_mem_signedOrderings_iff
    (T := m.collarTriangulation) (fun s => -ε s) σ s hs).trans neg_eq_iff_eq_neg).symm
  have hv : σ.toFun = s.vertex := by
    have hmono : StrictMono σ.toFun := Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [σ.2.1, σ.2.2.1, σ.2.2.2.1]
    exact Finset.orderEmbOfFin_unique s.2.2 (fun i => by simp [hs]) hmono
  rw [hv]
  exact m.collarVertex_comp_mem_collarOrderings_iff hε s

/-- **The collar of a mark fills the cylinder.**  Its two ends are full, and the other neighbours
of their vertices come after them. -/
theorem Mark.exists_collarFilling :
    ∃ F : Filling M.cylinderCobordism m m, cylValue φ R F = m.collarValue φ R ∧
      ((∀ s ∈ F.T.faces, (∀ a ∈ s, a ∈ Set.range F.ι₀) → ∃ s₀ ∈ m.T.faces, s₀.image F.ι₀ = s) ∧
        ∀ v a, {F.ι₀ v, a} ∈ F.T.faces → a ∉ Set.range F.ι₀ → F.ι₀ v < a) ∧
      (∀ s ∈ F.T.faces, (∀ a ∈ s, a ∈ Set.range F.ι₁) → ∃ s₁ ∈ m.T.faces, s₁.image F.ι₁ = s) ∧
        ∀ v a, {F.ι₁ v, a} ∈ F.T.faces → a ∉ Set.range F.ι₁ → F.ι₁ v < a := by
  obtain ⟨ε, hε⟩ := m.isOfClass_collarTriangulation.exists_signedChain_isFundamentalCycle
    (InstantonFloer.OrientedCylinder.orientation M.orientation).toOrientation (d := 2)
    finrank_euclideanSpace_fin
  exact ⟨m.collarFilling hε, m.value_collarFilling φ R hε,
    ⟨fun _ hs h =>
      m.exists_image_collarEnd_eq (fun _ => rfl) m.collarVertex_collarBottom hs h,
      fun _ _ => m.collarBottom_lt⟩,
    fun _ hs h => m.exists_image_collarEnd_eq (fun _ => rfl) m.collarVertex_collarTop hs h,
    fun _ _ => m.collarTop_lt⟩

end HQFT.StateSum

end
