/-
The free faces on the triangles of the ends.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.BordismUniqueness
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.Triangulation.Purity
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeSubdivision

/-!
# Rims on triangulated ends

The triangles of ordered triangulations of the two ends of a bordism form a simplicial rim,
ordered by the numbers of their vertices, that covers the boundary.

## Main definitions

* `FieldTheoryResults.Orbifold.endFaces W τ τ'`: the maps of the triangles of the ends.
* `FieldTheoryResults.Orbifold.endOrder W τ τ'`: the numbers of their vertices, as a function of points.

## Main results

* `FieldTheoryResults.Orbifold.isSimplicialRim_endFaces`: they are a simplicial rim.
* `FieldTheoryResults.Orbifold.exists_mem_endFaces`: they cover the boundary.
-/

open Function Set Manifold AbstractSimplicialComplex
open DefectTQFT
open scoped Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {X Y : BordismB.ClosedOrientedManifold 2} (W : BordismB X Y)
  (τ : OrderedTriangulation X) (τ' : OrderedTriangulation Y)

/-- The two ends as one map. -/
def endsMap : X.carrier ⊕ Y.carrier → W.carrier :=
  Sum.elim W.inEnd W.outEnd

/-- The maps of the triangles of the ends. -/
def endFaces : Set (stdSimplex ℝ (Fin 3) → W.carrier) :=
  range (fun r : τ.toTriangulation.Simplex 2 => W.inEnd ∘ r.toSingular) ∪
    range fun r : τ'.toTriangulation.Simplex 2 => W.outEnd ∘ r.toSingular

/-- The number of a vertex of the ends at its point, and `0` elsewhere. -/
def endOrder : W.carrier → ℕ :=
  extend (endsMap W ∘ Sum.map τ.toTriangulation.vertex τ'.toTriangulation.vertex)
    (Sum.elim (fun v => (v : ℕ)) fun v => (v : ℕ)) 0

theorem injective_endsMap : Injective (endsMap W) := fun a b e => by
  have h : ∀ s, endsMap W s = elimCollar W.inCollar W.outCollar (halfLineMk 0, s) := by
    rintro (s | s) <;> rfl
  rw [h, h] at e
  exact (Prod.ext_iff.1 (injective_endsCollar W e)).2

theorem range_endsMap : range (endsMap W) = (𝓡∂ (2 + 1)).boundary W.carrier := by
  rw [boundary_eq_endsCollar]
  ext x
  constructor
  · rintro ⟨s | s, rfl⟩
    · exact ⟨(halfLineMk 0, Sum.inl s), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    · exact ⟨(halfLineMk 0, Sum.inr s), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  · rintro ⟨⟨t, s⟩, ht, rfl⟩
    have ht' : halfLineCoord t = 0 := ht
    have h0 : t = halfLineMk 0 := by rw [← ht', halfLineMk_coord]
    subst h0
    exact ⟨s, by rcases s with s | s <;> rfl⟩

theorem injective_endsVertexPoint :
    Injective (endsMap W ∘ Sum.map τ.toTriangulation.vertex τ'.toTriangulation.vertex) :=
  (injective_endsMap W).comp
    (τ.toTriangulation.vertex_injective.sumMap τ'.toTriangulation.vertex_injective)

theorem endOrder_inl (v : Fin τ.toTriangulation.numVertices) :
    endOrder W τ τ' (W.inEnd (τ.toTriangulation.vertex v)) = v :=
  (injective_endsVertexPoint W τ τ').extend_apply _ _ (Sum.inl v)

theorem endOrder_inr (v : Fin τ'.toTriangulation.numVertices) :
    endOrder W τ τ' (W.outEnd (τ'.toTriangulation.vertex v)) = v :=
  (injective_endsVertexPoint W τ τ').extend_apply _ _ (Sum.inr v)

section Simplex

variable {Z : Type} [TopologicalSpace Z] {S : TriangulationB Z} {d : ℕ}

/-- A simplex takes the vertices of the standard one to its vertices. -/
theorem toSingular_vertex (r : S.Simplex d) (i : Fin (d + 1)) :
    r.toSingular (stdSimplex.vertex i) = S.vertex (r.vertex i) := by
  refine congrArg S.toHomeomorph (Subtype.ext ?_)
  show (stdSimplex.map r.vertex (stdSimplex.vertex i) : Fin S.numVertices → ℝ) = _
  rw [stdSimplex.map_vertex, stdSimplex.vertex_coe]
  refine funext fun v => ?_
  rw [AbstractSimplicialComplex.vertex_apply]
  simp [Pi.single_apply]

/-- Two cells with the same vertices have one centre. -/
theorem toSingular_cellCentre_eq (r r' : S.Simplex d) {K K' : Finset (Fin (d + 1))}
    (hK : K.Nonempty) (hK' : K'.Nonempty) (e : r.vertex '' ↑K = r'.vertex '' ↑K') :
    r.toSingular (cellCentre K) = r'.toSingular (cellCentre K') := by
  classical
  have e' : K.image r.vertex = K'.image r'.vertex := Finset.coe_injective (by simpa using e)
  have key : ∀ (r : S.Simplex d) {K : Finset (Fin (d + 1))}, K.Nonempty → ∀ i,
      (stdSimplex.map r.vertex (cellCentre K) : Fin S.numVertices → ℝ) i =
        if i ∈ K.image r.vertex then ((K.image r.vertex).card : ℝ)⁻¹ else 0 := fun r K hK i => by
    rw [Finset.card_image_of_injective _ r.vertex.injective]
    by_cases hi : i ∈ range r.vertex
    · obtain ⟨p, rfl⟩ := hi
      rw [map_apply_of_injective r.vertex.injective, cellCentre_apply hK]
      simp [Finset.mem_image, r.vertex.injective.eq_iff]
    · rw [if_neg fun h => hi (let ⟨p, _, hp⟩ := Finset.mem_image.1 h; ⟨p, hp⟩)]
      by_contra hne
      obtain ⟨p, hp, -⟩ := exists_weight_of_map_ne hne
      exact hi ⟨p, hp⟩
  refine congrArg S.toHomeomorph (Subtype.ext (funext fun i => ?_))
  show (stdSimplex.map r.vertex (cellCentre K) : Fin S.numVertices → ℝ) i =
    (stdSimplex.map r'.vertex (cellCentre K') : Fin S.numVertices → ℝ) i
  rw [key r hK, key r' hK', e']

end Simplex

/-- **The triangles of the ends are a simplicial rim.** -/
theorem isSimplicialRim_endFaces : IsSimplicialRim (endFaces W τ τ') (endOrder W τ τ') := by
  refine ⟨?_, fun f hf g hg K K' hK hK' e => ?_⟩
  · rintro f (⟨r, rfl⟩ | ⟨r, rfl⟩) i j hij
    · simp only [comp_apply, toSingular_vertex, endOrder_inl]
      exact r.vertex.strictMono hij
    · simp only [comp_apply, toSingular_vertex, endOrder_inr]
      exact r.vertex.strictMono hij
  · rcases hf with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> rcases hg with ⟨r', rfl⟩ | ⟨r', rfl⟩ <;>
      simp only [comp_apply, toSingular_vertex] at e ⊢
    · refine congrArg W.inEnd (toSingular_cellCentre_eq r r' hK hK' ?_)
      have hinj : Injective fun v => W.inEnd (τ.toTriangulation.vertex v) := fun a b h =>
        τ.toTriangulation.vertex_injective
          (Sum.inl_injective (injective_endsMap W (a₁ := Sum.inl _) (a₂ := Sum.inl _) h))
      refine hinj.image_injective ?_
      rwa [image_image, image_image]
    · obtain ⟨i, hi⟩ := hK
      obtain ⟨j, -, h⟩ := (Set.ext_iff.1 e _).1 ⟨i, hi, rfl⟩
      exact absurd (injective_endsMap W (a₁ := Sum.inr _) (a₂ := Sum.inl _) h) Sum.inr_ne_inl
    · obtain ⟨i, hi⟩ := hK
      obtain ⟨j, -, h⟩ := (Set.ext_iff.1 e _).1 ⟨i, hi, rfl⟩
      exact absurd (injective_endsMap W (a₁ := Sum.inl _) (a₂ := Sum.inr _) h) Sum.inl_ne_inr
    · refine congrArg W.outEnd (toSingular_cellCentre_eq r r' hK hK' ?_)
      have hinj : Injective fun v => W.outEnd (τ'.toTriangulation.vertex v) := fun a b h =>
        τ'.toTriangulation.vertex_injective
          (Sum.inr_injective (injective_endsMap W (a₁ := Sum.inr _) (a₂ := Sum.inr _) h))
      refine hinj.image_injective ?_
      rwa [image_image, image_image]

/-- Every point of a triangulated closed surface is in a triangle. -/
theorem exists_toSingular_eq {Z : BordismB.ClosedOrientedManifold 2} (σ : OrderedTriangulation Z)
    (z : σ.toTriangulation.complex.stdRealization) :
    ∃ (r : σ.toTriangulation.Simplex 2) (q : stdSimplex ℝ (Fin 3)),
      r.toSingular q = σ.toTriangulation.toHomeomorph z ∧
        ∀ i, (z : Fin σ.toTriangulation.numVertices → ℝ) (r.vertex i) = q i := by
  classical
  obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 z.2
  obtain ⟨T, hT, hc, hsub⟩ := σ.isOfClass.exists_top_containing (I := 𝓡 2) hs
  rw [finrank_euclideanSpace_fin] at hc
  let r : σ.toTriangulation.Simplex 2 := ⟨T, hT, hc⟩
  have hout : ∀ i ∉ Finset.univ.image r.vertex,
      (z : Fin σ.toTriangulation.numVertices → ℝ) i = 0 := fun i hi => by
    refine hzs.2 i fun his => hi ?_
    rw [show Finset.univ.image r.vertex = T from Finset.image_orderEmbOfFin_univ T hc]
    exact hsub his
  have hsum : ∑ p, (z : Fin σ.toTriangulation.numVertices → ℝ) (r.vertex p) = 1 := by
    rw [← hzs.1.2, ← Finset.sum_image (g := r.vertex)
      (f := (z : Fin σ.toTriangulation.numVertices → ℝ))
      fun p _ p' _ e => r.vertex.injective e]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hout i hi
  refine ⟨r, ⟨fun p => (z : Fin σ.toTriangulation.numVertices → ℝ) (r.vertex p),
    fun p => hzs.1.1 _, hsum⟩, congrArg σ.toTriangulation.toHomeomorph
      (Subtype.ext (funext fun i => ?_)), fun _ => rfl⟩
  show (stdSimplex.map r.vertex _ : Fin σ.toTriangulation.numVertices → ℝ) i = _
  by_cases hi : i ∈ Finset.univ.image r.vertex
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
    rw [map_apply_of_injective r.vertex.injective]
    rfl
  · rw [hout i hi]
    by_contra hne
    obtain ⟨p, hp, -⟩ := exists_weight_of_map_ne hne
    exact hi (hp ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p))

/-- **The triangles of the ends cover the boundary**, and lie in it. -/
theorem exists_mem_endFaces {x : W.carrier} :
    x ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔ ∃ f ∈ endFaces W τ τ', ∃ q, f q = x := by
  rw [← range_endsMap]
  constructor
  · rintro ⟨s | s, rfl⟩
    · obtain ⟨z, rfl⟩ := τ.toTriangulation.toHomeomorph.surjective s
      obtain ⟨r, q, e, -⟩ := exists_toSingular_eq τ z
      exact ⟨_, Or.inl ⟨r, rfl⟩, q, congrArg W.inEnd e⟩
    · obtain ⟨z, rfl⟩ := τ'.toTriangulation.toHomeomorph.surjective s
      obtain ⟨r, q, e, -⟩ := exists_toSingular_eq τ' z
      exact ⟨_, Or.inr ⟨r, rfl⟩, q, congrArg W.outEnd e⟩
  · rintro ⟨_, ⟨r, rfl⟩ | ⟨r, rfl⟩, q, rfl⟩
    · exact ⟨Sum.inl _, rfl⟩
    · exact ⟨Sum.inr _, rfl⟩

end FieldTheoryResults.Orbifold

end
