/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.RelativeStateSum
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.DefectTQFT.StateSum.VecGEnds
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Lemmas.Triangulation.OrdSimplex
import Canon.Lemmas.Triangulation.OrientationCycle
import Canon.Lemmas.Triangulation.PositiveOrderings
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.SingularChainValue
import Canon.Manifold.FundamentalCycle
import Canon.Triangulation.TwistedBoundary

/-!
# The triangles of the ends of a triangulated cobordism

A triangle with barycentre in an end of a triangulated cobordism is a triangle of that end.  The
boundary of the chain of a fundamental cycle is carried by the boundary of the manifold, so the
exponents of the weights of lines cancel at every other triangle.

* `DefectTQFT.exists_face_of_barycentre_eq`
* `DefectTQFT.Lines.coefficient_eq_zero`
* `DefectTQFT.Lines.rank_relativeStateSum_of_cobordism`
-/

open PreAbstractSimplicialComplex AlgebraicTopology
open scoped Manifold

universe u u' w v

noncomputable section

namespace DefectTQFT

/-- A triangulated subspace has every simplex whose barycentre it contains. -/
theorem exists_face_of_barycentre_eq {Y : Type u'} [TopologicalSpace Y] {Z : Type u}
    [TopologicalSpace Z] {T₀ : TriangulationB Y} {T : TriangulationB Z} {f : Y → Z}
    {ι : Fin T₀.numVertices → Fin T.numVertices} (hι : Function.Injective ι)
    (hmem : ∀ s ∈ T₀.faces, s.image ι ∈ T.faces)
    (happ : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ a, (y' : Fin T.numVertices → ℝ) (ι a) = (y : Fin T₀.numVertices → ℝ) a) →
        T.toHomeomorph y' = f (T₀.toHomeomorph y))
    {t : Finset (Fin T.numVertices)} (ht : t ∈ T.faces) {y : Y} (hy : f y = T.barycentre t ht) :
    ∃ s ∈ T₀.faces, s.image ι = t := by
  classical
  set z := T₀.toHomeomorph.symm y
  obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 z.2
  set q : Fin T.numVertices → ℝ :=
    fun i => ∑ a ∈ Finset.univ.filter (fun a => ι a = i), (z : Fin T₀.numVertices → ℝ) a
  have hq : ∀ a, q (ι a) = (z : Fin T₀.numVertices → ℝ) a := fun a => by
    refine (Finset.sum_eq_single a ?_ ?_)
    · exact fun b hb hne => absurd (hι (Finset.mem_filter.1 hb).2) hne
    · simp
  have hq' : ∀ i, i ∉ s.image ι → q i = 0 := fun i hi => Finset.sum_eq_zero fun a ha =>
    hzs.2 a fun has => hi (Finset.mem_image.2 ⟨a, has, (Finset.mem_filter.1 ha).2⟩)
  have hqmem : q ∈ T.complex.stdRealization := Set.mem_iUnion₂.2 ⟨_, hmem s hs,
    ⟨fun i => Finset.sum_nonneg fun a _ => hzs.1.1 a,
      (Finset.sum_fiberwise Finset.univ ι _).trans hzs.1.2⟩, hq'⟩
  have hbary : (⟨q, hqmem⟩ : T.complex.stdRealization) = T.barycentreCoord t ht :=
    T.toHomeomorph.injective
      (by rw [happ z ⟨q, hqmem⟩ hq, T₀.toHomeomorph.apply_symm_apply, hy]; rfl)
  have hval : ∀ i, q i = if i ∈ t then ((t.card : ℝ))⁻¹ else 0 := fun i =>
    congrFun (congrArg Subtype.val hbary) i
  have hcard : (t.card : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 (T.nonempty_of_mem t ht)).ne')
  have hiff : ∀ i, i ∈ t ↔ ∃ a, ι a = i ∧ (z : Fin T₀.numVertices → ℝ) a ≠ 0 := fun i => by
    constructor
    · intro hi
      have h : q i ≠ 0 := by rw [hval, if_pos hi]; exact hcard
      obtain ⟨a, ha, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact ⟨a, (Finset.mem_filter.1 ha).2, ha'⟩
    · rintro ⟨a, rfl, ha⟩
      by_contra hi
      exact ha (by rw [← hq, hval, if_neg hi])
  refine ⟨s.filter fun a => (z : Fin T₀.numVertices → ℝ) a ≠ 0, ?_, ?_⟩
  · refine T₀.down_closed s hs _ (Finset.filter_subset _ _) ?_
    obtain ⟨i, hi⟩ := T.nonempty_of_mem t ht
    obtain ⟨a, -, ha⟩ := (hiff i).1 hi
    exact ⟨a, Finset.mem_filter.2 ⟨by_contra fun h => ha (hzs.2 a h), ha⟩⟩
  · ext i
    simp only [Finset.mem_image, Finset.mem_filter, hiff]
    exact ⟨fun ⟨a, ⟨_, ha⟩, h⟩ => ⟨a, h, ha⟩,
      fun ⟨a, h, ha⟩ => ⟨a, ⟨by_contra fun has => ha (hzs.2 a has), ha⟩, h⟩⟩

namespace Lines

variable {Z : Type u} [TopologicalSpace Z] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H Z]
  [IsManifold I 1 Z] {o : Manifold.Orientation I Z} {T : TriangulationB Z}
  {ε : T.Simplex 3 → ℤˣ}

open Classical in
/-- **Inner triangles.**  The exponents cancel at a triangle with barycentre off the boundary. -/
theorem coefficient_eq_zero
    [Fintype T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron]
    (hc : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle)
    (ht : T.barycentre t.verts t.verts_mem ∉ I.boundary Z) :
    coefficient (T.signedOrderings fun s => -ε s) t = 0 := by
  let t' : T.Simplex 2 := ⟨t.verts, t.verts_mem, t.card_verts⟩
  have hzero : singularChainBoundary Z 3 (T.signedChain ε) t'.toSSet = 0 := by
    by_contra hne
    refine ht ?_
    have h := (mem_singularChainsIn_iff _).1 hc.2.1 t'.toSSet (Finsupp.mem_support_iff.2 hne)
      stdSimplex.barycenter
    have he : SingularSimplex.toMap t'.toSSet = t'.toSingular :=
      SingularSimplex.toMap_ofMap t'.toSingular
    rwa [he, TriangulationB.Simplex.toSingular_barycenter] at h
  rw [TriangulationB.singularChainBoundary_signedChain, Finsupp.finsetSum_apply,
    Finset.sum_eq_single t' (fun u _ hu => by
      rw [Finsupp.single_apply, if_neg fun e => hu (TriangulationB.Simplex.injective_toSSet e)])
      (fun hu => absurd (Finset.mem_univ t') hu), Finsupp.single_eq_same] at hzero
  refine Eq.trans ?_ hzero
  rw [coefficient, Fintype.sum_prod_type, ← Equiv.sum_comp T.ordTetrahedronEquiv]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
  have hverts : (face σ i).verts =
      (T.ordTetrahedronEquiv σ).1.erase ((T.ordTetrahedronEquiv σ).vertex i) := by
    rw [T.vertex_ordTetrahedronEquiv]
    change _ = σ.verts.erase (σ.toFun i)
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := σ.ne_of_verts
    ext v
    fin_cases i <;>
      simp [face, OrdTriangle.verts, OrdTetrahedron.verts, OrdTetrahedron.toFun,
        OrdTetrahedron.face0, OrdTetrahedron.face1, OrdTetrahedron.face2, OrdTetrahedron.face3] <;>
      grind
  refine if_congr ⟨fun h => hverts.symm.trans (congrArg OrdTriangle.verts h),
    fun h => OrdTriangle.verts_injective (hverts.trans h)⟩ ?_ rfl
  have hmem : σ.toFun ∈ T.signedOrderings (fun s => -ε s) ↔ ε (T.ordTetrahedronEquiv σ) = -1 := by
    have h := TriangulationB.vertex_comp_mem_signedOrderings_iff (fun s => -ε s)
      (T.ordTetrahedronEquiv σ) 1
    rw [Equiv.Perm.sign_one, Equiv.Perm.coe_one, Function.comp_id,
      T.coe_vertex_ordTetrahedronEquiv] at h
    rw [h, eq_comm, neg_eq_iff_eq_neg]
  rcases Int.units_eq_one_or (ε (T.ordTetrahedronEquiv σ)) with he | he <;>
    simp [exponent, hmem, he, show (1 : ℤˣ) ≠ -1 by decide]

variable {k : Type w} [Field k] {G : Type v} [Group G] [Finite G] {n : ℕ}

/-- **Rank one of a triangulated cobordism.**  With untwisted lines and ends that have cone
vertices the state sum has rank one. -/
theorem rank_relativeStateSum_of_cobordism [CharZero k] (f : Fin n ≃ G) {J₁ : Finset (Fin n)}
    (hD : colourDim k (family k f) J₁ ≠ 0)
    (hc : Manifold.IsFundamentalCycle o (T.signedChain ε))
    {Y₀ Y₁ : Type u'} [TopologicalSpace Y₀] [TopologicalSpace Y₁] {T₀ : TriangulationB Y₀}
    {T₁ : TriangulationB Y₁} {f₀ : Y₀ → Z} {f₁ : Y₁ → Z}
    (hbd : I.boundary Z ⊆ Set.range f₀ ∪ Set.range f₁)
    (hdisj : Disjoint (Set.range f₀) (Set.range f₁))
    {ι₀ : Fin T₀.numVertices → Fin T.numVertices} {ι₁ : Fin T₁.numVertices → Fin T.numVertices}
    (h₀ : IsEnd ι₀ T.complex.toPreAbstractSimplicialComplex
      T₀.complex.toPreAbstractSimplicialComplex)
    (happ₀ : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ a, (y' : Fin T.numVertices → ℝ) (ι₀ a) = (y : Fin T₀.numVertices → ℝ) a) →
        T.toHomeomorph y' = f₀ (T₀.toHomeomorph y))
    (h₁ : IsEnd ι₁ T.complex.toPreAbstractSimplicialComplex
      T₁.complex.toPreAbstractSimplicialComplex)
    (happ₁ : ∀ (y : T₁.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ a, (y' : Fin T.numVertices → ℝ) (ι₁ a) = (y : Fin T₁.numVertices → ℝ) a) →
        T.toHomeomorph y' = f₁ (T₁.toHomeomorph y))
    {v₀ : Fin T₀.numVertices} {v₁ : Fin T₁.numVertices}
    (hv₀ : IsConeVertex T₀.complex.toPreAbstractSimplicialComplex v₀)
    (hv₁ : IsConeVertex T₁.complex.toPreAbstractSimplicialComplex v₁) :
    (relativeStateSum k (family k f) J₁ T.complex.toPreAbstractSimplicialComplex
      (fun _ => Finset.univ) (T.signedOrderings fun s => -ε s)
      T₀.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) ι₀
      T₁.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) ι₁).rank = 1 := by
  classical
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  have : Finite T₀.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  have : Finite T₁.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  let := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
  let := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  let := Fintype.ofFinite T₀.complex.toPreAbstractSimplicialComplex.OrdTriangle
  let := Fintype.ofFinite T₁.complex.toPreAbstractSimplicialComplex.OrdTriangle
  refine rank_relativeStateSum f hD _ h₀ h₁ (fun a b hab => ?_) (fun t ht₀ ht₁ => ?_) hv₀ hv₁
  · obtain ⟨y, hy⟩ : ∃ y, T.vertex (ι₀ a) = f₀ y :=
      ⟨_, happ₀ (T₀.complex.vertex a) (T.complex.vertex (ι₀ a)) fun c => by
        simp [AbstractSimplicialComplex.coe_vertex, Pi.single_apply, h₀.1.eq_iff]⟩
    obtain ⟨y', hy'⟩ : ∃ y, T.vertex (ι₁ b) = f₁ y :=
      ⟨_, happ₁ (T₁.complex.vertex b) (T.complex.vertex (ι₁ b)) fun c => by
        simp [AbstractSimplicialComplex.coe_vertex, Pi.single_apply, h₁.1.eq_iff]⟩
    exact Set.disjoint_left.1 hdisj ⟨y, rfl⟩ ⟨y', by rw [← hy, ← hy', hab]⟩
  have key : ∀ {Y : Type u'} [TopologicalSpace Y] {T' : TriangulationB Y}
      {ι : Fin T'.numVertices → Fin T.numVertices}
      (h : IsEnd ι T.complex.toPreAbstractSimplicialComplex
        T'.complex.toPreAbstractSimplicialComplex)
      (g : Y → Z),
      (∀ (y : T'.complex.stdRealization) (y' : T.complex.stdRealization),
        (∀ a, (y' : Fin T.numVertices → ℝ) (ι a) = (y : Fin T'.numVertices → ℝ) a) →
          T.toHomeomorph y' = g (T'.toHomeomorph y)) →
      T.barycentre t.verts t.verts_mem ∈ Set.range g → ∃ t', t = h.triangle t' := by
    rintro Y _ T' ι h g hg ⟨y, hy⟩
    obtain ⟨s, hs, hst⟩ := exists_face_of_barycentre_eq h.1 h.2.2 hg t.verts_mem hy
    have hs3 : s.card = 3 := by
      rw [← Finset.card_image_of_injective s h.1, hst, t.card_verts]
    let q : T'.Simplex 2 := ⟨s, hs, hs3⟩
    have hset : ({q.vertex 0, q.vertex 1, q.vertex 2} : Finset (Fin T'.numVertices)) = s := by
      have h := Finset.map_orderEmbOfFin_univ q.1 q.2.2
      rw [show (Finset.univ : Finset (Fin (2 + 1))) = {0, 1, 2} from rfl, Finset.map_insert,
        Finset.map_insert, Finset.map_singleton] at h
      exact h
    refine ⟨⟨(q.vertex 0, q.vertex 1, q.vertex 2), q.vertex.strictMono (by decide),
      q.vertex.strictMono (by decide), ?_⟩, OrdTriangle.verts_injective ?_⟩
    · rw [hset]; exact hs
    · conv_lhs => rw [← hst, ← hset]
      simp [OrdTriangle.verts, IsEnd.triangle, Finset.image_insert, Finset.image_singleton]
  refine coefficient_eq_zero hc t fun hb => ?_
  rcases hbd hb with hb | hb
  · obtain ⟨t', ht'⟩ := key h₀ f₀ happ₀ hb
    exact ht₀ t' ht'
  · obtain ⟨t', ht'⟩ := key h₁ f₁ happ₁ hb
    exact ht₁ t' ht'

end Lines

end DefectTQFT

end
