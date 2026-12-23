/-
The faces of a set that meets the simplices of a triangulated surface in connected sets are discs.
-/
import Canon.Lemmas.FieldTheoryResults.RTDefect.AnnulusFace
import Canon.Lemmas.FieldTheoryResults.RTDefect.DualFaces.Corners
import Canon.Lemmas.Triangulation.SurfaceStar

/-!
# Faces in the stars of a triangulated surface

In a closed surface with a triangulation let a closed set avoid the vertices, meet each edge once
and each triangle in a connected set.  Then every component of its complement is a disc.

Route: such a component lies in the open star of a vertex.  Shrunk towards this vertex the closed
star lies in a chart, so in the plane.  The set meets it in a connected set, since two triangles
that share an edge share its point on that edge, and the component becomes a bounded component of
the complement of this part, which is a plane.

## Main results

* `FurtherNotions.RTDefect.nonempty_connectedComponentIn_compl_homeomorph`: the faces are planes.
-/

open Set Topology AbstractSimplicialComplex

namespace FurtherNotions.RTDefect

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The triangles at a vertex. -/
def closedStar (v : Fin T.numVertices) : Set X :=
  ⋃ t ∈ {t ∈ T.faces | t.card = 3 ∧ v ∈ t}, T.simplex t

/-- Simplices are compact. -/
theorem isCompact_simplex (s : Finset (Fin T.numVertices)) (hs : s ∈ T.faces) :
    IsCompact (T.simplex s) := by
  refine IsCompact.image ?_ T.toHomeomorph.continuous
  rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
  · exact isCompact_closedFace s
  · rw [Subtype.range_coe]
    exact subset_biUnion_of_mem (u := fun s => closedFace s) hs

/-- The closed star of a vertex is compact. -/
theorem isCompact_closedStar (v : Fin T.numVertices) : IsCompact (closedStar T v) :=
  (toFinite _).isCompact_biUnion fun t ht => isCompact_simplex T t ht.1

/-- **The set is connected around a vertex.** -/
theorem isPreconnected_inter_closedStar [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (v : Fin T.numVertices) {S : Set X}
    (hedge : ∀ s ∈ T.faces, s.card = 2 → (S ∩ T.simplex s).Nonempty)
    (hconn : ∀ t ∈ T.faces, t.card = 3 → IsPreconnected (S ∩ T.simplex t)) :
    IsPreconnected (S ∩ closedStar T v) := by
  refine isPreconnected_iff_subset_of_disjoint.2 fun u w hu hw hcov hdisj => ?_
  have hsub : ∀ {t}, t ∈ T.faces → t.card = 3 → v ∈ t → S ∩ T.simplex t ⊆ S ∩ closedStar T v :=
    fun ht h3 hv => inter_subset_inter_right _ (subset_biUnion_of_mem (u := T.simplex)
      (show _ ∈ {t ∈ T.faces | t.card = 3 ∧ v ∈ t} from ⟨ht, h3, hv⟩))
  have hside : ∀ {t}, t ∈ T.faces → t.card = 3 → v ∈ t →
      S ∩ T.simplex t ⊆ u ∨ S ∩ T.simplex t ⊆ w := fun ht h3 hv =>
    isPreconnected_iff_subset_of_disjoint.1 (hconn _ ht h3) u w hu hw
      ((hsub ht h3 hv).trans hcov) (subset_empty_iff.1 (hdisj ▸ inter_subset_inter_left _
        (hsub ht h3 hv)))
  have hmono : ∀ {e t}, e ⊆ t → T.simplex e ⊆ T.simplex t := fun h =>
    image_mono (preimage_mono (closedFace_mono h))
  have hstep : ∀ {e t t'}, e ∈ T.faces → e.card = 2 → e ⊆ t → e ⊆ t' → t' ∈ T.faces →
      t'.card = 3 → v ∈ t' → S ∩ T.simplex t ⊆ u → S ∩ T.simplex t' ⊆ u :=
    fun he h2 het het' ht' h3' hv' h => by
      obtain ⟨q, hqS, hqe⟩ := hedge _ he h2
      refine (hside ht' h3' hv').resolve_right fun h' => eq_empty_iff_forall_notMem.1 hdisj q
        ⟨hsub ht' h3' hv' ⟨hqS, hmono het' hqe⟩, h ⟨hqS, hmono het hqe⟩, h' ⟨hqS, hmono het' hqe⟩⟩
  have key : ∀ {t t'}, t ∈ T.faces → t.card = 3 → v ∈ t → t' ∈ T.faces → t'.card = 3 → v ∈ t' →
      (S ∩ T.simplex t ⊆ u) = (S ∩ T.simplex t' ⊆ u) := fun ht h3 hv ht' h3' hv' =>
    T.eq_of_forall_edge_eq v (fun t => S ∩ T.simplex t ⊆ u) (fun b hb a a' ha hab hav ha' h'b h'v =>
      have he : ({b, v} : Finset _) ∈ T.faces :=
        T.down_closed _ ha _ (Finset.subset_insert _ _) (Finset.insert_nonempty _ _)
      have hc : ∀ {a}, a ≠ b → a ≠ v → ({a, b, v} : Finset (Fin T.numVertices)).card = 3 :=
        fun h h' => Finset.card_eq_three.2 ⟨_, _, _, h, h', hb, rfl⟩
      propext ⟨hstep he (Finset.card_pair hb) (Finset.subset_insert _ _) (Finset.subset_insert _ _)
        ha' (hc h'b h'v) (by simp), hstep he (Finset.card_pair hb) (Finset.subset_insert _ _)
        (Finset.subset_insert _ _) ha (hc hab hav) (by simp)⟩) ht h3 hv ht' h3' hv'
  by_cases h : ∃ t ∈ T.faces, t.card = 3 ∧ v ∈ t ∧ S ∩ T.simplex t ⊆ u
  · obtain ⟨t, ht, h3, hv, h⟩ := h
    refine Or.inl fun q ⟨hq, hq'⟩ => ?_
    obtain ⟨t', ht', hqt⟩ := mem_iUnion₂.1 hq'
    exact ((key ht h3 hv ht'.1 ht'.2.1 ht'.2.2).mp h) ⟨hq, hqt⟩
  · refine Or.inr fun q ⟨hq, hq'⟩ => ?_
    obtain ⟨t', ht', hqt⟩ := mem_iUnion₂.1 hq'
    exact (hside ht'.1 ht'.2.1 ht'.2.2).resolve_left (fun h' => h ⟨t', ht'.1, ht'.2.1, ht'.2.2, h'⟩)
      ⟨hq, hqt⟩

/-- **The closed star lies in the plane.**  Shrunk towards its vertex it lies in a chart. -/
theorem exists_continuous_injective_closedStar [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (v : Fin T.numVertices) :
    ∃ g : closedStar T v → ℂ, Continuous g ∧ Function.Injective g := by
  let χ := chartAt (EuclideanSpace ℝ (Fin 2)) (T.toHomeomorph (T.complex.vertex v))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (χ.open_source.preimage T.toHomeomorph.continuous)
    (T.complex.vertex v) (mem_chart_source _ _)
  let δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hε) one_pos
  let h : closedStar T v → Fin T.numVertices → ℝ := fun y =>
    (1 - δ) • Pi.single v 1 + δ • (T.toHomeomorph.symm y : Fin T.numVertices → ℝ)
  have hface : ∀ y : closedStar T v, h y ∈ T.complex.stdRealization ∧
      dist (h y) (Pi.single v 1) < ε := fun ⟨y, hy⟩ => by
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    have hz : (T.toHomeomorph.symm y : Fin T.numVertices → ℝ) ∈ closedFace t := by
      obtain ⟨z, hz, rfl⟩ := hyt
      rwa [T.toHomeomorph.symm_apply_apply]
    refine ⟨closedFace_subset_realization T.complex ht.1 (convex_closedFace t
      (single_mem_closedFace ht.2.2) hz (sub_nonneg.2 (min_le_right _ _)) hδ.le
      (sub_add_cancel _ _)), ?_⟩
    refine ((dist_pi_le_iff hδ.le).2 fun i => ?_).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))
    have h0 := hz.1.1 i
    have h1 : (T.toHomeomorph.symm y : Fin T.numVertices → ℝ) i ≤ 1 :=
      hz.1.2 ▸ Finset.single_le_sum (fun j _ => hz.1.1 j) (Finset.mem_univ i)
    have hs : (Pi.single v 1 : Fin T.numVertices → ℝ) i ∈ Icc (0 : ℝ) 1 := by
      rw [Pi.single_apply]
      split_ifs <;> simp
    have e : h ⟨y, hy⟩ i - (Pi.single v 1 : Fin T.numVertices → ℝ) i =
        δ * ((T.toHomeomorph.symm y : Fin T.numVertices → ℝ) i -
          (Pi.single v 1 : Fin T.numVertices → ℝ) i) := by
      simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [Real.dist_eq, e, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have hh : Continuous h := by fun_prop
  have hsrc : ∀ y, T.toHomeomorph ⟨h y, (hface y).1⟩ ∈ χ.source := fun y =>
    hball (show dist (h y) (T.complex.vertex v : Fin T.numVertices → ℝ) < ε by
      rw [coe_vertex]
      exact (hface y).2)
  refine ⟨fun y => Complex.orthonormalBasisOneI.repr.symm
    (χ (T.toHomeomorph ⟨h y, (hface y).1⟩)), Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      (χ.continuousOn.comp_continuous (T.toHomeomorph.continuous.comp (hh.subtype_mk _)) hsrc),
    fun y y' e => ?_⟩
  have e' := congrArg Subtype.val (T.toHomeomorph.injective (χ.injOn (hsrc y) (hsrc y')
    (Complex.orthonormalBasisOneI.repr.symm.injective e)))
  exact Subtype.ext (T.toHomeomorph.symm.injective (Subtype.ext
    (smul_right_injective _ hδ.ne' (add_left_cancel e'))))

variable {S : Set X} (hpure : ∀ s ∈ T.faces, ∃ t ∈ T.faces, s ⊆ t ∧ t.card = 3)
  (hS : IsClosed S) (hvert : ∀ v, Disjoint S (T.simplex {v}))
  (hedge : ∀ s ∈ T.faces, s.card = 2 → ∃! y, y ∈ S ∩ T.simplex s)
  (hconn : ∀ t ∈ T.faces, t.card = 3 → IsPreconnected (S ∩ T.simplex t))

include hpure hS hvert hedge hconn in
/-- A connected set off `S` lies in the closed star of a vertex. -/
theorem exists_subset_closedStar {C : Set X} (hC : IsPreconnected C) (hCS : Disjoint C S)
    (hne : C.Nonempty) : ∃ v, C ⊆ closedStar T v := by
  let c : X → Fin T.numVertices → ℝ := fun y => T.toHomeomorph.symm y
  have hc : IsEmbedding c := IsEmbedding.subtypeVal.comp T.toHomeomorph.symm.isEmbedding
  have : CompactSpace X :=
    have : CompactSpace (⋃ s ∈ T.faces, closedFace s) := T.complex.compactSpace_realization
    T.toHomeomorph.compactSpace
  have hface : ∀ s, c '' (S ∩ T.simplex s) = c '' S ∩ closedFace s := fun s => by
    rw [TriangulationB.simplex, T.toHomeomorph.image_eq_preimage_symm]
    exact image_inter_preimage c S (closedFace s)
  obtain ⟨v, -, hv⟩ := FieldTheoryResults.RTDefect.DualFaces.exists_forall_ne_zero (F := T.faces)
    (Z := c '' S) hpure (fun t ht s hs hne => T.down_closed t ht s hs hne)
    (hS.isCompact.image hc.continuous).isClosed
    (fun v ⟨y, hy, e⟩ => (hvert v).notMem_of_mem_left hy ⟨T.toHomeomorph.symm y,
      show c y ∈ closedFace {v} from e ▸ single_mem_closedFace (Finset.mem_singleton_self v),
      T.toHomeomorph.apply_symm_apply y⟩)
    (fun s hs h2 => by
      obtain ⟨y, hy, hu⟩ := hedge s hs h2
      exact hface s ▸ ⟨_, mem_image_of_mem c hy, fun _ ⟨y', hy', e⟩ => e ▸ congrArg c (hu y' hy')⟩)
    (fun t ht h3 => hface t ▸ (hconn t ht h3).image c hc.continuous.continuousOn)
    (hC.image c hc.continuous.continuousOn)
    (image_subset_iff.2 fun y hy => ⟨(T.toHomeomorph.symm y).2, fun h =>
      hCS.notMem_of_mem_left hy (hc.injective.mem_set_image.1 h)⟩) (hne.image c)
  refine ⟨v, fun y hy => ?_⟩
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm y).2
  obtain ⟨t, ht, hst, h3⟩ := hpure s hs
  exact mem_biUnion (show t ∈ {t ∈ T.faces | t.card = 3 ∧ v ∈ t} from
    ⟨ht, h3, hst (mem_of_mem_closedFace_of_ne_zero hys (hv _ (mem_image_of_mem c hy)))⟩)
    ⟨_, closedFace_mono hst hys, T.toHomeomorph.apply_symm_apply y⟩

include hpure hS hvert hedge hconn in
/-- **The faces are planes.**  Off a closed set that avoids the vertices, meets every edge once and
every triangle in a connected set, every component is a plane. -/
theorem nonempty_connectedComponentIn_compl_homeomorph
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {x : X} (hx : x ∉ S) :
    Nonempty (connectedComponentIn Sᶜ x ≃ₜ ℝ × ℝ) := by
  have : CompactSpace X :=
    have : CompactSpace (⋃ s ∈ T.faces, closedFace s) := T.complex.compactSpace_realization
    T.toHomeomorph.compactSpace
  have : T2Space X := T.toHomeomorph.symm.isEmbedding.t2Space
  set C := connectedComponentIn Sᶜ x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCS : C ⊆ Sᶜ := connectedComponentIn_subset _ _
  obtain ⟨v, hv⟩ := exists_subset_closedStar T hpure hS hvert hedge hconn
    isPreconnected_connectedComponentIn (disjoint_left.2 hCS) ⟨x, hxC⟩
  obtain ⟨g, hg, hgi⟩ := exists_continuous_injective_closedStar T v
  have : CompactSpace (closedStar T v) := isCompact_iff_compactSpace.1 (isCompact_closedStar T v)
  -- the part of the set in the star
  let F : Set ℂ := g '' (Subtype.val ⁻¹' S)
  have hF : IsCompact F := (hS.preimage continuous_subtype_val).isCompact.image hg
  have hFc : IsPreconnected F := by
    have h : IsPreconnected (Subtype.val ⁻¹' S : Set (closedStar T v)) := by
      rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image, Subtype.image_preimage_coe,
        inter_comm]
      exact isPreconnected_inter_closedStar T v (fun s hs h2 => (hedge s hs h2).exists) hconn
    exact h.image g hg.continuousOn
  have hFne : F.Nonempty := by
    obtain ⟨t, ht, hvt, h3⟩ := hpure {v} (T.singleton_mem v)
    obtain ⟨e, he, h2⟩ := Finset.exists_subset_card_eq (show 2 ≤ t.card by omega)
    obtain ⟨y, ⟨hyS, hye⟩, -⟩ := hedge e (T.down_closed t ht e he (Finset.card_pos.1 (by omega))) h2
    exact ⟨_, ⟨y, mem_biUnion (show t ∈ {t ∈ T.faces | t.card = 3 ∧ v ∈ t} from
      ⟨ht, h3, Finset.singleton_subset_iff.1 hvt⟩)
      (image_mono (preimage_mono (closedFace_mono he)) hye)⟩, hyS, rfl⟩
  -- the face in the plane
  let j : C → ℂ := fun y => g ⟨y, hv y.2⟩
  have hjF : ∀ y, j y ∉ F := fun y ⟨z, hz, e⟩ =>
    hCS y.2 ((show (z : X) = y from congrArg Subtype.val (hgi e)) ▸ hz)
  have hjc : Continuous j := hg.comp (continuous_subtype_val.subtype_mk _)
  have hji : Function.Injective j := fun y y' e =>
    Subtype.ext (congrArg (fun z : closedStar T v => (z : X)) (hgi e))
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have hC : IsOpen C := hS.isOpen_compl.connectedComponentIn
  have hj : IsOpenMap j := by
    have : Nonempty C := ⟨⟨x, hxC⟩⟩
    exact Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2)) (F := ℂ)
      (by simp [Complex.finrank_real_complex]) continuous_id Function.injective_id
      (fun y => ⟨(hC.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
        (chartAt (EuclideanSpace ℝ (Fin 2)) (y : X)), by simp⟩)
      (fun z => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ z⟩) hjc hji
  have hrange : range j = connectedComponentIn Fᶜ (j ⟨x, hxC⟩) := by
    have : PreconnectedSpace C :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    refine ((isPreconnected_range hjc).subset_connectedComponentIn (mem_range_self _)
      (range_subset_iff.2 hjF)).antisymm ?_
    let K : Set ℂ := g '' (Subtype.val ⁻¹' closure C)
    have hK : IsClosed K :=
      ((isClosed_closure.preimage continuous_subtype_val).isCompact.image hg).isClosed
    have hCK : range j ⊆ K := range_subset_iff.2 fun y => ⟨_, subset_closure y.2, rfl⟩
    have hKF : K ⊆ range j ∪ F := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases hyS : (y : X) ∈ S
      · exact Or.inr ⟨y, hyS, rfl⟩
      · have hyC : (y : X) ∈ C :=
          (isPreconnected_connectedComponentIn.subset_closure (t := closure C ∩ Sᶜ)
            (fun z hz => ⟨subset_closure hz, hCS hz⟩) inter_subset_left).subset_connectedComponentIn
              ⟨subset_closure hxC, hx⟩ inter_subset_right ⟨hy, hyS⟩
        exact Or.inl ⟨⟨y, hyC⟩, rfl⟩
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hj.isOpen_range
      hK.isOpen_compl (disjoint_compl_right.mono_left hCK) (fun z hz => ?_)
      ⟨_, mem_connectedComponentIn (hjF _), mem_range_self _⟩
    exact (em (z ∈ K)).imp_left fun h => (hKF h).resolve_right (connectedComponentIn_subset _ _ hz)
  obtain ⟨e⟩ := FieldTheoryResults.RTDefect.nonempty_homeomorph_boundedFace hF.isClosed hFc hFne
    (hjF ⟨x, hxC⟩)
    (hrange ▸ (isCompact_range hg).isBounded.subset (range_subset_iff.2 fun y => mem_range_self _))
  have hje := IsOpenEmbedding.of_continuous_injective_isOpenMap hjc hji hj
  exact ⟨(hje.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans e⟩

end FurtherNotions.RTDefect
