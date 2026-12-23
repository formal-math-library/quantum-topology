import Canon.LatticeConjectures.WalkerWang.CraneYetter.Proofs.Triangulation.Covering
import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Manifold.Triangulation
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Triangulations by complexes of class `C¹`

A complex of class `C¹` triangulates its image. So a closed manifold of class `C¹` is triangulated
by such a complex.

This generalises `Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Triangulation`,
which is smooth and over three-space, to one derivative and any model with corners: the arguments
are the same.

## Main results

* `LatticeConjectures.IsC1ComplexIn.exists_triangulation`
* `LatticeConjectures.exists_isC1ComplexIn_triangulation`
-/

open Set Geometry
open scoped Manifold ContDiff

namespace LatticeConjectures

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A complex of class `C¹` in a Hausdorff manifold triangulates its image. -/
theorem IsC1ComplexIn.exists_triangulation [T2Space M] {K : SimplicialComplex ℝ E} {h : E → M}
    (hh : IsC1ComplexIn I K h) :
    ∃ (T : Triangulation (h '' K.space)) (ι : Fin T.numVertices ↪ E),
      (∀ s, s ∈ T.complex.faces ↔ s.map ι ∈ K.faces) ∧
        ∀ x : geometricRealization T.complex, (T.homeo x : M) = h (∑ i, x.1 i • ι i) := by
  classical
  let V : Finset E := hh.finite.toFinset.biUnion id
  let ι : Fin V.card ↪ E := V.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hι : ∀ v, v ∈ V ↔ ∃ i, ι i = v := fun v ↦
    ⟨fun hv ↦ ⟨V.equivFin ⟨v, hv⟩, by simp [ι]⟩, by rintro ⟨i, rfl⟩; exact (V.equivFin.symm i).2⟩
  have hVt : ∀ t ∈ K.faces, ∀ v ∈ t, v ∈ V := fun t ht v hv ↦
    Finset.mem_biUnion.2 ⟨t, hh.finite.mem_toFinset.2 ht, hv⟩
  let C : AbstractSimplicialComplex (Fin V.card) :=
    { faces := {s | s.map ι ∈ K.faces}
      isRelLowerSet_faces := fun {s} hs ↦
        ⟨Finset.map_nonempty.1 (K.nonempty_of_mem_faces hs), fun r hrs hr ↦
          K.down_closed hs (Finset.map_subset_map.2 hrs) (hr.map)⟩
      singleton_mem := fun i ↦ by
        obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.1 ((hι (ι i)).2 ⟨i, rfl⟩)
        exact K.down_closed (hh.finite.mem_toFinset.1 ht)
          (by simpa using (hit : ι i ∈ t)) ((Finset.singleton_nonempty i).map) }
  let F : (Fin V.card → ℝ) → E := fun x ↦ ∑ i, x i • ι i
  -- the weights on a face
  let w : (Fin V.card → ℝ) → E → ℝ := fun x v ↦ ∑ i with ι i = v, x i
  have hw : ∀ x i, w x (ι i) = x i := fun x i ↦ by
    simp only [w, ι.injective.eq_iff]
    rw [Finset.sum_filter]
    simp
  have hpt : ∀ {s : Finset (Fin V.card)} {x}, x ∈ closedSimplex s →
      (∀ v ∈ s.map ι, 0 ≤ w x v) ∧ ∑ v ∈ s.map ι, w x v = 1 ∧ ∑ v ∈ s.map ι, w x v • v = F x := by
    intro s x hx
    refine ⟨fun v hv ↦ ?_, ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
      rw [hw]
      exact hx.1.1 i
    · simp only [Finset.sum_map, hw]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hx.2 i hi).trans hx.1.2
    · simp only [Finset.sum_map, hw]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [hx.2 i hi]
  have hbary : ∀ x ∈ geometricRealization C, ∀ i, bary K (ι i) (F x) = x i := by
    intro x hx i
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨h0, h1, h2⟩ := hpt hxs
    rw [← h2, bary_eq (t := s.map ι) hs h0 h1]
    split_ifs with hi
    · exact hw x i
    · exact (hxs.2 i fun h ↦ hi (Finset.mem_map_of_mem ι h)).symm
  have hmaps : MapsTo F (geometricRealization C) K.space := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨h0, h1, h2⟩ := hpt hxs
    exact K.convexHull_subset_space hs (Finset.mem_convexHull'.2 ⟨w x, h0, h1, h2⟩)
  have hback : ∀ y ∈ K.space, ∃ x ∈ geometricRealization C, F x = y := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨h0, h1, h2, h3⟩ := bary_spec ht hyt
    let s : Finset (Fin V.card) := {i | ι i ∈ t}
    have hst : s.map ι = t := by
      ext v
      simp only [Finset.mem_map, s, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hv ↦ ?_⟩
      obtain ⟨i, rfl⟩ := (hι v).1 (hVt t ht v hv)
      exact ⟨i, hv, rfl⟩
    have hzero : ∀ i ∉ s, bary K (ι i) y = 0 := fun i hi ↦
      h1 _ fun h ↦ hi (by simp [s, h])
    refine ⟨fun i ↦ bary K (ι i) y, mem_iUnion₂.2 ⟨s, show s.map ι ∈ K.faces from hst ▸ ht,
      ⟨⟨fun i ↦ h0 _, ?_⟩, hzero⟩⟩, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hzero i hi]
      rw [← hst, Finset.sum_map] at h2
      exact h2
    · change ∑ i, bary K (ι i) y • ι i = y
      rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by rw [hzero i hi, zero_smul]]
      rw [← hst, Finset.sum_map] at h3
      exact h3
  have hcpt : CompactSpace (geometricRealization C) :=
    isCompact_iff_compactSpace.1 ((Set.toFinite C.faces).isCompact_biUnion fun s _ ↦
      (isCompact_stdSimplex ℝ _).of_isClosed_subset (isClosed_closedSimplex s) fun x hx ↦ hx.1)
  let G : geometricRealization C → h '' K.space := fun x ↦
    ⟨h (F x), mem_image_of_mem h (hmaps x.2)⟩
  have hG : Continuous G :=
    (hh.continuousOn.comp_continuous (by fun_prop) fun x ↦ hmaps x.2).subtype_mk _
  have hbij : Function.Bijective G := by
    refine ⟨fun x y hxy ↦ Subtype.ext (funext fun i ↦ ?_), fun p ↦ ?_⟩
    · rw [← hbary x x.2 i, ← hbary y y.2 i,
        hh.injOn (hmaps x.2) (hmaps y.2) (congrArg Subtype.val hxy)]
    · obtain ⟨y, hy, hyp⟩ := p.2
      obtain ⟨x, hx, rfl⟩ := hback y hy
      exact ⟨⟨x, hx⟩, Subtype.ext hyp⟩
  exact ⟨⟨V.card, C, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij) hG⟩, ι,
    fun _ ↦ Iff.rfl, fun _ ↦ rfl⟩

variable (I) in
/-- A closed manifold of class `C¹` has a triangulation by a complex of class `C¹`. -/
theorem exists_isC1ComplexIn_triangulation [FiniteDimensional ℝ E'] [T2Space M] [CompactSpace M]
    [Nonempty M] [IsManifold I 1 M] [BoundarylessManifold I M] :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ)) (h : (Fin m → ℝ) → M) (T : Triangulation M)
      (ι : Fin T.numVertices ↪ (Fin m → ℝ)), IsC1ComplexIn I K h ∧
        (∀ s, s ∈ T.complex.faces ↔ s.map ι ∈ K.faces) ∧
        ∀ x : geometricRealization T.complex, T.homeo x = h (∑ i, x.1 i • ι i) := by
  obtain ⟨m, K, h, hh, hcov⟩ := exists_isC1ComplexIn_covering I (M := M) isCompact_univ
  obtain ⟨T, ι, hT, hTh⟩ := hh.exists_triangulation
  exact ⟨m, K, h, ⟨T.numVertices, T.complex, T.homeo.trans
    ((Homeomorph.setCongr (univ_subset_iff.1 (hcov.trans interior_subset))).trans
      (Homeomorph.Set.univ M))⟩, ι, hh, hT, hTh⟩

end LatticeConjectures
