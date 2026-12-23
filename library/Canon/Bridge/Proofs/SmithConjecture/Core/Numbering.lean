/-
The numbered complex of an invariant union of cells.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Setting
import Canon.Bridge.Proofs.SmithConjecture.Engine.Simplicial
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Numbered triangulations of invariant unions of cells

The faces of a periodic polyhedron in an invariant union of cells, with the vertices numbered
along their ranks, triangulate it. The symmetry then acts as a permutation of the numbers that is
increasing on every face.

## Main definitions

* `SmithConjecture.IsNumbering`: such a triangulation, with its linear map and permutation.

## Main results

* `SmithConjecture.IsPeriodicPolyhedron.exists_isNumbering`: they exist.
-/

open Set Function Topology Geometry

namespace SmithConjecture

open Canon Engine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A triangulation of `W` on numbered vertices, linear on every simplex, in which the symmetry is
a permutation `σ` of the numbers, increasing on every tetrahedron. Its fixed points lie on
edges. -/
structure IsNumbering (g : E → E) (p : ℕ) (W : Set E) (T : Triangulation W)
    (L : (Fin T.numVertices → ℝ) →L[ℝ] E) (σ : Equiv.Perm (Fin T.numVertices)) : Prop where
  isTopologicalManifold : IsTopologicalManifoldWithBoundary 3 W
  simplicial : IsSimplicial T.tetraComplex σ
  iterate_eq : ∀ v, σ^[p] v = v
  coe_spaceHomeo : ∀ x, (T.spaceHomeo x : E) = L x
  map_perm : ∀ x, L (x ∘ σ.symm) = g (L x)
  mem_plBoundary_iff : ∀ x ∈ T.geometricComplex.space,
    (x ∈ plBoundary 3 T.geometricComplex.space ↔ L x ∈ plBoundary 3 W)
  exists_edge_of_fixed : ∀ x ∈ T.geometricComplex.space, g (L x) = L x →
    ∃ e : Finset (Fin T.numVertices), e.card ≤ 2 ∧ x ∈ closedSimplex e

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The vertices of a finite set, numbered along given ranks. -/
theorem exists_numbering (V : Finset E) (r : E → ℕ) :
    ∃ ι : Fin V.card ↪ E, (∀ v, v ∈ V ↔ ∃ i, ι i = v) ∧ Monotone (r ∘ ι) := by
  let e : Fin V.card → E := fun i ↦ V.equivFin.symm i
  refine ⟨⟨e ∘ Tuple.sort (r ∘ e), (Subtype.val_injective.comp V.equivFin.symm.injective).comp
    (Tuple.sort (r ∘ e)).injective⟩, fun v ↦ ⟨fun hv ↦ ?_, ?_⟩, Tuple.monotone_sort (r ∘ e)⟩
  · exact ⟨(Tuple.sort (r ∘ e)).symm (V.equivFin ⟨v, hv⟩), by simp [e]⟩
  · rintro ⟨i, rfl⟩
    exact (V.equivFin.symm _).2

namespace IsNumbering

variable {g : E → E} {p : ℕ} {W : Set E} {T : Triangulation W}
  {L : (Fin T.numVertices → ℝ) →L[ℝ] E} {σ : Equiv.Perm (Fin T.numVertices)}

/-- The realisation is a polyhedral 3-manifold. -/
theorem manifold (h : IsNumbering g p W T L σ) : IsPLManifoldSet 3 T.geometricComplex.space :=
  T.isPLManifoldSet_geometricComplex h.isTopologicalManifold

/-- The tetrahedra form a pseudo-manifold. -/
theorem isPseudoManifold (h : IsNumbering g p W T L σ) : T.tetraComplex.IsPseudoManifold :=
  T.isPseudoManifold_tetraComplex h.isTopologicalManifold

/-- The linear map carries the realisation onto `W`. -/
theorem image_space (h : IsNumbering g p W T L σ) : L '' T.geometricComplex.space = W := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h.coe_spaceHomeo ⟨x, hx⟩ ▸ (T.spaceHomeo ⟨x, hx⟩).2
  · intro hy
    exact ⟨_, (T.spaceHomeo.symm ⟨y, hy⟩).2,
      by rw [← h.coe_spaceHomeo, T.spaceHomeo.apply_symm_apply]⟩

/-- The linear map is injective on the realisation. -/
theorem injOn (h : IsNumbering g p W T L σ) : InjOn L T.geometricComplex.space :=
  fun x hx y hy e ↦ congrArg Subtype.val (T.spaceHomeo.injective (Subtype.ext
    ((h.coe_spaceHomeo ⟨x, hx⟩).trans (e.trans (h.coe_spaceHomeo ⟨y, hy⟩).symm))))

end IsNumbering

open Classical in
/-- **Numbered triangulations**: an invariant union of cells of a periodic polyhedron that is a
3-manifold has a numbered triangulation. -/
theorem IsPeriodicPolyhedron.exists_isNumbering [FiniteDimensional ℝ E]
    {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ} (h : IsPeriodicPolyhedron K g p)
    {W : Set E} (hW : IsCellUnion K W) (hWg : g '' W = W) (hWm : IsPLManifoldSet 3 W) :
    ∃ (T : Triangulation W) (L : (Fin T.numVertices → ℝ) →L[ℝ] E)
      (σ : Equiv.Perm (Fin T.numVertices)), IsNumbering g p W T L σ := by
  obtain ⟨r, hr, hinj⟩ := h.exists_rank
  let S : Set (Finset E) := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ W}
  have hS : S.Finite := h.finite.subset fun s hs ↦ hs.1
  have hdown : ∀ {s u : Finset E}, s ∈ S → u ⊆ s → u.Nonempty → u ∈ S := fun hs hu hne ↦
    ⟨K.down_closed hs.1 hu hne, (convexHull_mono (Finset.coe_subset.2 hu)).trans hs.2⟩
  have hgS : ∀ s ∈ S, s.image g ∈ S := fun s hs ↦ ⟨h.image_mem s hs.1, by
    rw [Finset.coe_image, show (g : E → E) = (g.toLinearEquiv : E →ₗ[ℝ] E) from rfl,
      ← LinearMap.image_convexHull]
    exact (image_mono hs.2).trans hWg.subset⟩
  let V : Finset E := hS.toFinset.biUnion id
  have hV : ∀ {v}, v ∈ V ↔ ∃ s ∈ S, v ∈ s := fun {v} ↦ by simp [V]
  obtain ⟨ι, hι, hmono⟩ := exists_numbering V r
  have hsurj : ∀ {s}, s ∈ S → ∀ v ∈ s, ∃ i, ι i = v := fun hs v hv ↦
    (hι v).1 (hV.2 ⟨_, hs, hv⟩)
  -- the permutation
  have hgι : ∀ i, ∃ j, ι j = g (ι i) := fun i ↦ by
    obtain ⟨s, hs, his⟩ := hV.1 ((hι (ι i)).2 ⟨i, rfl⟩)
    exact hsurj (hgS s hs) _ (Finset.mem_image_of_mem _ his)
  choose σf hσf using hgι
  have hσinj : Injective σf := fun a b e ↦ ι.injective (g.injective (by rw [← hσf, ← hσf, e]))
  let σ : Equiv.Perm (Fin V.card) := Equiv.ofBijective σf (Finite.injective_iff_bijective.1 hσinj)
  have hσ : ∀ i, ι (σ i) = g (ι i) := hσf
  -- the complex
  let C : AbstractSimplicialComplex (Fin V.card) :=
    { faces := {s | s.map ι ∈ S}
      isRelLowerSet_faces := fun {s} hs ↦
        ⟨Finset.map_nonempty.1 (K.nonempty_of_mem_faces hs.1), fun u hus hu ↦
          hdown hs (Finset.map_subset_map.2 hus) hu.map⟩
      singleton_mem := fun i ↦ by
        obtain ⟨s, hs, his⟩ := hV.1 ((hι (ι i)).2 ⟨i, rfl⟩)
        exact hdown hs (by simpa using his) (Finset.singleton_nonempty i).map }
  have hCg : ∀ s ∈ C.faces, s.image σ ∈ C.faces := fun s (hs : s.map ι ∈ S) ↦ by
    show (s.image σ).map ι ∈ S
    convert hgS _ hs using 1
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun i _ ↦ hσ i
  let L : (Fin V.card → ℝ) →L[ℝ] E := (Fintype.linearCombination ℝ ι).toContinuousLinearMap
  have hL : ∀ x, L x = ∑ i, x i • ι i := fun x ↦ by
    simp [L, Fintype.linearCombination_apply]
  have hpt : ∀ {s : Finset (Fin V.card)} {x}, x ∈ closedSimplex s →
      (∀ v ∈ s.map ι, 0 ≤ Function.extend ι x 0 v) ∧
      ∑ v ∈ s.map ι, Function.extend ι x 0 v = 1 ∧
      ∑ v ∈ s.map ι, Function.extend ι x 0 v • v = L x := by
    intro s x hx
    refine ⟨fun v hv ↦ ?_, ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
      rw [ι.injective.extend_apply]
      exact hx.1.1 i
    · simp only [Finset.sum_map, ι.injective.extend_apply]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hx.2 i hi).trans hx.1.2
    · simp only [Finset.sum_map, ι.injective.extend_apply, hL]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [hx.2 i hi]
  have hbary : ∀ x ∈ geometricRealization C, ∀ i, bary K (ι i) (L x) = x i := fun x hx i ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨h0, h1, h2⟩ := hpt hxs
    rw [← h2, bary_eq (t := s.map ι) hs.1 h0 h1]
    split_ifs with hi
    · exact ι.injective.extend_apply _ _ _
    · exact (hxs.2 i fun h' ↦ hi (Finset.mem_map_of_mem ι h')).symm
  have hmaps : MapsTo L (geometricRealization C) W := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨h0, h1, h2⟩ := hpt hxs
    exact hs.2 (Finset.mem_convexHull'.2 ⟨_, h0, h1, h2⟩)
  -- every point of `W` is reached, and a fixed one from an edge
  have hback : ∀ y ∈ W, ∃ x ∈ geometricRealization C, L x = y ∧ (g y = y →
      ∃ e : Finset (Fin V.card), e.card ≤ 2 ∧ x ∈ closedSimplex e) := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace K (hW.subset hy)
    have htS : t ∈ S := ⟨ht, hW.convexHull_subset t ht ⟨y, hyt, hy⟩⟩
    obtain ⟨h0, h1, h2, h3⟩ := bary_spec ht (openFace_subset_convexHull t hyt)
    let s : Finset (Fin V.card) := {i | ι i ∈ t}
    have hst : s.map ι = t := by
      ext v
      simp only [Finset.mem_map, s, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hv ↦ ?_⟩
      obtain ⟨i, rfl⟩ := hsurj htS v hv
      exact ⟨i, hv, rfl⟩
    have hzero : ∀ i ∉ s, bary K (ι i) y = 0 := fun i hi ↦
      h1 _ fun h' ↦ hi (by simp [s, h'])
    have hxs : (fun i ↦ bary K (ι i) y) ∈ closedSimplex s := by
      refine ⟨⟨fun i ↦ h0 _, ?_⟩, hzero⟩
      rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hzero i hi]
      rwa [← hst, Finset.sum_map] at h2
    refine ⟨_, mem_iUnion₂.2 ⟨s, show s.map ι ∈ S from hst ▸ htS, hxs⟩, ?_, fun hgy ↦ ?_⟩
    · rw [hL, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by
        rw [hzero i hi, zero_smul]]
      rwa [← hst, Finset.sum_map] at h3
    · refine ⟨s, ?_, hxs⟩
      have hgt : g y ∈ openFace (t.image g) := by
        obtain ⟨w, hw, hw₁, rfl⟩ := hyt
        refine ⟨fun b ↦ w (g.symm b), fun b hb ↦ ?_, ?_, ?_⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
          simpa using hw a ha
        · rw [Finset.sum_image g.injective.injOn]
          simpa using hw₁
        · rw [Finset.sum_image g.injective.injOn, map_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by simp
      rw [hgy] at hgt
      have he := face_eq_of_mem_openFace ht (h.image_mem t ht) hyt hgt
      rw [← Finset.card_map ι, hst]
      exact h.card_fixed t ht fun v hv ↦
        h.apply_eq_of_mem ht hv (he ▸ Finset.mem_image_of_mem g hv)
  have hcpt : CompactSpace (geometricRealization C) :=
    isCompact_iff_compactSpace.1 ((Set.toFinite C.faces).isCompact_biUnion fun s _ ↦
      (isCompact_stdSimplex ℝ _).of_isClosed_subset (isClosed_closedSimplex s) fun x hx ↦ hx.1)
  let G : geometricRealization C → W := fun x ↦ ⟨L x, hmaps x.2⟩
  have hbij : Bijective G := by
    refine ⟨fun x y hxy ↦ Subtype.ext (funext fun i ↦ ?_), fun y ↦ ?_⟩
    · rw [← hbary x x.2 i, ← hbary y y.2 i, show L x = L y from congrArg Subtype.val hxy]
    · obtain ⟨x, hx, hxy, -⟩ := hback y y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let T : Triangulation W :=
    ⟨V.card, C, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij)
      ((L.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hT : ∀ x, (T.spaceHomeo x : E) = L x := fun x ↦ rfl
  have hM : IsTopologicalManifoldWithBoundary 3 W := ⟨inferInstance, inferInstance, fun x ↦ by
    obtain ⟨U, f, hf, hxU⟩ := hWm x.1 x.2
    obtain ⟨e, he, -⟩ := hf.exists_halfSpace_chart x
    exact ⟨e, he ▸ hxU⟩⟩
  refine ⟨T, L, σ, hM, ⟨fun s hs ↦ ?_, fun s hs a ha b hb hab ↦ ?_⟩, fun v ↦ ?_, hT,
    fun x ↦ ?_, fun x hx ↦ ?_, fun x hx hgx ↦ ?_⟩
  · obtain ⟨hs, hc⟩ := T.mem_tets.1 hs
    exact T.mem_tets.2 ⟨hCg s hs, (Finset.card_image_of_injective s σ.injective).trans hc⟩
  · have hs' : s.map ι ∈ S := (T.mem_tets.1 hs).1
    have hne : r (ι a) ≠ r (ι b) := fun e ↦ hab.ne (ι.injective (hinj _ hs'.1
      (Finset.mem_map_of_mem ι ha) (Finset.mem_map_of_mem ι hb) e))
    have hr' : ∀ i ∈ s, r (ι (σ i)) = r (ι i) := fun i hi ↦ by
      rw [hσ, hr _ (K.down_closed hs'.1
        (Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem ι hi)) (Finset.singleton_nonempty _))]
    refine lt_of_not_ge fun hle ↦ hne (le_antisymm (hmono hab.le) ?_)
    rw [← hr' a ha, ← hr' b hb]
    exact hmono hle
  · refine ι.injective ?_
    have hk : ∀ k, ι (σ^[k] v) = (⇑g)^[k] (ι v) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', hσ, ih]
    rw [hk, h.iterate_eq]
  · rw [hL, hL, map_sum]
    refine Fintype.sum_equiv σ.symm _ _ fun i ↦ ?_
    simp [map_smul, ← hσ]
  · refine ((T.mem_plBoundary_iff hM ⟨x, hx⟩).trans
      (mem_plBoundary_iff_mem_manifoldBoundary hWm _).symm)
  · obtain ⟨x', hx', hxx, he⟩ := hback (L x) (hmaps (T.space_geometricComplex ▸ hx))
    obtain rfl : x' = x := funext fun i ↦ by
      rw [← hbary x' hx' i, ← hbary x (T.space_geometricComplex ▸ hx) i, hxx]
    exact he hgx

end SmithConjecture
