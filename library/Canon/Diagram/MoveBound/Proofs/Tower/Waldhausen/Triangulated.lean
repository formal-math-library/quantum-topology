/-
A piece of space as a list of tetrahedra placed by a linear map of weights.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Pieces
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Canon.Lemmas.LowDimensionalTopology.Tower.TetrahedronList
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.CornerLabels
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Triangulated pieces of space

A polyhedron of space that is the closure of its interior is the union of the tetrahedra of a
common triangulation with a map with pieces.  Numbering the vertices from one gives a list of
tetrahedra whose space of weights goes linearly onto the polyhedron, one to one, with the frontier
a union of faces and the map affine on every tetrahedron.

## Main results

* `LowDimensionalTopology.Tower.exists_triangulated_piece`: the list and the linear map.
-/

open Set Function NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The space of weights of corner labels is the union of the placed tetrahedra. -/
theorem iUnion_placeMap_eq {τ : Type} {N : ℕ} (V : τ → Fin 4 → Fin N) :
    (⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' univ) =
      ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4) := by
  ext z
  simp only [mem_iUnion, image_univ, Set.mem_range]
  exact ⟨fun ⟨t, y, hy⟩ => ⟨t, _, y.2, hy⟩, fun ⟨t, y, hy, he⟩ => ⟨t, ⟨y, hy⟩, he⟩⟩

/-- A simplex of space with at most three vertices has no interior. -/
theorem interior_convexHull_eq_empty {s : Finset (EuclideanSpace ℝ (Fin 3))} (hs : s.card ≤ 3) :
    interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) = ∅ := by
  classical
  refine not_nonempty_iff_eq_empty.1 fun hint => ?_
  have hne : s.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.1 h] at hint
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top] at hint
  have h := finrank_vectorSpan_image_finset_le (k := ℝ) (p := id) s (n := s.card - 1)
    (Nat.sub_add_cancel hne.card_pos).symm
  rw [Finset.coe_image, image_id, ← direction_affineSpan, hint, AffineSubspace.direction_top,
    finrank_top, finrank_euclideanSpace_fin] at h
  omega

open scoped Classical in
/-- **A piece of space as a list of tetrahedra.** -/
theorem exists_triangulated_piece {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {t K : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → W} (hX : IsPolyhedronWith t X) (hf : HasPiecesOn K f X)
    (hc : ContinuousOn f X) (hreg : X ⊆ closure (interior X)) :
    ∃ (d : ℕ × List (List ℕ)) (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      Manifold3.IsTetrahedronList d ∧
      (tetraList d).length ≤ (128 * t + 2 * (Module.finrank ℝ W * K ^ 2) + 2) ^ 12 ∧
      d.1 ≤ 4 * (128 * t + 2 * (Module.finrank ℝ W * K ^ 2) + 2) ^ 12 ∧
      (∀ (s : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) s b = V s b) ∧
      (∀ s, Injective (V s)) ∧
      Manifold3.tetrahedraSpace d = (⋃ s, placeMap V s '' stdSimplex ℝ (Fin 4)) ∧
      InjOn P (Manifold3.tetrahedraSpace d) ∧ P '' Manifold3.tetrahedraSpace d = X ∧
      (∀ u ∈ Manifold3.tetrahedraSpace d, ∀ v ∈ Manifold3.tetrahedraSpace d,
        (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X) ∧
      ∀ s, ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] W,
        EqOn f A (P '' (placeMap V s '' stdSimplex ℝ (Fin 4))) := by
  obtain ⟨T, hT, hTs, hglue, hU, hfr⟩ := hX.exists_complex_affine hf hc
  set B := (128 * t + 2 * (Module.finrank ℝ W * K ^ 2) + 2) ^ 12
  let H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)) := fun s =>
    convexHull ℝ (s : Set _)
  have hHcl : ∀ s, IsClosed (H s) := fun s => (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  set T₄ := T.filter fun s => s.card = 4
  have hcov : X = ⋃ s ∈ T₄, H s := by
    refine subset_antisymm (hreg.trans (closure_minimal ?_
      (T₄.finite_toSet.isClosed_biUnion fun s _ => hHcl s)))
      (iUnion₂_subset fun s hs => hU ▸ subset_iUnion₂_of_subset s (Finset.mem_filter.1 hs).1
        subset_rfl)
    have hbad : interior (⋃ s ∈ T \ T₄, H s) = ∅ := interior_biUnion_eq_empty _ fun s hs =>
      ⟨hHcl s, interior_convexHull_eq_empty (by
        obtain ⟨hsT, hs4⟩ := Finset.mem_sdiff.1 hs
        have := (hTs s hsT).2.1
        have : s.card ≠ 4 := fun h => hs4 (Finset.mem_filter.2 ⟨hsT, h⟩)
        omega)⟩
    intro z hz
    by_contra hzg
    have hopen : IsOpen (interior X \ ⋃ s ∈ T₄, H s) :=
      isOpen_interior.sdiff (T₄.finite_toSet.isClosed_biUnion fun s _ => hHcl s)
    have hsub : interior X \ ⋃ s ∈ T₄, H s ⊆ ⋃ s ∈ T \ T₄, H s := fun w hw => by
      obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 (hU.subset (interior_subset hw.1))
      exact mem_iUnion₂.2 ⟨s, Finset.mem_sdiff.2 ⟨hs, fun h =>
        hw.2 (mem_iUnion₂.2 ⟨s, h, hws⟩)⟩, hws⟩
    exact (hbad ▸ hopen.subset_interior_iff.2 hsub ⟨hz, hzg⟩ : z ∈ (∅ : Set _)).elim
  obtain ⟨d, P, hlist, hd1, hd2, hinj, himg, hface, hsub⟩ := exists_tetrahedronList T₄
    (fun s hs => (Finset.mem_filter.1 hs).2) (fun s hs => (hTs s (Finset.mem_filter.1 hs).1).2.2.1)
    fun s hs u hu => hglue s (Finset.mem_filter.1 hs).1 u (Finset.mem_filter.1 hu).1
  obtain ⟨V, hlab, hVinj, -, -, h4, hplace⟩ := Haken.exists_cornerLabels hlist
  rw [iUnion_placeMap_eq] at hplace
  have hcardT₄ : T₄.card ≤ B := (Finset.card_filter_le _ _).trans hT
  refine ⟨d, V, P, hlist, ?_, hd1.trans (Nat.mul_le_mul_left 4 hcardT₄), hlab, hVinj, hplace,
    hinj, himg.trans hcov.symm, fun u hu v hv huv hufr => ?_, fun s => ?_⟩
  · refine le_trans ?_ (hd2.le.trans hcardT₄)
    have : ∀ L : List (List ℕ), (L.foldr insertNew []).length ≤ L.length := fun L => by
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.foldr_cons, insertNew]
        cases decide ((L.foldr insertNew []).idxOf a < (L.foldr insertNew []).length) <;>
          simp only [cond_true, cond_false, List.length_cons] <;> omega
    exact (this _).trans (by simp)
  · obtain ⟨r, hr, hrX, hur⟩ := hfr _ hufr
    exact hrX (hsub r (fun s hs => hglue s (Finset.mem_filter.1 hs).1 r hr) u hu v hv huv hur)
  · obtain ⟨k, hk, hke⟩ := mem_tetraList.1 (List.getElem_mem s.isLt)
    obtain ⟨σ, hσ, hin, -⟩ := hface k hk
    obtain ⟨A, hA⟩ := (hTs σ (Finset.mem_filter.1 hσ).1).2.2.2.2
    refine ⟨A, hA.mono ?_⟩
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine hin _ (Conjugacy.mem_faceSet.2 ⟨⟨fun i => ?_, ?_⟩, fun i hi =>
      placeMap_apply_of_notMem _ _ fun b hb => hi ?_⟩)
    · simp only [placeMap, LinearMap.coe_sum, LinearMap.coe_smulRight, Finset.sum_apply,
        LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun b _ => mul_nonneg (ha.1 b)
        (by simp [Pi.single_apply]; split_ifs <;> simp)
    · simp [placeMap, Finset.sum_comm (γ := Fin (d.1 + 1)), Pi.single_apply, ha.2]
    · have h' : (V s b : ℕ) ∈ (tetraList d)[(s : ℕ)] := by
        rw [← hlab s b, cornerLabel, List.getD_eq_getElem _ _ s.isLt,
          List.getD_eq_getElem _ _ (b.isLt.trans_eq (h4 s).symm)]
        exact List.getElem_mem _
      rw [← hke, mem_sortLabels] at h'
      rw [← hb]
      exact h'.2

end LowDimensionalTopology.Tower
