/-
An invariant disc pushed off itself to an invariant piece of a zero level.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Symmetry
import Canon.Other.Proofs.Lemmas.Manifold.PL.CutAlongDisc
import Canon.Other.Proofs.Lemmas.Manifold.PL.CollarLevel

/-!
# Invariant pushed discs

Let a disc in an invariant manifold piece of a periodic polyhedron be carried to itself, and
suppose that every properly embedded disc with essential rim in a given open part of the
boundary meets the axis. Small positive
values on the vertices of the disc and negative values elsewhere, in a symmetric subdivision in
which the disc is full, are invariant; a pushed component of their zero level meets the axis, so it
is invariant, too.

## Main results

* `SmithConjecture.IsPeriodicPolyhedron.exists_subcomplex`: the complex on an invariant piece.
* `SmithConjecture.IsPeriodicPolyhedron.exists_pushed_disc`: the invariant pushed disc.
-/

open Set Function Topology Geometry
open Canon Canon.TriangleSurface

namespace SmithConjecture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ}

namespace IsPeriodicPolyhedron

omit [FiniteDimensional ℝ E] in
/-- A union of cells is the space of a finite subcomplex. -/
theorem exists_subcomplex (h : IsPeriodicPolyhedron K g p) {W : Set E}
    (hW : IsCellUnion K W) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = W ∧ L.faces ⊆ K.faces ∧
      ∀ s, s ∈ L.faces ↔ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ W := by
  obtain ⟨L, hL, hLs, hLf⟩ := exists_subcomplex_space h.finite hW.subset hW.convexHull_subset
  exact ⟨L, hL, hLs, fun s hs ↦ ((hLf s).1 hs).1, hLf⟩

/-- **The invariant pushed disc.** -/
theorem exists_pushed_disc (h : IsPeriodicPolyhedron K g p) {W : Set E} (hW : IsCellUnion K W)
    (hWg : g '' W = W) (hWm : IsPLManifoldSet 3 W) {R : Set E}
    (hR : ∃ U, IsOpen U ∧ R = plBoundary 3 W ∩ U) {j : (Fin 2 → ℝ) → E}
    (hj : IsPLDiscIn W R j) (hess : IsEssential R (ContinuousMap.id R) (j '' plSphere 1))
    (hjg : g '' (j '' plBall 2) = j '' plBall 2)
    (hmeet : ∀ j', IsPLDiscIn W R j' →
      IsEssential R (ContinuousMap.id R) (j' '' plSphere 1) →
      (j' '' plBall 2 ∩ axis K.space g).Nonempty) :
    ∃ (K' : SimplicialComplex ℝ E) (u : E → ℝ) (j' : (Fin 2 → ℝ) → E),
      IsPeriodicPolyhedron K' g p ∧ IsSubdivision K' K ∧ (∀ v, u v ≠ 0) ∧
      (∀ v, {v} ∈ K'.faces → u (g v) = u v) ∧ IsPLDiscIn W R j' ∧
      IsEssential R (ContinuousMap.id R) (j' '' plSphere 1) ∧
      g '' (j' '' plBall 2) = j' '' plBall 2 ∧
      ∃ U, IsOpen U ∧ j' '' plBall 2 = U ∩ {x | x ∈ W ∧ vertexMap K' u x = 0} := by
  classical
  obtain ⟨M, -, hM, hMs, -, -⟩ := exists_complex_image_plBall hj.isPiecewiseAffineOn hj.injOn
  set D := j '' plBall 2 with hD
  obtain ⟨K', hK', hsub, -, hfull⟩ := h.exists_invariant_subdivision ∅ (S := M.faces) hM
  have hWK := hW.of_isSubdivision hsub
  obtain ⟨L, hL, hLs, hLK, hLf⟩ := hK'.exists_subcomplex hWK
  have hU : ⋃ t ∈ M.faces, convexHull ℝ (t : Set E) = D := hMs
  have hDW : D ⊆ W := hj.mapsTo.image_subset
  have hcl : ∀ s ∈ K'.faces, (↑s ⊆ D ∨ (openFace s ∩ D).Nonempty) →
      convexHull ℝ (s : Set E) ⊆ D := by
    intro s hs hsD
    have := hfull M.faces subset_rfl s hs
    rw [hU] at this
    exact this hsD
  -- the faces in the disc
  let K₂ : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ L.faces ∧ convexHull ℝ (s : Set E) ⊆ D}
      isRelLowerSet_faces := fun s hs ↦ ⟨L.nonempty_of_mem_faces hs.1, fun u hu hne ↦
        ⟨L.down_closed hs.1 hu hne, (convexHull_mono (Finset.coe_subset.2 hu)).trans hs.2⟩⟩
      indep := fun hs ↦ L.indep hs.1
      inter_subset_convexHull := fun hs ht ↦ L.inter_subset_convexHull hs.1 ht.1 }
  have hK₂ : K₂.faces.Finite := hL.subset fun s hs ↦ hs.1
  have hsp : D = K₂.space := by
    refine Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_
    · obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace L (hLs.superset (hDW hy))
      exact SimplicialComplex.mem_space_iff.2
        ⟨s, ⟨hs, hcl s (hLK hs) (.inr ⟨y, hys, hy⟩)⟩, openFace_subset_convexHull s hys⟩
    · obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
      exact hs.2 hys
  obtain ⟨hT, hrim, hsimp⟩ :=
    isDisc_topFaces_of_image_eq hK₂ hj.isPiecewiseAffineOn hj.injOn hsp
  set T := topFaces hK₂ 2
  have hTK : ∀ t ∈ T, t ∈ L.faces ∧ convexHull ℝ (t : Set E) ⊆ D := fun t ht ↦
    ((mem_topFaces hK₂).1 ht).1
  have hvert : ∀ v, {v} ∈ K'.faces → (v ∈ vertices T ↔ v ∈ D) := by
    refine fun v hv ↦ ⟨fun hvT ↦ ?_, fun hvD ↦ ?_⟩
    · obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hvT
      exact (hTK t ht).2 (subset_convexHull ℝ _ hvt)
    · have hvL : {v} ∈ L.faces := (hLf _).2 ⟨hv, by simpa using hDW hvD⟩
      have hv₂ : ({v} : Finset E) ∈ simplices T := by
        rw [hsimp, hK₂.mem_toFinset]
        exact ⟨hvL, by simpa using hvD⟩
      obtain ⟨-, t, ht, hvt⟩ := mem_simplices.1 hv₂
      exact mem_vertices.2 ⟨t, ht, hvt (Finset.mem_singleton_self v)⟩
  have hfullT : ∀ s ∈ L.faces, s ⊆ vertices T → ∃ t ∈ T, s ⊆ t := by
    intro s hs hsV
    have hsD : (s : Set E) ⊆ D := fun v hv ↦
      (hvert v (K'.down_closed (hLK hs) (Finset.singleton_subset_iff.2 hv) (by simp))).1 (hsV hv)
    have hs₂ : s ∈ simplices T := by
      rw [hsimp, hK₂.mem_toFinset]
      exact ⟨hs, hcl s (hLK hs) (.inl hsD)⟩
    exact (mem_simplices.1 hs₂).2
  have hbd : ∀ s ∈ simplices T,
      convexHull ℝ (s : Set E) ⊆ plBoundary 3 L.space ↔ s ∈ simplices (boundary T) := by
    intro s hs
    rw [hsimp, hK₂.mem_toFinset] at hs
    rw [hLs]
    constructor
    · intro hsb
      obtain ⟨y, hy⟩ := openFace_nonempty (L.nonempty_of_mem_faces hs.1)
      have hyr : y ∈ j '' plSphere 1 := hj.inter_plBoundary ▸
        ⟨hs.2 (openFace_subset_convexHull s hy), hsb (openFace_subset_convexHull s hy)⟩
      rw [← hrim] at hyr
      obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hyr
      obtain ⟨-, t, ht, het⟩ := mem_edges.1 (TriangleSurface.mem_boundary.1 he).1
      have hne : e.Nonempty := Finset.coe_nonempty.1
        ((convexHull_nonempty_iff (𝕜 := ℝ)).1 ⟨y, hye⟩)
      exact mem_simplices.2 ⟨L.nonempty_of_mem_faces hs.1, e, he,
        face_subset_of_mem hs.1 (L.down_closed (hTK t ht).1 het hne) hy hye⟩
    · intro hsb
      obtain ⟨-, e, he, hse⟩ := mem_simplices.1 hsb
      refine (convexHull_mono (Finset.coe_subset.2 hse)).trans fun y hy ↦ ?_
      have hy' : y ∈ j '' plSphere 1 := hrim ▸ mem_iUnion₂.2 ⟨e, he, hy⟩
      rw [← hj.inter_plBoundary] at hy'
      exact hy'.2
  obtain ⟨ε, hε, hpush⟩ := Canon.exists_pushed_disc hL (hLs.symm ▸ hWm) hT
    (fun t ht ↦ (hTK t ht).1) hfullT (.inl hbd)
    (by rw [hLs]; exact hR) (ContinuousMap.id R)
    (hrim.symm ▸ hess)
  set u : E → ℝ := fun v ↦ if v ∈ vertices T then ε / 2 else -1 with hu
  obtain ⟨j', hj', hess', V, hV, hD'⟩ := hpush u (fun v hv ↦ by simp [u, hv, hε])
    (fun b _ hb ↦ by simp [u, hb]) (fun v hv b _ hb ↦ by simp [u, hv, hb, hε])
  rw [hLs] at hj'
  have hug : ∀ v, {v} ∈ K'.faces → u (g v) = u v := by
    intro v hv
    have hgv : {g v} ∈ K'.faces := by simpa using hK'.image_mem _ hv
    simp only [u]
    refine if_congr ((hvert _ hgv).trans (Iff.trans ?_ (hvert v hv).symm)) rfl rfl
    conv_lhs => rw [← hjg, g.injective.mem_set_image]
  have hD'' : j' '' plBall 2 = V ∩ {x | x ∈ W ∧ vertexMap K' u x = 0} := by
    rw [hD']
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, hLs]
    refine and_congr_right fun _ ↦ and_congr_right fun hx ↦ ?_
    rw [vertexMap_eq_of_subset hLK (hLs.superset hx)]
  have hu0 : ∀ v, u v ≠ 0 := fun v ↦ by
    simp only [u]
    split_ifs
    · exact (half_pos hε).ne'
    · norm_num
  refine ⟨K', u, j', hK', hsub, hu0, hug, hj', hess', ?_, V, hV, hD''⟩
  -- a fixed point of the pushed disc keeps it invariant
  obtain ⟨z, hzD, hz⟩ := hmeet j' hj' hess'
  set D' := j' '' plBall 2
  have hD'c : IsCompact D' := (isCompact_plBall 2).image_of_continuousOn hj'.isPiecewiseAffineOn.1
  have hD'n : _root_.IsPreconnected D' :=
    (convex_plBall 2).isPreconnected.image j' hj'.isPiecewiseAffineOn.1
  have hmaps : ∀ x ∈ D', g x ∈ D' := by
    intro x hx
    refine (hD'n.image g g.continuous.continuousOn).subset_of_inter_isOpen
      (Y := {x | x ∈ W ∧ vertexMap K' u x = 0}) ?_ hD'c.isClosed hV hD''
      ⟨z, ⟨⟨z, hzD, hz.2⟩, hzD⟩⟩ (mem_image_of_mem g hx)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyW, hy0⟩ := (hD''.subset hy).2
    exact ⟨hWg.subset (mem_image_of_mem g hyW),
      (vertexMap_symm_eq hK'.image_mem (hsub.space_eq.superset (hW.subset hyW)) hug).trans hy0⟩
  refine subset_antisymm (image_subset_iff.2 hmaps) fun x hx ↦ ?_
  refine ⟨g^[p - 1] x, ?_, ?_⟩
  · exact MapsTo.iterate (fun a ha ↦ hmaps a ha) (p - 1) hx
  · rw [← iterate_succ_apply' g, Nat.succ_eq_add_one, Nat.sub_add_cancel h.prime.one_le,
      h.iterate_eq]

end IsPeriodicPolyhedron

end SmithConjecture
