/-
Subdivisions of triangulated simple polyhedra and of the complexes around them.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LocalKinds
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Skeleton
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SubdivisionExtension
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement

/-!
# Subdivisions of spine complexes

A subdivision of a triangulated simple polyhedron has the same singular set and the same nodes,
and one derived subdivision makes the singular set full.  A full subcomplex stays full in a
derived subdivision, where it is derived itself, and every finite complex inside another becomes a
subdivided full subcomplex after a subdivision.

## Main results

* `Canon.GluingSpines.isSpineComplex_of_isSubdivision`, `nodes_eq_of_isSubdivision`: subdivisions.
* `Canon.GluingSpines.isFullSingular_derived`: derived subdivisions.
* `Canon.GluingSpines.fullSet_derived`, `faces_restrict_derived`: full subcomplexes.
* `Canon.GluingSpines.exists_subdivision_restrict`: a complex inside another.
-/

noncomputable section

open Set Geometry
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K L L₁ : SimplicialComplex ℝ E} {c : Finset E → E} {A : Set E}

section Subdivision

variable [FiniteDimensional ℝ E] (hL : L.faces.Finite) (hL₁ : L₁.faces.Finite)
  (hsub : IsSubdivision L₁ L) (h : IsSimpleSpine L.space)

omit [DecidableEq E] [FiniteDimensional ℝ E] in
include hsub h in
/-- A subdivision of a simple polyhedron is one. -/
theorem isSimpleSpine_of_isSubdivision : IsSimpleSpine L₁.space := by
  rw [hsub.space_eq]
  exact h

include hL₁ hsub h in
/-- A subdivision of a triangulated simple polyhedron is a spine complex. -/
theorem isSpineComplex_of_isSubdivision : IsSpineComplex L₁ :=
  isSpineComplex_of_isSimpleSpine hL₁ (isSimpleSpine_of_isSubdivision hsub h)

omit [NormedSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E] in
/-- The image of the singular set depends on the space alone. -/
theorem image_spineSingularSet_congr {X Y : Set E} (e : X = Y) :
    Subtype.val '' spineSingularSet X = Subtype.val '' spineSingularSet Y := by
  subst e
  rfl

omit [NormedSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E] in
/-- The image of the set of cone points depends on the space alone. -/
theorem image_spineVertices_congr {X Y : Set E} (e : X = Y) :
    Subtype.val '' spineVertices X = Subtype.val '' spineVertices Y := by
  subst e
  rfl

include hL h in
/-- The nodes are the cone points. -/
theorem nodes_eq_image : nodes hL = Subtype.val '' spineVertices L.space := by
  ext q
  refine ⟨fun ⟨hq, hcard⟩ ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := (isSpineComplex_of_isSimpleSpine hL h).link q hq
    obtain rfl : n = 4 := hn.card_branch.symm.trans hcard
    exact ⟨⟨q, L.convexHull_subset_space hq (subset_convexHull ℝ _ (by simp))⟩,
      (mem_spineVertices_iff hL h _).2 ⟨q, rfl, hq, hn⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨q, rfl, hq, hn⟩ := (mem_spineVertices_iff hL h x).1 hx
    exact ⟨hq, hn.card_branch⟩

include hsub h in
/-- A subdivision keeps the singular set. -/
theorem singularSet_eq_of_isSubdivision : singularSet hL₁ = singularSet hL := by
  rw [← image_spineSingularSet hL₁ (isSimpleSpine_of_isSubdivision hsub h),
    ← image_spineSingularSet hL h]
  exact image_spineSingularSet_congr hsub.space_eq

include hsub h in
/-- A subdivision keeps the nodes. -/
theorem nodes_eq_of_isSubdivision : nodes hL₁ = nodes hL := by
  rw [nodes_eq_image hL₁ (isSimpleSpine_of_isSubdivision hsub h), nodes_eq_image hL h]
  exact image_spineVertices_congr hsub.space_eq

include h in
/-- One derived subdivision makes the singular set full. -/
theorem isFullSingular_derived (hc : IsCentreMap L c) :
    IsFullSingular (finite_derived (hc := hc) hL) := by
  intro x hx hxA
  rw [singularSet_eq_of_isSubdivision hL _ (isSubdivision_derived hc) h] at hxA ⊢
  obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 hx
  obtain ⟨t, ht, hle⟩ := hC.exists_top hne
  obtain ⟨e, he, hec, hed, hte⟩ := (mem_singularSet_openFace_iff hL (hC.1 t ht) (hc t (hC.1 t ht))).1
    (hxA (c t) (Finset.mem_image_of_mem c ht))
  refine (convexHull_min ?_ (convex_convexHull ℝ _)).trans
    fun z hz ↦ mem_biUnion (x := e) ⟨he, hec, hed⟩ hz
  rw [Finset.coe_image]
  rintro _ ⟨s, hs, rfl⟩
  exact convexHull_mono (Finset.coe_subset.2 ((hle s hs).trans hte))
    (openFace_subset_convexHull s (hc s (hC.1 s hs)))

end Subdivision

section Derived

omit [DecidableEq E] in
/-- A centre map of a complex is one of its full subcomplexes. -/
theorem isCentreMap_restrict (hc : IsCentreMap K c) : IsCentreMap (restrict K A) c :=
  fun s hs ↦ hc s hs.1

omit [DecidableEq E] in
/-- A centre is in a full subcomplex exactly when its face is. -/
theorem centre_mem_iff (hc : IsCentreMap K c) (hA : fullSet K A = A) {s : Finset E}
    (hs : s ∈ K.faces) : c s ∈ A ↔ ↑s ⊆ A :=
  ⟨fun h ↦ coe_subset_of_mem_openFace hA hs (hc s hs) h, fun h ↦
    hA ▸ mem_biUnion (x := s) ⟨hs, h⟩ (openFace_subset_convexHull s (hc s hs))⟩

/-- In a derived subdivision a full subcomplex is derived. -/
theorem faces_restrict_derived (hc : IsCentreMap K c) (hA : fullSet K A = A) :
    (restrict (derived K c hc) A).faces =
      (derived (restrict K A) c (isCentreMap_restrict hc)).faces := by
  ext x
  constructor
  · rintro ⟨⟨C, hC, hne, rfl⟩, hxA⟩
    refine ⟨C, ⟨fun s hs ↦ ⟨hC.1 s hs, ?_⟩, hC.2⟩, hne, rfl⟩
    exact (centre_mem_iff hc hA (hC.1 s hs)).1 (hxA (Finset.mem_coe.2
      (Finset.mem_image_of_mem c hs)))
  · rintro ⟨C, hC, hne, rfl⟩
    refine ⟨⟨C, ⟨fun s hs ↦ (hC.1 s hs).1, hC.2⟩, hne, rfl⟩, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨s, hs, rfl⟩
    exact (centre_mem_iff hc hA (hC.1 s hs).1).2 (hC.1 s hs).2

/-- A full subcomplex stays full in a derived subdivision. -/
theorem fullSet_derived (hc : IsCentreMap K c) (hA : fullSet K A = A) :
    fullSet (derived K c hc) A = A := by
  rw [← space_restrict]
  show (⋃ s ∈ (restrict (derived K c hc) A).faces, convexHull ℝ (s : Set E)) = A
  rw [faces_restrict_derived hc hA]
  exact (isSubdivision_derived (isCentreMap_restrict hc)).space_eq.trans hA

end Derived

omit [DecidableEq E] in
/-- A finite complex inside another is, after a subdivision, a subdivided full subcomplex. -/
theorem exists_subdivision_restrict [FiniteDimensional ℝ E] (hK : K.faces.Finite)
    (hL : L.faces.Finite) (hLK : L.space ⊆ K.space) :
    ∃ K₁ : SimplicialComplex ℝ E, K₁.faces.Finite ∧ IsSubdivision K₁ K ∧
      fullSet K₁ L.space = L.space ∧ IsSubdivision (restrict K₁ L.space) L := by
  obtain ⟨K₁, hK₁, hsub, -, hfull⟩ := exists_subdivision hK ∅ hL
  have hmeet : ∀ s ∈ K₁.faces, ∀ z ∈ openFace s, z ∈ L.space →
      ∃ t ∈ L.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
    intro s hs z hz hzL
    obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.1 hzL
    have := hfull {t} (singleton_subset_iff.2 ht) s hs
      (Or.inr ⟨z, hz, mem_biUnion (mem_singleton t) hzt⟩)
    rw [biUnion_singleton] at this
    exact ⟨t, ht, this⟩
  have hin : ∀ s ∈ K₁.faces, ↑s ⊆ L.space → convexHull ℝ (s : Set E) ⊆ L.space := fun s hs hsL ↦
    hfull L.faces subset_rfl s hs (Or.inl hsL)
  have hfullSet : fullSet K₁ L.space = L.space := by
    refine Subset.antisymm (iUnion₂_subset fun s hs ↦ hin s hs.1 hs.2) fun z hz ↦ ?_
    obtain ⟨s, hs, hzs⟩ := exists_face_mem_openFace K₁ (hsub.space_eq.symm ▸ hLK hz)
    obtain ⟨t, ht, hst⟩ := hmeet s hs z hzs hz
    exact mem_biUnion (x := s)
      ⟨hs, (subset_convexHull ℝ _).trans (hst.trans (L.convexHull_subset_space ht))⟩
      (openFace_subset_convexHull s hzs)
  refine ⟨K₁, hK₁, hsub, hfullSet, hfullSet, fun s hs ↦ ?_⟩
  obtain ⟨z, hz⟩ := openFace_nonempty (K₁.nonempty_of_mem_faces hs.1)
  obtain ⟨t, ht, hst⟩ :=
    hmeet s hs.1 z hz (hin s hs.1 hs.2 (openFace_subset_convexHull s hz))
  exact ⟨t, ht, (subset_convexHull ℝ _).trans hst⟩

end Canon.GluingSpines
