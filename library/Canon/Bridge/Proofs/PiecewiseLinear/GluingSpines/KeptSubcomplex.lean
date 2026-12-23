/-
Subdivisions that keep the faces of a full subcomplex and refine a given complex away from it.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SubdivisionExtension
import Canon.Lemmas.HandleCalculus.Collapse.Union
import Canon.Lemmas.SimplicialComplex.PLComposition

/-!
# Subdivisions that keep a full subcomplex

Let the faces of a finite complex `K` with all vertices in a set `Q` fill `Q`, let `W` be an open
set that contains `Q`, and let `R` be a finite subdivision of `K`.  Then `K` has a finite
subdivision that keeps the faces in `Q`, and each face of which lies in `W` or in a face of `R`.

First `K` is subdivided with centres near `Q`, until the faces that meet `Q` lie in `W`.  A second
subdivision makes the union of `Q` and a polyhedron `P` away from it full, such that the faces
outside both lie in `W`.  Then `P` is subdivided into faces in those of `R`, and this is extended.

## Main results

* `Canon.GluingSpines.exists_subdivision_keeping`: the subdivision.
-/

noncomputable section

open Set Geometry
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K K' L' : SimplicialComplex ℝ E} {c : Finset E → E} {Q W : Set E}

omit [DecidableEq E] in
/-- A complex has centres that lie near vertices in a set, in the faces that have such vertices. -/
theorem exists_centres_near (K : SimplicialComplex ℝ E) (Q : Set E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c, IsCentreMap K c ∧
      ∀ s : Finset E, (∃ v ∈ s, v ∈ Q) → ∃ v ∈ s, v ∈ Q ∧ dist (c s) v < δ := by
  classical
  choose c hc using fun s : Finset E ↦ show ∃ z, (s.Nonempty → z ∈ openFace s) ∧
      ((∃ v ∈ s, v ∈ Q) → ∃ v ∈ s, v ∈ Q ∧ dist z v < δ) by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨0, by simp, by simp⟩
    obtain ⟨z, w, hw, hw1, hz⟩ := openFace_nonempty hs
    by_cases h : ∃ v ∈ s, v ∈ Q
    · obtain ⟨v, hv, hvQ⟩ := h
      obtain ⟨y, ⟨a, b, ha, hb, hab, rfl⟩, hyv⟩ := Metric.mem_closure_iff.1
        (segment_subset_closure_openSegment (left_mem_segment ℝ v z)) δ hδ
      refine ⟨_, fun _ ↦ ⟨fun y ↦ a * (if y = v then 1 else 0) + b * w y, fun y hy ↦
        add_pos_of_nonneg_of_pos (mul_nonneg ha.le (by split_ifs <;> simp)) (mul_pos hb (hw y hy)),
        ?_, ?_⟩, fun _ ↦ ⟨v, hv, hvQ, dist_comm v _ ▸ hyv⟩⟩
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hv, hab]
      · simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hz, hv, ite_smul]
    · exact ⟨z, fun _ ↦ ⟨w, hw, hw1, hz⟩, fun h' ↦ absurd h' h⟩
  exact ⟨c, fun s hs ↦ (hc s).1 (K.nonempty_of_mem_faces hs), fun s ↦ (hc s).2⟩

omit [DecidableEq E] in
/-- A complex is a subdivision of itself. -/
theorem isSubdivision_self (K : SimplicialComplex ℝ E) : IsSubdivision K K :=
  ⟨rfl, fun s hs ↦ ⟨s, hs, subset_convexHull ℝ _⟩⟩

omit [DecidableEq E] in
/-- A subdivision of a subdivision is one. -/
theorem isSubdivision_trans {K'' : SimplicialComplex ℝ E} (h' : IsSubdivision K'' K')
    (h : IsSubdivision K' K) : IsSubdivision K'' K :=
  ⟨h'.space_eq.trans h.space_eq, fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := h'.exists_face s hs
    obtain ⟨u, hu, htu⟩ := h.exists_face t ht
    exact ⟨u, hu, hst.trans (convexHull_min htu (convex_convexHull ℝ _))⟩⟩

/-- A complex has a subdivision that keeps a full subcomplex and in which the faces that meet it
are small. -/
theorem exists_subdivision_near (hK : K.faces.Finite) (hQ : fullSet K Q = Q) (hW : IsOpen W)
    (hQW : Q ⊆ W) :
    ∃ K₁ : SimplicialComplex ℝ E, K₁.faces.Finite ∧ IsSubdivision K₁ K ∧
      (restrict K₁ Q).faces = (restrict K Q).faces ∧ fullSet K₁ Q = Q ∧
      ∀ x ∈ K₁.faces, (∃ v ∈ x, v ∈ Q) → convexHull ℝ (x : Set E) ⊆ W := by
  classical
  have hfin : (restrict K Q).faces.Finite := hK.subset fun s hs ↦ hs.1
  have hQc : IsCompact Q := by
    rw [← hQ]
    exact hfin.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨δ, hδ, hδW⟩ := hQc.exists_thickening_subset_open hW hQW
  obtain ⟨c, hc, hcQ⟩ := exists_centres_near K Q hδ
  obtain ⟨K₁, h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_extension_of_centres hK hc hQ hfin (isSubdivision_self _)
  refine ⟨K₁, h₁, h₂, h₃, h₄, fun x hx ⟨v, hv, hvQ⟩ ↦ ?_⟩
  obtain ⟨T, C, h, rfl⟩ := h₅ x hx
  have hvT : v ∈ T := (Finset.mem_union.1 hv).resolve_right fun hvC ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hvC
    exact h.centre_notMem hc hQ hs hvQ
  obtain ⟨hT, hTQ⟩ : T ∈ (restrict K Q).faces := h.base.resolve_right fun e ↦ by simp [e] at hvT
  obtain ⟨z, hz⟩ := openFace_nonempty ⟨v, hvT⟩
  have hTs : ∀ s ∈ C, T ⊆ s := fun s hs ↦ face_subset_of_mem hT (h.chain.1 s hs) hz
    (convexHull_min (h.base_subset s hs) (convex_convexHull ℝ _) (openFace_subset_convexHull T hz))
  -- a face in the subcomplex with a neighbourhood that contains the new face
  obtain ⟨a, ha, haQ, hTa, hCa⟩ : ∃ a ∈ K.faces, ↑a ⊆ Q ∧ T ⊆ a ∧
      ∀ s ∈ C, ∀ v ∈ s, v ∈ Q → v ∈ a := by
    rcases C.eq_empty_or_nonempty with rfl | hC
    · exact ⟨T, hT, hTQ, subset_rfl, by simp⟩
    obtain ⟨t, ht, hle⟩ := h.chain.exists_top hC
    have hTt : T ⊆ t.filter (· ∈ Q) := fun u hu ↦ Finset.mem_filter.2 ⟨hTs t ht hu, hTQ hu⟩
    exact ⟨t.filter (· ∈ Q), K.down_closed (h.chain.1 t ht) (Finset.filter_subset _ _)
      ⟨v, hTt hvT⟩, fun u hu ↦ (Finset.mem_filter.1 hu).2, hTt,
      fun s hs u hu huQ ↦ Finset.mem_filter.2 ⟨hle s hs hu, huQ⟩⟩
  have haW : Metric.thickening δ (convexHull ℝ (a : Set E)) ⊆ W :=
    (Metric.thickening_subset_of_subset δ (fun y hy ↦ hQ ▸ mem_iUnion₂.2 ⟨a, ⟨ha, haQ⟩, hy⟩)).trans
      hδW
  refine (convexHull_min (fun u hu ↦ ?_) ((convex_convexHull ℝ _).thickening δ)).trans haW
  rcases Finset.mem_union.1 hu with hu | hu
  · exact Metric.self_subset_thickening hδ _ (subset_convexHull ℝ _ (hTa hu))
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨w, hw, hwQ, hdist⟩ := hcQ s ⟨v, hTs s hs hvT, hvQ⟩
    exact Metric.mem_thickening_iff.2 ⟨w, subset_convexHull ℝ _ (hCa s hs w hw hwQ), hdist⟩

/-- An extension of a subdivision of a full subcomplex whose further faces lie in faces outside
it, each with a vertex in the open part. -/
theorem exists_extension_outside (hK : K.faces.Finite) (hQ : fullSet K Q = Q)
    (hL' : L'.faces.Finite) (hsub : IsSubdivision L' (restrict K Q)) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      (restrict K' Q).faces = L'.faces ∧ fullSet K' Q = Q ∧
      ∀ x ∈ K'.faces, x ∈ L'.faces ∨ ∃ t ∈ K.faces, ¬ ↑t ⊆ Q ∧
        ↑x ⊆ convexHull ℝ (t : Set E) ∧ ∃ v ∈ x, v ∈ openFace t := by
  obtain ⟨c, hc, -⟩ := exists_centres_near K Q one_pos
  obtain ⟨K', h₁, h₂, h₃, h₄, h₅⟩ := exists_extension_of_centres hK hc hQ hL' hsub
  refine ⟨K', h₁, h₂, h₃, h₄, fun x hx ↦ ?_⟩
  obtain ⟨T, C, h, rfl⟩ := h₅ x hx
  rcases C.eq_empty_or_nonempty with rfl | hC
  · have hne := K'.nonempty_of_mem_faces hx
    rw [Finset.image_empty, Finset.union_empty] at hne ⊢
    exact .inl (h.base.resolve_right hne.ne_empty)
  · obtain ⟨t, ht, hle⟩ := h.chain.exists_top hC
    exact .inr ⟨t, h.chain.1 t ht, h.outside t ht, h.subset_top hc ht hle, c t,
      Finset.mem_union_right _ (Finset.mem_image_of_mem c ht), hc t (h.chain.1 t ht)⟩

omit [DecidableEq E] in
/-- The faces of a subdivision that lie in a union of faces fill it. -/
theorem fullSet_subset_fullSet (hsub : IsSubdivision K' K) (A : Set E) :
    fullSet K A ⊆ fullSet K' (fullSet K A) := fun z hz ↦ by
  obtain ⟨t, ⟨ht, htA⟩, hzt⟩ := mem_iUnion₂.1 hz
  obtain ⟨x, hx, hzx⟩ := exists_face_mem_openFace K'
    (hsub.space_eq.symm ▸ K.convexHull_subset_space ht hzt : z ∈ K'.space)
  obtain ⟨u, hu, hxu⟩ := hsub.exists_openFace_subset hx
  have hut := face_subset_of_mem hu ht (hxu hzx) hzt
  exact mem_iUnion₂.2 ⟨x, ⟨hx, fun v hv ↦ mem_iUnion₂.2
    ⟨u, ⟨hu, (Finset.coe_subset.2 hut).trans htA⟩,
      convexHull_subset_of_openFace_subset hxu (subset_convexHull ℝ _ hv)⟩⟩,
    openFace_subset_convexHull x hzx⟩

/-- A complex has a subdivision that keeps a full subcomplex, and a polyhedron away from this,
such that the faces that are not in one of the two are small. -/
theorem exists_subdivision_away (hK : K.faces.Finite) (hQ : fullSet K Q = Q) (hW : IsOpen W)
    (hQW : Q ⊆ W) :
    ∃ (K₂ : SimplicialComplex ℝ E) (P : Set E), K₂.faces.Finite ∧ IsSubdivision K₂ K ∧
      (restrict K₂ Q).faces = (restrict K Q).faces ∧ Disjoint Q P ∧
      fullSet K₂ Q = Q ∧ fullSet K₂ P = P ∧
      ∀ x ∈ K₂.faces, ↑x ⊆ Q ∨ ↑x ⊆ P ∨ ¬ ↑x ⊆ Q ∪ P ∧ convexHull ℝ (x : Set E) ⊆ W := by
  obtain ⟨K₁, hfin₁, hsub₁, hres₁, hQ₁, hnear⟩ := exists_subdivision_near hK hQ hW hQW
  have hfin : (restrict K₁ Q).faces.Finite := hfin₁.subset fun s hs ↦ hs.1
  obtain ⟨K₂, hfin₂, hsub₂, hres₂, hQ₂, hfar⟩ := exists_extension_outside hfin₁ hQ₁ hfin
    (isSubdivision_self _)
  set P := fullSet K₁ Qᶜ
  -- faces of the first subdivision with a point of the open part in the polyhedron
  have hP : ∀ t ∈ K₁.faces, ∀ v ∈ openFace t, v ∈ P → ↑t ⊆ Qᶜ := fun t ht v hv hvP ↦ by
    obtain ⟨u, ⟨hu, huQ⟩, hvu⟩ := mem_iUnion₂.1 hvP
    exact (Finset.coe_subset.2 (face_subset_of_mem ht hu hv hvu)).trans huQ
  have hsubP : ∀ t ∈ K₁.faces, ↑t ⊆ Qᶜ → convexHull ℝ (t : Set E) ⊆ P := fun t ht htQ y hy ↦
    mem_iUnion₂.2 ⟨t, ⟨ht, htQ⟩, hy⟩
  have hdisj : Disjoint Q P := Set.disjoint_left.2 fun z hzQ hzP ↦ by
    obtain ⟨t, ⟨ht, -⟩, hzt⟩ := mem_iUnion₂.1 hzP
    obtain ⟨u, hu, hzu⟩ := exists_face_mem_openFace K₁ (K₁.convexHull_subset_space ht hzt)
    obtain ⟨v, hv⟩ := K₁.nonempty_of_mem_faces hu
    exact hP u hu z hzu hzP hv (coe_subset_of_mem_openFace hQ₁ hu hzu hzQ hv)
  refine ⟨K₂, P, hfin₂, isSubdivision_trans hsub₂ hsub₁, hres₂.trans hres₁, hdisj, hQ₂,
    Subset.antisymm (fun z hz ↦ ?_) (fullSet_subset_fullSet hsub₂ _), fun x hx ↦ ?_⟩
  · obtain ⟨x, ⟨hx, hxP⟩, hzx⟩ := mem_iUnion₂.1 hz
    rcases hfar x hx with h | ⟨t, ht, -, hxt, v, hv, hvt⟩
    · obtain ⟨v, hv⟩ := K₂.nonempty_of_mem_faces hx
      exact (Set.disjoint_left.1 hdisj (h.2 hv) (hxP hv)).elim
    · exact hsubP t ht (hP t ht v hvt (hxP hv)) (convexHull_min hxt (convex_convexHull ℝ _) hzx)
  · rcases hfar x hx with h | ⟨t, ht, htQ, hxt, v, hv, hvt⟩
    · exact .inl h.2
    by_cases htQ' : ↑t ⊆ Qᶜ
    · exact .inr (.inl (hxt.trans (hsubP t ht htQ')))
    refine .inr (.inr ⟨fun h ↦ ?_, (convexHull_min hxt (convex_convexHull ℝ _)).trans
      (hnear t ht ?_)⟩)
    · exact (h hv).elim (fun h ↦ htQ (coe_subset_of_mem_openFace hQ₁ ht hvt h))
        fun h ↦ htQ' (hP t ht v hvt h)
    · simpa [Set.not_subset] using htQ'

/-- A finite complex has a finite subdivision that keeps the faces in a full subcomplex, and each
face of which lies in a given neighbourhood of this or in a face of a given finite subdivision. -/
theorem exists_subdivision_keeping {R : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hR : R.faces.Finite) (hRK : IsSubdivision R K) (hQ : fullSet K Q = Q) (hW : IsOpen W)
    (hQW : Q ⊆ W) :
    ∃ S : SimplicialComplex ℝ E, S.faces.Finite ∧ IsSubdivision S K ∧
      (∀ s ∈ K.faces, (s : Set E) ⊆ Q → s ∈ S.faces) ∧
      ∀ s ∈ S.faces, convexHull ℝ (s : Set E) ⊆ W ∨
        ∃ r ∈ R.faces, (s : Set E) ⊆ convexHull ℝ (r : Set E) := by
  obtain ⟨K₂, P, hfin₂, hsub₂, hres₂, hdisj, hQ₂, hP₂, hfaces⟩ :=
    exists_subdivision_away hK hQ hW hQW
  -- the polyhedron away from the subcomplex is subdivided into faces in those of `R`
  have hfinP : (restrict K₂ P).faces.Finite := hfin₂.subset fun s hs ↦ hs.1
  obtain ⟨B, hB, hBs, hBP, hBR⟩ := (restrict K₂ P).exists_subdivision_image_subset hfinP R hR
    (fun _ ↦ AffineMap.id ℝ E) fun s hs ↦ by
      rw [AffineMap.coe_id, image_id, hRK.space_eq, ← hsub₂.space_eq]
      exact K₂.convexHull_subset_space hs.1
  obtain ⟨L, hL, hLs⟩ := HandleCalculus.exists_union (A := restrict K Q) (B := B) (C := ⊥)
    (empty_subset _) (empty_subset _) (by
      rw [hBs, space_restrict, space_restrict, hQ, hP₂, hdisj.inter_eq]
      exact empty_subset _)
  have hLfin : L.faces.Finite :=
    hL ▸ (hK.subset fun s hs ↦ hs.1 : (restrict K Q).faces.Finite).union hB
  have hQP : fullSet K₂ (Q ∪ P) = Q ∪ P := by
    refine Subset.antisymm (fun z hz ↦ ?_) (union_subset ?_ ?_)
    · obtain ⟨x, ⟨hx, hxQP⟩, hzx⟩ := mem_iUnion₂.1 hz
      rcases hfaces x hx with h | h | h
      · exact .inl (hQ₂ ▸ mem_iUnion₂.2 ⟨x, ⟨hx, h⟩, hzx⟩)
      · exact .inr (hP₂ ▸ mem_iUnion₂.2 ⟨x, ⟨hx, h⟩, hzx⟩)
      · exact absurd hxQP h.1
    · exact hQ₂.symm.subset.trans
        (biUnion_subset_biUnion_left fun s hs ↦ ⟨hs.1, hs.2.trans subset_union_left⟩)
    · exact hP₂.symm.subset.trans
        (biUnion_subset_biUnion_left fun s hs ↦ ⟨hs.1, hs.2.trans subset_union_right⟩)
  have hLsub : IsSubdivision L (restrict K₂ (Q ∪ P)) := by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [hLs, hBs, space_restrict, space_restrict, space_restrict, hQ, hP₂, hQP]
    · rw [hL, ← hres₂] at hs
      rcases hs with hs | hs
      · exact ⟨s, ⟨hs.1, hs.2.trans subset_union_left⟩, subset_convexHull ℝ _⟩
      · obtain ⟨t, ht, hst⟩ := hBP s hs
        exact ⟨t, ⟨ht.1, ht.2.trans subset_union_right⟩, (subset_convexHull ℝ _).trans hst⟩
  obtain ⟨S, hS, hsub, hres, -, hout⟩ := exists_extension_outside hfin₂ hQP hLfin hLsub
  refine ⟨S, hS, isSubdivision_trans hsub hsub₂, fun s hs hsQ ↦ ?_, fun s hs ↦ ?_⟩
  · exact (hres ▸ hL ▸ .inl ⟨hs, hsQ⟩ : s ∈ (restrict S (Q ∪ P)).faces).1
  · rcases hout s hs with h | ⟨t, ht, htQP, hst, -⟩
    · rw [hL] at h
      rcases h with h | h
      · exact .inl (((restrict K Q).convexHull_subset_space h).trans (hQ.subset.trans hQW))
      · obtain ⟨t, ht, hst⟩ := hBP s h
        obtain ⟨r, hr, hsr⟩ := hBR s h t ht hst
        exact .inr ⟨r, hr, (subset_convexHull ℝ _).trans (by simpa using hsr)⟩
    · rcases hfaces t ht with h | h | h
      · exact absurd (h.trans subset_union_left) htQP
      · exact absurd (h.trans subset_union_right) htQP
      · exact .inl ((convexHull_min hst (convex_convexHull ℝ _)).trans h.2)

end Canon.GluingSpines
