/-
The links in the halves of a flat chart.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SubdivisionExtension
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.SimplexCells
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Interior

/-!
# Links in the halves at a vertex

Let an interior vertex `v` of a four-manifold have its star in two full subcomplexes which are
manifolds with boundary, their common part being a three-manifold.  At `v` their boundaries are
this common part, since a tetrahedron there has one pentachoron on each side.  So the link of a
face of the common part at `v` in either half is a cell, bounded by its link in the common part.

## Main results

* `Canon.ShadowRow.mem_boundary_restrict_iff`: the boundary of a half at the vertex.
* `Canon.ShadowRow.isPLCell_link_half`: the links.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines HandleCalculus
open StandardSimplex (verts affineIndependent_verts)

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {A : Bool → Set E} {v : E} {b : Bool}

/-- A facet of a manifold lies in at most two top simplices. -/
theorem eq_or_eq_or_eq_of_facet {m : ℕ} (hK : K.IsCombinatorialManifoldWithBoundary (m + 1))
    {u w₁ w₂ w₃ : Finset E} (hu : u ∈ K.faces) (huc : u.card = m + 1)
    (hw : ∀ w ∈ ({w₁, w₂, w₃} : Set (Finset E)), w ∈ K.faces ∧ u ⊆ w ∧ w.card = m + 2) :
    w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  classical
  obtain ⟨N, hN, f, hfm, hfi⟩ : ∃ (k : ℕ) (_ : k ≤ 1) (f : E → Fin (k + 1) → ℝ),
      MapsTo f (K.link u).space (verts k : Set (Fin (k + 1) → ℝ)) ∧
        InjOn f (K.link u).space := by
    rcases isCombinatorialSphere_or_ball_link_face hK hu (k := 0) (by omega) with h | h
    · obtain ⟨f, hf⟩ := (isCombinatorialSphere_iff (finite_link hK.1 u)).1 h
      refine ⟨1, le_rfl, f, fun x hx ↦ ?_, hf.bijOn.injOn⟩
      obtain ⟨t, ⟨hne, hts, hne'⟩, hxt⟩ := mem_space_iff.1 (hf.bijOn.mapsTo hx)
      have hlt := Finset.card_lt_card (hts.ssubset_of_ne hne')
      rw [card_verts] at hlt
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (show t.card = 1 by have := hne.card_pos; omega)
      rw [Finset.coe_singleton, convexHull_singleton] at hxt
      exact (mem_singleton_iff.1 hxt).symm ▸ hts (Finset.mem_singleton_self a)
    · obtain ⟨f, hf⟩ := (isCombinatorialBall_iff (finite_link hK.1 u)).1 h
      refine ⟨0, zero_le_one, f, fun x hx ↦ ?_, hf.bijOn.injOn⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (card_verts 0)
      have := space_faceComplex.subset (hf.bijOn.mapsTo hx)
      rw [ha, Finset.coe_singleton, convexHull_singleton] at this
      rw [ha, Finset.coe_singleton]
      exact this
  have hex : ∀ w ∈ ({w₁, w₂, w₃} : Set (Finset E)),
      ∃ a ∈ (K.link u).space, w = insert a u := fun w hwm ↦ by
    obtain ⟨hwK, huw, hwc⟩ := hw w hwm
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (w \ u).card = 1 by
      rw [Finset.card_sdiff_of_subset huw]; omega)
    have haw : a ∈ w \ u := ha ▸ Finset.mem_singleton_self a
    rw [Finset.mem_sdiff] at haw
    have hins : u ∪ {a} = w := Finset.eq_of_subset_of_card_le
      (Finset.union_subset huw (Finset.singleton_subset_iff.2 haw.1))
      (by rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 haw.2)]; simp; omega)
    have hmem : {a} ∈ (K.link u).faces :=
      ⟨K.down_closed hwK (Finset.singleton_subset_iff.2 haw.1) (Finset.singleton_nonempty a),
        Finset.disjoint_singleton_right.2 haw.2, hins.symm ▸ hwK⟩
    exact ⟨a, (K.link u).convexHull_subset_space hmem (subset_convexHull ℝ _ (by simp)),
      by rw [← hins, Finset.union_comm, ← Finset.insert_eq]⟩
  obtain ⟨a₁, ha₁, e₁⟩ := hex w₁ (.inl rfl)
  obtain ⟨a₂, ha₂, e₂⟩ := hex w₂ (.inr (.inl rfl))
  obtain ⟨a₃, ha₃, e₃⟩ := hex w₃ (.inr (.inr rfl))
  by_contra! hne
  have h12 : a₁ ≠ a₂ := fun e ↦ hne.1 (by rw [e₁, e₂, e])
  have h13 : a₁ ≠ a₃ := fun e ↦ hne.2.1 (by rw [e₁, e₃, e])
  have h23 : a₂ ≠ a₃ := fun e ↦ hne.2.2 (by rw [e₂, e₃, e])
  have hsub : ({a₁, a₂, a₃} : Finset E).image f ⊆ verts N := by
    simp only [Finset.image_insert, Finset.image_singleton, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    exact ⟨hfm ha₁, hfm ha₂, hfm ha₃⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (hfi.mono (by simp [insert_subset_iff, ha₁, ha₂, ha₃])),
    card_verts, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] at hc
  omega

variable (hK : K.IsCombinatorialManifoldWithBoundary 4) (hv : v ∉ (K.boundary 4).space)
  (hA : ∀ b, (restrict K (A b)).IsCombinatorialManifoldWithBoundary 4)
  (hH : (restrict K (A true ∩ A false)).IsCombinatorialManifoldWithBoundary 3)
  (hcov : ∀ t ∈ K.faces, v ∈ t → ↑t ⊆ A true ∨ ↑t ⊆ A false)
include hK hv hA hH hcov

/-- At the vertex the boundary of a half is the common part. -/
theorem mem_boundary_restrict_iff {t : Finset E} (ht : v ∈ t) :
    t ∈ ((restrict K (A b)).boundary 4).faces ↔ t ∈ (restrict K (A true ∩ A false)).faces := by
  have hboth : ∀ {s : Finset E} (b : Bool), ↑s ⊆ A b → ↑s ⊆ A (!b) → ↑s ⊆ A true ∩ A false :=
    fun {s} b h h' ↦ by cases b <;> exact subset_inter (by assumption) (by assumption)
  have htop : ∀ {w : Finset E}, w ∈ K.faces → ↑w ⊆ A true ∩ A false → w.card ≤ 4 := fun hw h ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 2) hH ⟨hw, h⟩
  constructor
  · rintro ⟨htC, u, huC, htu, huc, w, ⟨hw, huw, hwc⟩, huniq⟩
    have hvu := htu ht
    suffices ↑u ⊆ A true ∩ A false from
      ⟨htC.1, (Finset.coe_subset.2 htu).trans this⟩
    by_contra hn
    refine hv (mem_space_iff.2 ⟨{v}, ⟨K.down_closed huC.1 (by simpa) (Finset.singleton_nonempty v),
      u, huC.1, by simpa, huc, w, ⟨hw.1, huw, hwc⟩, fun w' ⟨hw', huw', hwc'⟩ ↦ ?_⟩,
      subset_convexHull ℝ _ (by simp)⟩)
    refine huniq w' ⟨⟨hw', ?_⟩, huw', hwc'⟩
    by_contra hb
    have : ↑w' ⊆ A (!b) := by
      rcases hcov w' hw' (huw' hvu) with h | h <;> cases b <;> first | exact h | exact absurd h hb
    exact hn (hboth b huC.2 ((Finset.coe_subset.2 huw').trans this))
  · intro htH
    obtain ⟨u, huH, htu, huc⟩ := exists_topFace (m := 2) hH htH
    have hside : ∀ b, ↑u ⊆ A b := fun b ↦ by
      cases b
      exacts [huH.2.trans inter_subset_right, huH.2.trans inter_subset_left]
    have hex : ∀ b, ∃ w ∈ K.faces, u ⊆ w ∧ w.card = 5 ∧ ↑w ⊆ A b := fun b ↦ by
      obtain ⟨w, hw, huw, hwc⟩ :=
        exists_topFace (m := 3) (hA b) (show u ∈ (restrict K (A b)).faces from ⟨huH.1, hside b⟩)
      exact ⟨w, hw.1, huw, hwc, hw.2⟩
    obtain ⟨w, hw, huw, hwc, hwA⟩ := hex b
    obtain ⟨w', hw', huw', hwc', hwA'⟩ := hex (!b)
    refine ⟨⟨htH.1, (Finset.coe_subset.2 htu).trans (hside b)⟩, u, ⟨huH.1, hside b⟩, htu, huc,
      w, ⟨⟨hw, hwA⟩, huw, hwc⟩, fun x ⟨⟨hx, hxA⟩, hux, hxc⟩ ↦ ?_⟩
    rcases eq_or_eq_or_eq_of_facet (m := 3) hK huH.1 huc (w₁ := x) (w₂ := w) (w₃ := w')
      (by rintro _ (rfl | rfl | rfl)
          exacts [⟨hx, hux, hxc⟩, ⟨hw, huw, hwc⟩, ⟨hw', huw', hwc'⟩]) with h | h | h
    · exact h
    · have := htop hx (hboth b hxA (h ▸ hwA'))
      omega
    · have := htop hw (hboth b hwA (h ▸ hwA'))
      omega

/-- The link of a face of the common part at the vertex, in either half, is a cell bounded by the
link in the common part. -/
theorem isPLCell_link_half {σ : Finset E} (hσ : σ ∈ (restrict K (A true ∩ A false)).faces)
    (hvσ : v ∈ σ) {n : ℕ} (hn : σ.card + (n + 1) = 4) :
    IsPLCell n ((restrict K (A b)).link σ).space
      ((restrict K (A true ∩ A false)).link σ).space := by
  set C := restrict K (A b)
  set H := restrict K (A true ∩ A false)
  have hσC : σ ∈ C.faces := ⟨hσ.1, hσ.2.trans (by cases b <;> simp)⟩
  have hfin := finite_link (hA b).1 σ
  have hbd := fun {t : Finset E} (ht : v ∈ t) ↦
    mem_boundary_restrict_iff (b := b) hK hv hA hH hcov ht
  -- the boundary of the link is the link in the common part
  have hlink : (C.link σ).boundary (n + 1) = H.link σ := by
    refine SimplicialComplex.ext (Set.ext fun t ↦ ?_)
    constructor
    · rintro ⟨⟨htC, hd, hu⟩, x, ⟨hxC, hdx, hxu⟩, htx, hxc, w, ⟨⟨hwC, hdw, hwu⟩, hxw, hwc⟩, huniq⟩
      have hmem : σ ∪ t ∈ (C.boundary 4).faces := by
        refine ⟨hu, σ ∪ x, hxu, Finset.union_subset_union_right htx, by
          rw [Finset.card_union_of_disjoint hdx]; omega, σ ∪ w,
          ⟨hwu, Finset.union_subset_union_right hxw, by
            rw [Finset.card_union_of_disjoint hdw]; omega⟩, fun y ⟨hy, hxy, hyc⟩ ↦ ?_⟩
        have hσy : σ ⊆ y := Finset.subset_union_left.trans hxy
        have hxy' : x ⊆ y \ σ := fun a ha ↦ Finset.mem_sdiff.2
          ⟨hxy (Finset.mem_union_right _ ha), Finset.disjoint_right.1 hdx ha⟩
        have hyl : y \ σ ∈ (C.link σ).faces := ⟨C.down_closed hy Finset.sdiff_subset
            ((C.nonempty_of_mem_faces hxC).mono hxy'), Finset.disjoint_sdiff,
          by rwa [Finset.union_sdiff_of_subset hσy]⟩
        rw [← huniq (y \ σ) ⟨hyl, hxy', by rw [Finset.card_sdiff_of_subset hσy]; omega⟩,
          Finset.union_sdiff_of_subset hσy]
      have hH' := (hbd (Finset.mem_union_left t hvσ)).1 hmem
      exact ⟨H.down_closed hH' Finset.subset_union_right (C.nonempty_of_mem_faces htC), hd, hH'⟩
    · rintro ⟨htH, hd, hu⟩
      obtain ⟨huC, x, hxC, hux, hxc, w, ⟨hw, hxw, hwc⟩, huniq⟩ :=
        (hbd (Finset.mem_union_left t hvσ)).2 hu
      have hσx : σ ⊆ x := Finset.subset_union_left.trans hux
      have hσw : σ ⊆ w := hσx.trans hxw
      have htx : t ⊆ x \ σ := fun a ha ↦ Finset.mem_sdiff.2
        ⟨hux (Finset.mem_union_right _ ha), Finset.disjoint_right.1 hd ha⟩
      have htne := H.nonempty_of_mem_faces htH
      have hmem : ∀ y ∈ C.faces, σ ⊆ y → (y \ σ).Nonempty → y \ σ ∈ (C.link σ).faces :=
        fun y hy hσy hne ↦ ⟨C.down_closed hy Finset.sdiff_subset hne, Finset.disjoint_sdiff,
          by rwa [Finset.union_sdiff_of_subset hσy]⟩
      refine ⟨⟨C.down_closed huC Finset.subset_union_right htne, hd, huC⟩, x \ σ,
        hmem x hxC hσx (htne.mono htx), htx, by rw [Finset.card_sdiff_of_subset hσx]; omega,
        w \ σ, ⟨hmem w hw hσw ((htne.mono htx).mono (Finset.sdiff_subset_sdiff hxw subset_rfl)),
          Finset.sdiff_subset_sdiff hxw subset_rfl, by rw [Finset.card_sdiff_of_subset hσw]; omega⟩,
        fun y ⟨⟨hy, hdy, hyu⟩, hxy, hyc⟩ ↦ ?_⟩
      have hxu : x ⊆ σ ∪ y := by
        rw [← Finset.union_sdiff_of_subset hσx]
        exact Finset.union_subset_union_right hxy
      rw [← huniq (σ ∪ y) ⟨hyu, hxu, by rw [Finset.card_union_of_disjoint hdy]; omega⟩,
        Finset.union_sdiff_cancel_left hdy]
  rcases isCombinatorialSphere_or_ball_link_face (hA b) hσC (k := n + 1) (n := 3) hn with h | h
  · -- a sphere has no boundary
    exfalso
    obtain ⟨f, hf⟩ := (isCombinatorialSphere_iff hfin).1 h
    obtain ⟨q, hq⟩ := exists_bijOn_sphereModel (n + 1)
    have he := space_boundary_eq_empty_of_sphere hfin (hq.comp hf)
    obtain ⟨u, hu, hσu, huc⟩ := exists_topFace (m := 2) hH hσ
    have hne : (u \ σ).Nonempty := Finset.sdiff_nonempty.2 fun h ↦ by
      have := Finset.card_le_card h; omega
    have hmem : u \ σ ∈ (H.link σ).faces := ⟨H.down_closed hu Finset.sdiff_subset hne,
      Finset.disjoint_sdiff, by rwa [Finset.union_sdiff_of_subset hσu]⟩
    obtain ⟨a, ha⟩ := hne
    rw [← hlink] at hmem
    exact eq_empty_iff_forall_notMem.1 he a
      (((C.link σ).boundary (n + 1)).convexHull_subset_space hmem (subset_convexHull ℝ _ ha))
  · rw [← hlink]
    exact isPLCell_of_isCombinatorialBall hfin h

end Canon.ShadowRow

end
