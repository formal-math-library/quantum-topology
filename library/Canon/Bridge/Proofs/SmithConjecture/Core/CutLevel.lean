/-
The cut surface pushed into the exterior, to a level of invariant values at the vertices.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.CutSurface
import Canon.Bridge.Proofs.SmithConjecture.Core.FixedCount

/-!
# The surgered surface

A piece of the cut surface is pushed off itself into the exterior of the cut: in a symmetric
subdivision in which the cut surface is full it is parallel to a piece of the level zero of the
values `-1/2` at the vertices in it and `1/2` at the others. That piece is an invariant surface,
lying in given thin bands, with the Euler characteristic of the cut surface piece; a fixed point
of the cut surface at which the axis enters the exterior gives an axis point over it.

## Main definitions

* `SmithConjecture.collarLevel`: the level over a piece of the cut surface.

## Main results

* `SmithConjecture.IsCutData.exists_symmetric_collar`: the subdivision.
* `SmithConjecture.IsCutData.collarLevel_spec`: the surface.
* `SmithConjecture.IsCutData.ncard_add_two_le`: its axis points.
-/

open Set Function Topology Geometry Filter
open scoped Classical

noncomputable section

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The level zero of the values parallel to `Z` over the piece `C`. -/
def collarLevel (L : SimplicialComplex ℝ E) (Z C : Set E) : Set E :=
  {y | y ∈ L.space ∧ vertexMap L (offPartValue Z) y = 0 ∧ towardPart L Z y ∈ C}

/-- An affine function with constant signs against `c - δ` and `c + δ` on an open face stays
within `δ` of `c` there if it does so strictly at a point of the closed face. -/
theorem abs_sub_le_of_sign {σ : Finset E} {φ : E →ᴬ[ℝ] ℝ} {c δ : ℝ}
    (h₁ : ∀ x ∈ openFace σ, ∀ y ∈ openFace σ,
      SignType.sign (φ x - (c + δ)) = SignType.sign (φ y - (c + δ)))
    (h₂ : ∀ x ∈ openFace σ, ∀ y ∈ openFace σ,
      SignType.sign (φ x - (c - δ)) = SignType.sign (φ y - (c - δ)))
    {z y : E} (hz : z ∈ convexHull ℝ (σ : Set E)) (hzc : |φ z - c| < δ)
    (hy : y ∈ openFace σ) : |φ y - c| ≤ δ := by
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hzc
  obtain ⟨w, hw, hw₁, hw₂⟩ := exists_mem_openFace_inter hz
    ((isOpen_Ioo (a := c - δ) (b := c + δ)).preimage φ.continuous)
    ⟨by linarith, by linarith⟩
  refine abs_le.2 ⟨not_lt.1 fun h ↦ ?_, not_lt.1 fun h ↦ ?_⟩
  · have := h₂ y hy w hw
    rw [sign_neg (by linarith : φ y - (c - δ) < 0),
      sign_pos (by linarith : 0 < φ w - (c - δ))] at this
    exact absurd this (by decide)
  · have := h₁ y hy w hw
    rw [sign_pos (by linarith : 0 < φ y - (c + δ)),
      sign_neg (by linarith : φ w - (c + δ) < 0)] at this
    exact absurd this (by decide)

/-- An open face with a point of the closed face is connected. -/
theorem isPreconnected_insert_openFace {σ : Finset E} {z : E}
    (hz : z ∈ convexHull ℝ (σ : Set E)) : IsPreconnected (insert z (openFace σ)) :=
  (convex_openFace σ).isPreconnected.subset_closure (subset_insert _ _) <|
    insert_subset (mem_closure_iff.2 fun V hV hzV ↦ by
      obtain ⟨w, hw, hwV⟩ := exists_mem_openFace_inter hz hV hzV
      exact ⟨w, hwV, hw⟩) subset_closure

/-- A union of cells is the union of the simplices in it. -/
theorem biUnion_cells {L : SimplicialComplex ℝ E} {A : Set E} (hA : IsCellUnion L A) :
    ⋃ s ∈ {s ∈ L.faces | convexHull ℝ (s : Set E) ⊆ A}, convexHull ℝ (s : Set E) = A := by
  refine Set.Subset.antisymm (iUnion₂_subset fun s hs ↦ hs.2) fun x hx ↦ ?_
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace L (hA.subset hx)
  exact mem_biUnion (show s ∈ _ from ⟨hs, hA.convexHull_subset s hs ⟨x, hxs, hx⟩⟩)
    (openFace_subset_convexHull s hxs)

variable [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ} {P : E → ℝ} {S : Set E} {η r t : ℝ}
  {K₂ L₂ : SimplicialComplex ℝ E} {h : E → ℝ} {j : (Fin 2 → ℝ) → E} {q : E} {η₂ r₂ : ℝ}

namespace IsCutData

variable (hC : IsCutData K g p P S η r t K₂ L₂ h j q η₂ r₂)
include hC

/-- **The collar.** A symmetric complex on the exterior in which the cut surface is full and which
has the points over it in given thin bands. -/
theorem exists_symmetric_collar {r₁ r₃ : ℝ} (hr₁ : r < r₁) (hr₁η : r₁ < η) (hr₃ : r₂ < r₃)
    (hr₃η : r₃ < η₂) :
    ∃ K₄ L₄ : SimplicialComplex ℝ E, IsPeriodicPolyhedron K₄ g p ∧ IsSubdivision K₄ K ∧
      L₄.faces ⊆ K₄.faces ∧ L₄.space = outerPart L₂ h η₂ r₂ (j '' plBall 2) ∧
      (∀ s ∈ L₄.faces, s.image g ∈ L₄.faces) ∧
      IsBoundaryPart L₄ (cutSurface K P S η t L₂ h j η₂ r₂) ∧
      ∀ y ∈ L₄.space, vertexMap L₄ (offPartValue (cutSurface K P S η t L₂ h j η₂ r₂)) y < 1 / 2 →
        (y ∈ closedBand K P η r₁ S ∧ |vertexMap K P y - t| ≤ r₁ - r) ∨
          y ∈ closedBand L₂ h η₂ r₃ (j '' plBall 2) := by
  set W := outerPart L₂ h η₂ r₂ (j '' plBall 2)
  set Z := cutSurface K P S η t L₂ h j η₂ r₂
  set δ := r₁ - r
  obtain ⟨L, hL, hsub, -, hQ, hW⟩ := hC.exists_cells
  have hZ : IsCellUnion L Z := hW.inter ((hC.isCellUnion_rim.of_isSubdivision hsub).union hQ)
  have hK := hC.surface.polyhedron.finite
  choose φ hφ using fun s : K.faces ↦ exists_affine_interpolation (K.indep s.2) P
  choose ψ hψ using fun s : L₂.faces ↦ exists_affine_interpolation (L₂.indep s.2) h
  have := hK.to_subtype
  have := hC.finite₂.to_subtype
  let c : ℝ → (E →ᴬ[ℝ] ℝ) := fun a ↦ ContinuousAffineMap.const ℝ E a
  obtain ⟨K₄, h4, hsub₄, hsign, hfull⟩ := hC.periodic.exists_invariant_subdivision
    ((((Set.range fun s ↦ φ s - c (t + δ)) ∪ (Set.range fun s ↦ φ s - c (t - δ))) ∪
      ((Set.range fun s ↦ ψ s - c (0 + r₃)) ∪ (Set.range fun s ↦ ψ s - c (0 - r₃)))).toFinite
        ).toFinset hL
  have hsd : IsSubdivision K₄ K :=
    ⟨hsub₄.space_eq.trans hC.isSubdivision.space_eq, fun s hs ↦ by
      obtain ⟨a, ha, hsa⟩ := hsub₄.exists_face s hs
      obtain ⟨b, hb, hab⟩ := hC.isSubdivision.exists_face a ha
      exact ⟨b, hb, hsa.trans (convexHull_min hab (convex_convexHull ℝ _))⟩⟩
  have hsp : K₄.space = K.space := hsd.space_eq
  have hfull' : ∀ A, IsCellUnion L A → ∀ s ∈ K₄.faces,
      ((s : Set E) ⊆ A ∨ (openFace s ∩ A).Nonempty) → convexHull ℝ (s : Set E) ⊆ A :=
    fun A hA s hs hsA ↦ by
      have := hfull {u ∈ L.faces | convexHull ℝ (u : Set E) ⊆ A} (sep_subset _ _) s hs
      rw [biUnion_cells hA] at this
      exact this hsA
  obtain ⟨L₄, hL₄, hL₄s, hL₄f⟩ := exists_subcomplex_space h4.finite (A := W)
    (fun x hx ↦ hsp.symm ▸ hC.space_subset hx.1) fun s hs hsW ↦ hfull' W hW s hs (.inr hsW)
  have hL₄K : L₄.faces ⊆ K₄.faces := fun s hs ↦ ((hL₄f s).1 hs).1
  refine ⟨K₄, L₄, h4, hsd, hL₄K, hL₄s, fun s hs ↦ (hL₄f _).2 ⟨h4.image_mem s (hL₄K hs), ?_⟩,
    ⟨hL₄, hL₄s.symm ▸ hC.exterior_manifold, hL₄s.symm ▸ hC.cutSurface_subset_plBoundary,
      hC.isCompact_cutSurface, hL₄s.symm ▸ hC.exists_isOpen_cutSurface,
      fun s hs h' ↦ hfull' Z hZ s (hL₄K hs) h'⟩, fun y hy hlt ↦ ?_⟩
  · rw [Finset.coe_image]
    exact ((g.toLinearEquiv : E →ₗ[ℝ] E).image_convexHull (s : Set E)).superset.trans
      ((image_mono ((hL₄f s).1 hs).2).trans hC.mapsTo_exterior.image_subset)
  obtain ⟨σ, hσ, hyσ⟩ := exists_face_mem_openFace L₄ hy
  obtain ⟨z, hz⟩ := (vertexMap_offPartValue_spec hσ hyσ).1.1 hlt
  obtain ⟨hzσ, hzZ⟩ := Finset.mem_filter.1 hz
  have hzh : z ∈ convexHull ℝ (σ : Set E) := subset_convexHull ℝ _ hzσ
  obtain ⟨u, hu, hσu⟩ := hsub₄.exists_openFace_subset (hL₄K hσ)
  rcases hzZ.2 with ⟨hzb, hzt⟩ | ⟨hzb, hzr⟩
  · obtain ⟨s, hs, hus⟩ := hC.isSubdivision.exists_openFace_subset hu
    have hσs : convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) :=
      convexHull_subset_of_openFace_subset (hσu.trans hus)
    have hk : ∀ w ∈ convexHull ℝ (σ : Set E), vertexMap K P w = φ ⟨s, hs⟩ w := fun w hw ↦
      vertexMap_eq_affine hs (hσs hw) (hφ ⟨s, hs⟩)
    have hle : ∀ w ∈ openFace σ, |vertexMap K P w - t| ≤ δ := fun w hw ↦ by
      rw [hk w (openFace_subset_convexHull _ hw)]
      refine abs_sub_le_of_sign (fun a ha b hb ↦ ?_) (fun a ha b hb ↦ ?_) hzh
        (by rw [← hk z hzh, hzt, sub_self, abs_zero]; linarith) hw
      · simpa [c] using hsign σ (hL₄K hσ) (φ ⟨s, hs⟩ - c (t + δ)) (by simp) a ha b hb
      · simpa [c] using hsign σ (hL₄K hσ) (φ ⟨s, hs⟩ - c (t - δ)) (by simp) a ha b hb
    have habs : ∀ w ∈ openFace σ, |vertexMap K P w| ≤ r₁ := fun w hw ↦ by
      have := (abs_sub_abs_le_abs_sub (vertexMap K P w) t).trans (hle w hw)
      rw [hC.abs_side] at this
      linarith
    refine .inl ⟨⟨?_, habs y hyσ⟩, hle y hyσ⟩
    obtain ⟨UK, hUK, hSeq⟩ := hC.surface.exists_isOpen
    refine subset_levelBand_of_isPreconnected hK hC.le_abs hC.surface.isCompact.isClosed
      ⟨UK, hUK, hSeq⟩ (isPreconnected_insert_openFace hzh) (fun w hw ↦ ?_)
      ⟨z, mem_insert _ _, hzb⟩ (mem_insert_of_mem _ hyσ)
    rcases hw with rfl | hw
    · exact ⟨hzb.1, hzb.2.1⟩
    · exact ⟨hsp ▸ openFace_subset_space (hL₄K hσ) hw, (habs w hw).trans_lt hr₁η⟩
  · have hyL : y ∈ L₂.space := (hL₄s.subset hy).1
    obtain ⟨u', hu', hyu'⟩ := exists_face_mem_openFace L₂ hyL
    obtain rfl := face_eq_of_mem_openFace hu (hC.subset hu') (hσu hyσ) hyu'
    have hk : ∀ w ∈ convexHull ℝ (σ : Set E), vertexMap L₂ h w = ψ ⟨u, hu'⟩ w := fun w hw ↦
      vertexMap_eq_affine hu' (convexHull_subset_of_openFace_subset hσu hw) (hψ ⟨u, hu'⟩)
    have hle : ∀ w ∈ openFace σ, |vertexMap L₂ h w| ≤ r₃ := fun w hw ↦ by
      rw [← sub_zero (vertexMap L₂ h w), hk w (openFace_subset_convexHull _ hw)]
      refine abs_sub_le_of_sign (fun a ha b hb ↦ ?_) (fun a ha b hb ↦ ?_) hzh
        (by rw [← hk z hzh, sub_zero]; exact hzr.trans_lt hr₃) hw
      · simpa [c] using hsign σ (hL₄K hσ) (ψ ⟨u, hu'⟩ - c (0 + r₃)) (by simp) a ha b hb
      · simpa [c] using hsign σ (hL₄K hσ) (ψ ⟨u, hu'⟩ - c (0 - r₃)) (by simp) a ha b hb
    refine .inr ⟨?_, hle y hyσ⟩
    obtain ⟨U, hU, hDeq⟩ := hC.exists_isOpen
    refine subset_levelBand_of_isPreconnected hC.finite₂ hC.le_abs₂ hC.isCompact_disc.isClosed
      ⟨U, hU, hDeq⟩ (isPreconnected_insert_openFace hzh) (fun w hw ↦ ?_)
      ⟨z, mem_insert _ _, hzb⟩ (mem_insert_of_mem _ hyσ)
    rcases hw with rfl | hw
    · exact ⟨hzb.1, hzb.2.1⟩
    · exact ⟨openFace_subset_space hu' (hσu hw), (hle w hw).trans_lt hr₃η⟩

variable {K₄ L₄ : SimplicialComplex ℝ E} (h4 : IsPeriodicPolyhedron K₄ g p)
  (hsp : K₄.space = K.space) (hLK : L₄.faces ⊆ K₄.faces)
  (hLs : L₄.space = outerPart L₂ h η₂ r₂ (j '' plBall 2))
  (hLg : ∀ s ∈ L₄.faces, s.image g ∈ L₄.faces)
  (hB : IsBoundaryPart L₄ (cutSurface K P S η t L₂ h j η₂ r₂))
include h4 hsp hLK hLs hLg hB

/-- **The surgered surface.** Over a connected, invariant, open and closed piece of the cut surface
lies a connected invariant surface of the same Euler characteristic. -/
theorem collarLevel_spec {C : Set E} (hCZ : C ⊆ cutSurface K P S η t L₂ h j η₂ r₂)
    (hCc : IsClosed C) (hCo : ∃ U, IsOpen U ∧ C = U ∩ cutSurface K P S η t L₂ h j η₂ r₂)
    (hCconn : _root_.IsConnected C) (hCg : MapsTo g C C) {χ : ℤ} (hχ : HasPLEulerChar C χ) :
    IsInvariantSurface K₄ g p (offPartValue (cutSurface K P S η t L₂ h j η₂ r₂))
        (collarLevel L₄ (cutSurface K P S η t L₂ h j η₂ r₂) C) ∧
      _root_.IsConnected (collarLevel L₄ (cutSurface K P S η t L₂ h j η₂ r₂) C) ∧
      HasPLEulerChar (collarLevel L₄ (cutSurface K P S η t L₂ h j η₂ r₂) C) χ := by
  set Z := cutSurface K P S η t L₂ h j η₂ r₂
  set S' := collarLevel L₄ Z C
  set f := offPartValue Z
  set k := vertexMap L₄ f
  have hPK : ∀ v, f v ≠ 0 := fun v ↦ by unfold f offPartValue; split_ifs <;> norm_num
  have hP : ∀ s ∈ L₄.faces, ∀ v ∈ s, (1 / 2 : ℝ) ≤ |f v| := fun s _ v _ ↦ by
    unfold f offPartValue; split_ifs <;> norm_num
  have hgZ : ∀ v, (g v ∈ Z ↔ v ∈ Z) := fun v ↦ by
    refine ⟨fun hv ↦ ?_, fun hv ↦ hC.mapsTo_cutSurface hv⟩
    obtain ⟨w, hw, hwv⟩ := (h4.image_eq_of_mapsTo hC.mapsTo_cutSurface).superset hv
    exact g.injective hwv ▸ hw
  have hfg : ∀ v, f (g v) = f v := fun v ↦ by simp [f, offPartValue, hgZ v]
  have hsub : L₄.space ⊆ K₄.space := fun x hx ↦ by
    rw [hsp]; exact hC.space_subset (hLs.subset hx).1
  have hk : ∀ y ∈ L₄.space, k y = vertexMap K₄ f y := fun y hy ↦ vertexMap_eq_of_subset hLK hy
  -- the level zero over the cut surface
  set A := {y | y ∈ L₄.space ∧ k y = 0}
  have hkc : ContinuousOn k L₄.space := (isPiecewiseAffineOn_vertexMap hB.finite f).1
  have hLc : IsCompact L₄.space :=
    hB.finite.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hAc : IsClosed A :=
    hkc.preimage_isClosed_of_isClosed hLc.isClosed (isClosed_singleton (x := (0 : ℝ)))
  have hπc : ContinuousOn (towardPart L₄ Z) A :=
    hB.continuousOn_towardPart.mono fun y hy ↦ ⟨hy.1, hy.2.trans_lt (by norm_num)⟩
  have hπ : ∀ y ∈ A, towardPart L₄ Z y ∈ Z := fun y hy ↦
    (hB.towardPart_spec hy.1 (hy.2.trans_lt (by norm_num))).1
  obtain ⟨UC, hUC, hCeq⟩ := hCo
  set A' := A ∩ towardPart L₄ Z ⁻¹' UCᶜ
  have hA' : IsClosed A' := hπc.preimage_isClosed_of_isClosed hAc hUC.isClosed_compl
  have hQ : IsClosed (closedBand K P η r S ∪ closedBand L₂ h η₂ r₂ (j '' plBall 2)) :=
    ((isCompact_closedBand hC.surface.polyhedron.finite hC.le_abs (fun _ hy ↦ hC.mem_level hy)
      hC.surface.isCompact hC.lt).union (isCompact_closedBand hC.finite₂ hC.le_abs₂
      (fun _ hy ↦ hC.mem_level₂ hy) hC.isCompact_disc hC.lt₂)).isClosed
  have hS'A : S' = A ∩ towardPart L₄ Z ⁻¹' C :=
    Set.ext fun y ↦ ⟨fun h' ↦ ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩, fun h' ↦ ⟨h'.1.1, h'.1.2, h'.2⟩⟩
  have hS'c : IsCompact S' := hLc.of_isClosed_subset
    (hS'A ▸ hπc.preimage_isClosed_of_isClosed hAc hCc) fun y hy ↦ hy.1
  -- the points of the exterior near its complement are in its boundary
  have hnQ : ∀ y ∈ A, y ∉ closedBand K P η r S ∪ closedBand L₂ h η₂ r₂ (j '' plBall 2) := by
    rintro y ⟨hy, hy0⟩ hyQ
    have hyW := hLs.subset hy
    suffices hb : y ∈ plBoundary 3 (outerPart L₂ h η₂ r₂ (j '' plBall 2)) by
      have := (hB.vertexMap_eq_iff hy).2 (hB.mem_of_lt (hLs.symm ▸ hb)
        (by show k y < _; rw [hy0]; norm_num))
      rw [show vertexMap L₄ (offPartValue Z) y = 0 from hy0] at this
      norm_num at this
    rw [hC.exterior_boundary]
    rcases hyQ with hy' | hy'
    · refine .inr ⟨?_, hyW.2⟩
      rw [hC.space_eq, hC.boundary_eq]
      exact ⟨hy'.1, hy'.2.antisymm (not_lt.1 fun h' ↦
        (hC.space_eq ▸ hyW.1 : y ∈ outerPart K P η r S).2 ⟨hy'.1, h'⟩)⟩
    · exact .inl ⟨hy'.1, hy'.2.antisymm (not_lt.1 fun h' ↦ hyW.2 ⟨hy'.1, h'⟩)⟩
  set U := ((closedBand K P η r S ∪ closedBand L₂ h η₂ r₂ (j '' plBall 2)) ∪ A')ᶜ
  have hU : IsOpen U := (hQ.union hA').isOpen_compl
  have hSU : S' = U ∩ {y | y ∈ K₄.space ∧ vertexMap K₄ f y = 0} := by
    refine Set.Subset.antisymm (fun y hy ↦ ⟨fun h' ↦ h'.elim (hnQ y ⟨hy.1, hy.2.1⟩) fun h'' ↦
      h''.2 (hCeq.subset hy.2.2).1, hsub hy.1, (hk y hy.1).symm.trans hy.2.1⟩) ?_
    rintro y ⟨hyU, hyK, hy0⟩
    rw [hsp] at hyK
    have hy₂ : y ∈ L₂.space := hC.space_eq ▸
      ⟨hyK, fun h' ↦ hyU (.inl (.inl ⟨h'.1, h'.2.le⟩))⟩
    have hyL : y ∈ L₄.space := hLs.symm ▸ ⟨hy₂, fun h' ↦ hyU (.inl (.inr ⟨h'.1, h'.2.le⟩))⟩
    have hyA : y ∈ A := ⟨hyL, (hk y hyL).trans hy0⟩
    exact ⟨hyL, hyA.2, hCeq.superset
      ⟨by_contra fun h' ↦ hyU (.inr ⟨hyA, h'⟩), hπ y hyA⟩⟩
  have hgL : MapsTo g L₄.space L₄.space := hLs.symm ▸ hC.mapsTo_exterior
  refine ⟨⟨h4, fun v _ ↦ hfg v, fun s _ v _ ↦ hPK v, ⟨U, hU, hSU⟩, hS'c,
    h4.image_eq_of_mapsTo fun y hy ↦ ⟨hgL hy.1, ?_, ?_⟩⟩,
    hB.isConnected_level hCZ hCc ⟨UC, hUC, hCeq⟩ hCconn, ?_⟩
  · exact (vertexMap_symm_eq hLg hy.1 fun v _ ↦ hfg v).trans hy.2.1
  · rw [towardPart_symm hLg (fun v _ ↦ hgZ v) hy.1]
    exact hCg hy.2.2
  · have h0 : |(0 : ℝ)| < 1 / 2 := by norm_num
    have hS0 : ∀ y ∈ S', y ∈ L₄.space ∧ vertexMap L₄ f y = 0 := fun y hy ↦ ⟨hy.1, hy.2.1⟩
    have hSo : ∃ U, IsOpen U ∧ S' = U ∩ {y | y ∈ L₄.space ∧ vertexMap L₄ f y = 0} := by
      refine ⟨U, hU, Set.Subset.antisymm (fun y hy ↦ ⟨(hSU.subset hy).1, hy.1, hy.2.1⟩) ?_⟩
      rintro y ⟨hyU, hy, hy0⟩
      exact hSU.superset ⟨hyU, hsub hy, (hk y hy).symm.trans hy0⟩
    have h1 := (hasPLEulerChar_level hB.finite hP hS0 hS'c hSo h0).1
    rw [bandLevel_eq_image hP hS0 h0, (image_congr fun y hy ↦
      (by rw [← (hS0 y hy).2]; exact levelFlow_self : levelFlow L₄ f y 0 = y)).trans
        (image_id' S')] at h1
    convert h1 using 1
    exact (hB.crossingSum_eq hCZ hCc ⟨UC, hUC, hCeq⟩ hχ).symm

omit hC hsp hLg [FiniteDimensional ℝ E] in
/-- A fixed point of the cut surface at which fixed points of the exterior arrive has an axis
point of the level over it. -/
theorem exists_axis_over {C : Set E} {z : E} (hzC : z ∈ C)
    (hzZ : z ∈ cutSurface K P S η t L₂ h j η₂ r₂)
    (hcl : z ∈ closure {y | y ∈ outerPart L₂ h η₂ r₂ (j '' plBall 2) ∧
      y ∉ cutSurface K P S η t L₂ h j η₂ r₂ ∧ g y = y}) :
    ∃ y ∈ axis (collarLevel L₄ (cutSurface K P S η t L₂ h j η₂ r₂) C) g,
      towardPart L₄ (cutSurface K P S η t L₂ h j η₂ r₂) y = z := by
  set Z := cutSurface K P S η t L₂ h j η₂ r₂
  set F := {s ∈ L₄.faces | (∀ v ∈ s, g v = v) ∧ ¬convexHull ℝ (s : Set E) ⊆ Z}
  have hF : IsClosed (⋃ s ∈ F, convexHull ℝ (s : Set E)) :=
    (hB.finite.subset (sep_subset _ _)).isClosed_biUnion fun s _ ↦
      s.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨s, ⟨hs, hfix, hnZ⟩, hzs⟩ : ∃ s ∈ F, z ∈ convexHull ℝ (s : Set E) := by
    suffices hsub : {y | y ∈ outerPart L₂ h η₂ r₂ (j '' plBall 2) ∧ y ∉ Z ∧ g y = y} ⊆
        ⋃ s ∈ F, convexHull ℝ (s : Set E) by
      simpa using closure_minimal hsub hF hcl
    rintro y ⟨hyW, hyZ, hgy⟩
    obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace L₄ (hLs.symm ▸ hyW)
    exact mem_biUnion (show s ∈ F from ⟨hs, (h4.apply_eq_iff (hLK hs) hys).1 hgy,
      fun h' ↦ hyZ (h' (openFace_subset_convexHull s hys))⟩) (openFace_subset_convexHull s hys)
  obtain ⟨u, hu, hzu⟩ := exists_face_mem_openFace L₄ (hB.subset hzZ).1
  have huZ : ∀ v ∈ u, v ∈ Z := fun v hv ↦
    hB.full u hu (.inr ⟨z, hzu, hzZ⟩) (subset_convexHull ℝ _ hv)
  obtain ⟨v, hvs, hvZ⟩ : ∃ v ∈ s, v ∉ Z := by
    by_contra! h'
    exact hnZ (hB.full s hs (.inl h'))
  have hus : u ⊆ s := face_subset_of_mem hu hs hzu hzs
  have h2 := h4.card_fixed s (hLK hs) hfix
  have hue : u ⊆ s.erase v := fun a ha ↦
    Finset.mem_erase.2 ⟨fun e ↦ hvZ (e ▸ huZ a ha), hus ha⟩
  obtain ⟨a, rfl⟩ : ∃ a, u = {a} := by
    refine Finset.card_eq_one.1 (le_antisymm ?_ (L₄.nonempty_of_mem_faces hu).card_pos)
    have := Finset.card_le_card hue
    rw [Finset.card_erase_of_mem hvs] at this
    omega
  rw [openFace_singleton] at hzu
  obtain rfl := (hzu : z = a)
  have hne : z ≠ v := fun e ↦ hvZ (e ▸ hzZ)
  obtain rfl : s = {z, v} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.2 ⟨hus (Finset.mem_singleton_self z),
      Finset.singleton_subset_iff.2 hvs⟩) (by rw [Finset.card_pair hne]; omega)).symm
  set y := ∑ a ∈ ({z, v} : Finset E), (1 / 2 : ℝ) • a
  have hw : ∀ a ∈ ({z, v} : Finset E), (0 : ℝ) < 1 / 2 := fun _ _ ↦ by norm_num
  have hw₁ : ∑ _a ∈ ({z, v} : Finset E), (1 / 2 : ℝ) = 1 := by
    rw [Finset.sum_pair hne]; norm_num
  have hys : y ∈ openFace ({z, v} : Finset E) := ⟨fun _ ↦ 1 / 2, hw, hw₁, rfl⟩
  have hπy : towardPart L₄ Z y = z := by
    have hfil : ({z, v} : Finset E).filter (· ∈ Z) = {z} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨ha, haZ⟩ ↦ ha.resolve_right fun e ↦ hvZ (e ▸ haZ),
        fun e ↦ ⟨.inl e, e ▸ hzZ⟩⟩
    have := (vertexMap_offPartValue_spec (B := Z) hs hys).2.2.2 (hfil ▸ Finset.singleton_nonempty z)
    rwa [hfil, openFace_singleton] at this
  refine ⟨y, ⟨⟨openFace_subset_space hs hys, ?_, by rw [hπy]; exact hzC⟩,
    (h4.apply_eq_iff (hLK hs) hys).2 hfix⟩, hπy⟩
  rw [vertexMap_eq_sum hs (openFace_subset_convexHull _ hys), Finset.sum_pair hne,
    bary_eq_of_pos hs hw hw₁, bary_eq_of_pos hs hw hw₁]
  simp [offPartValue, hzZ, hvZ]

omit h4 hsp hLK hLs hLg hB

/-- The fixed points of the caps are reached by fixed points of the exterior. -/
theorem cap_mem_closure {s : ℝ} (hs : s = r₂ ∨ s = -r₂) :
    levelFlow L₂ h q s ∈ closure {y | y ∈ outerPart L₂ h η₂ r₂ (j '' plBall 2) ∧
      y ∉ cutSurface K P S η t L₂ h j η₂ r₂ ∧ g y = y} := by
  have hS : ∀ y ∈ j '' plBall 2, y ∈ L₂.space ∧ vertexMap L₂ h y = 0 :=
    fun _ hy ↦ hC.mem_level₂ hy
  have hs2 : |s| = r₂ := abs_rimLevel hC.pos₂ hs
  have hc : Continuous fun ε : ℝ ↦ levelFlow L₂ h q (s * (1 + ε)) := by
    unfold levelFlow; fun_prop
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (f := fun ε ↦ levelFlow L₂ h q (s * (1 + ε)))
    (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η₂ / r₂ - 1 by
    rw [sub_pos, one_lt_div hC.pos₂]; exact hC.lt₂)] with ε hε
  have hlt : |s * (1 + ε)| < η₂ := by
    rw [abs_mul, hs2, abs_of_pos (by linarith [hε.1] : (0 : ℝ) < 1 + ε), mul_comm,
      ← lt_div_iff₀ hC.pos₂]
    linarith [hε.2]
  have hgt : r₂ < |s * (1 + ε)| := by
    rw [abs_mul, hs2, abs_of_pos (by linarith [hε.1] : (0 : ℝ) < 1 + ε)]
    nlinarith [hε.1, hC.pos₂]
  obtain ⟨hband, hlev, -⟩ := levelFlow_spec_level hC.le_abs₂ hS hlt hC.centre_spec.1
  have hgy := hC.apply_levelFlow_centre hlt
  refine ⟨⟨hband.1, fun h' ↦ ?_⟩, fun h' ↦ h'.2.elim
    (fun hr' ↦ hC.not_mem_band_of_apply_eq hr' hgy hband) fun hQ ↦ ?_, hgy⟩
  · have := h'.2
    rw [hlev] at this
    exact this.not_gt hgt
  · have := hQ.2
    rw [hlev] at this
    exact this.not_gt hgt

/-- The axis points of the surface slid to the rim are in the cut surface and are reached by fixed
points of the exterior. -/
theorem rim_mem_closure {a : E} (ha : a ∈ axis S g) :
    levelFlow K P a t ∈ cutSurface K P S η t L₂ h j η₂ r₂ ∧
      levelFlow K P a t ∈ closure {y | y ∈ outerPart L₂ h η₂ r₂ (j '' plBall 2) ∧
        y ∉ cutSurface K P S η t L₂ h j η₂ r₂ ∧ g y = y} := by
  have hS : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0 := fun _ hy ↦ hC.mem_level hy
  have hga : ∀ {s : ℝ}, |s| < η → g (levelFlow K P a s) = levelFlow K P a s := fun hs ↦
    (hC.surface.polyhedron.apply_levelFlow_eq_iff subset_rfl hC.le_abs (hS a ha.1).1
      (by rw [(hS a ha.1).2, abs_zero]; exact hC.eta_pos) hs).2 ha.2
  obtain ⟨hb, hl, -⟩ := levelFlow_spec_level hC.le_abs hS hC.abs_side_lt ha.1
  have hrim : levelFlow K P a t ∈ bandRim K P η t S := ⟨hb, hl⟩
  have hnb := hC.not_mem_band_of_apply_eq hrim (hga hC.abs_side_lt)
  have hL₂ : levelFlow K P a t ∈ L₂.space := hC.space_eq ▸
    ⟨hb.1, fun h' ↦ h'.2.ne (by rw [hl]; exact hC.abs_side)⟩
  refine ⟨⟨⟨hL₂, fun h' ↦ hnb h'.1⟩, .inl hrim⟩, ?_⟩
  have hc : Continuous fun ε : ℝ ↦ levelFlow K P a (t * (1 + ε)) := by
    unfold levelFlow; fun_prop
  have hQ : IsClosed (closedBand L₂ h η₂ r₂ (j '' plBall 2)) :=
    (isCompact_closedBand hC.finite₂ hC.le_abs₂ (fun _ hy ↦ hC.mem_level₂ hy)
      hC.isCompact_disc hC.lt₂).isClosed
  have hQ0 : levelFlow K P a t ∉ closedBand L₂ h η₂ r₂ (j '' plBall 2) := fun h' ↦ hnb h'.1
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (f := fun ε ↦ levelFlow K P a (t * (1 + ε)))
    (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η / r - 1 by
      rw [sub_pos, one_lt_div hC.pos]; exact hC.lt),
    nhdsWithin_le_nhds (hc.tendsto 0 (hQ.isOpen_compl.mem_nhds (by simpa using hQ0)))]
    with ε hε hεQ
  have h1 : (0 : ℝ) < 1 + ε := by linarith [hε.1]
  have hlt : |t * (1 + ε)| < η := by
    rw [abs_mul, hC.abs_side, abs_of_pos h1, mul_comm, ← lt_div_iff₀ hC.pos]
    linarith [hε.2]
  have hgt : r < |t * (1 + ε)| := by
    rw [abs_mul, hC.abs_side, abs_of_pos h1]
    nlinarith [hε.1, hC.pos]
  obtain ⟨hband, hlev, -⟩ := levelFlow_spec_level hC.le_abs hS hlt ha.1
  have hL : levelFlow K P a (t * (1 + ε)) ∈ L₂.space := hC.space_eq ▸
    ⟨hband.1, fun h' ↦ h'.2.not_gt (by rw [hlev]; exact hgt)⟩
  refine ⟨⟨hL, fun h' ↦ hεQ ⟨h'.1, h'.2.le⟩⟩, fun h' ↦ h'.2.elim (fun hr' ↦ ?_) hεQ, hga hlt⟩
  have := hgt
  rw [← hlev, show vertexMap K P (levelFlow K P a (t * (1 + ε))) = t from hr'.2, hC.abs_side]
    at this
  exact this.false

include h4 hsp hLK hLs hLg hB

omit hsp hLg in
/-- **The axis points of the surgered surface**: one over each cap centre, and, on a connected cut
surface, one over each axis point of the old surface, too. -/
theorem ncard_add_two_le
    (hfin : (axis (collarLevel L₄ (cutSurface K P S η t L₂ h j η₂ r₂)
      (cutSurface K P S η t L₂ h j η₂ r₂)) g).Finite) :
    (axis S g).ncard + 2 ≤ (axis (collarLevel L₄ (cutSurface K P S η t L₂ h j η₂ r₂)
      (cutSurface K P S η t L₂ h j η₂ r₂)) g).ncard := by
  set Z := cutSurface K P S η t L₂ h j η₂ r₂
  have hS : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0 := fun _ hy ↦ hC.mem_level hy
  have hS₂ : ∀ y ∈ j '' plBall 2, y ∈ L₂.space ∧ vertexMap L₂ h y = 0 :=
    fun _ hy ↦ hC.mem_level₂ hy
  have hr : |r₂| < η₂ := by rw [abs_of_pos hC.pos₂]; exact hC.lt₂
  have hnr : |(-r₂)| < η₂ := by rwa [abs_neg]
  have hq := fun {s : ℝ} (hs : |s| < η₂) ↦ levelFlow_spec_level hC.le_abs₂ hS₂ hs hC.centre_spec.1
  set F := (fun a ↦ levelFlow K P a t) '' axis S g
  set G : Set E := {levelFlow L₂ h q r₂, levelFlow L₂ h q (-r₂)}
  have hsub : F ∪ G ⊆ towardPart L₄ Z '' axis (collarLevel L₄ Z Z) g := by
    have hcap : ∀ s, s = r₂ ∨ s = -r₂ → levelFlow L₂ h q s ∈ Z := fun s hs ↦
      hC.cap_subset hs ⟨(hq (abs_rimLevel hC.pos₂ hs ▸ hC.lt₂)).1,
        (hq (abs_rimLevel hC.pos₂ hs ▸ hC.lt₂)).2.1⟩
    rintro z (⟨a, ha, rfl⟩ | rfl | rfl)
    · exact exists_axis_over h4 hLK hLs hB (hC.rim_mem_closure ha).1 (hC.rim_mem_closure ha).1
        (hC.rim_mem_closure ha).2
    · exact exists_axis_over h4 hLK hLs hB (hcap _ (.inl rfl)) (hcap _ (.inl rfl))
        (hC.cap_mem_closure (.inl rfl))
    · exact exists_axis_over h4 hLK hLs hB (hcap _ (.inr rfl)) (hcap _ (.inr rfl))
        (hC.cap_mem_closure (.inr rfl))
  have hG : G.ncard = 2 := ncard_pair fun e ↦ by
    have := congrArg (vertexMap L₂ h) e
    rw [(hq hr).2.1, (hq hnr).2.1] at this
    linarith [hC.pos₂]
  have hF : F.ncard = (axis S g).ncard := InjOn.ncard_image fun a ha b hb e ↦ by
    rw [← (levelFlow_spec_level hC.le_abs hS hC.abs_side_lt ha.1).2.2,
      ← (levelFlow_spec_level hC.le_abs hS hC.abs_side_lt hb.1).2.2]
    exact congrArg (levelFlow K P · 0) e
  have hd : Disjoint F G := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hG'
    obtain ⟨hb, hl, -⟩ := levelFlow_spec_level hC.le_abs hS hC.abs_side_lt ha.1
    refine hC.not_mem_band_of_apply_eq ⟨hb, hl⟩ ?_ ?_
    · exact (hC.surface.polyhedron.apply_levelFlow_eq_iff subset_rfl hC.le_abs (hS a ha.1).1
        (by rw [(hS a ha.1).2, abs_zero]; exact hC.eta_pos) hC.abs_side_lt).2 ha.2
    · rcases hG' with e | e
      exacts [(show _ = levelFlow K P a t from e.symm) ▸ (hq hr).1,
        (show _ = levelFlow K P a t from e.symm) ▸ (hq hnr).1]
  calc (axis S g).ncard + 2 = (F ∪ G).ncard := by
        rw [ncard_union_eq hd (hC.surface.finite_axis.image _) (Set.toFinite G), hF, hG]
    _ ≤ (towardPart L₄ Z '' axis (collarLevel L₄ Z Z) g).ncard :=
        ncard_le_ncard hsub (hfin.image _)
    _ ≤ _ := ncard_image_le hfin

end IsCutData

end SmithConjecture
