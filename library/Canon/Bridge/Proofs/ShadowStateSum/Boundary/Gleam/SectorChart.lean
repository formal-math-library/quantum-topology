/-
The sheet chart of a corner of a region.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SectorFrame
import Canon.Lemmas.HandleCalculus.LineField.PositiveReparam
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CutSurface
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SheetChart
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SideTurn

/-!
# The chart of a corner

The coordinates of a frame at a vertex, divided by the scale of the models, make a side patch on
the open star of the vertex.  For the frame of a corner of a region it is a sheet chart of the
region cut open on the open star of the copy of the corner, where its coordinates are those of the
frame times the scale.

## Main definitions

* `Canon.ShadowRow.frameCube`: the cube of a frame.
* `Canon.ShadowRow.starOpen`: the open star of a point as the complement of closed faces.

## Main results

* `Canon.ShadowRow.IsSetting.isSidePatch_frameCube`: the patch.
* `Canon.ShadowRow.IsSetting.isSheetChart_corner`: the chart.
-/

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open Filter HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*}

/-- The chart `G` in the linear coordinates `A` times the scale of the models. -/
def frameCube (G : (Fin 4 → ℝ) → E) (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (q : Fin 4 → ℝ) : E :=
  G (Function.invFun A (modelScale⁻¹ • q))

/-- The scale of the models is positive. -/
theorem modelScale_pos : 0 < modelScale :=
  one_pos.trans_le one_le_modelScale

/-- The side function is homogeneous. -/
theorem sideFun_real_smul (κ : Fin 3) {c : ℝ} (hc : 0 ≤ c) (u : ℂ) :
    sideFun κ (c • u) = c * sideFun κ u := by
  fin_cases κ <;> simp [sideFun, mul_min_of_nonneg _ _ hc, mul_left_comm c]

/-- The side coordinates are homogeneous. -/
theorem sideCoord_real_smul (κ : Fin 3) (σ : ℝ) {c : ℝ} (hc : 0 ≤ c) (q : Fin 4 → ℝ) :
    sideCoord κ σ (c • q) = c * sideCoord κ σ q := by
  have h : LineField.planeCoord (c • q) = c • LineField.planeCoord q := by
    apply Complex.ext <;> simp [LineField.planeCoord]
  apply Complex.ext <;>
    simp [sideCoord, h, sideFun_real_smul κ hc, -Complex.real_smul]
  ring

/-- The plane point of a multiple. -/
theorem planeCoord_real_smul (c : ℝ) (q : Fin 4 → ℝ) :
    LineField.planeCoord (c • q) = c • LineField.planeCoord q := by
  apply Complex.ext <;> simp [LineField.planeCoord]

/-- A multiple of a point of the closed sheet is in it. -/
theorem inSheet_real_smul {κ : Fin 3} {c : ℝ} (hc : 0 ≤ c) {q : Fin 4 → ℝ} (h : InSheet κ q) :
    InSheet κ (c • q) :=
  ⟨by simp [h.1], by simp [h.2.1],
    by rw [planeCoord_real_smul, sideFun_real_smul κ hc, h.2.2, mul_zero]⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points outside the closed faces of `K` that avoid `v`. -/
def starOpen (K : SimplicialComplex ℝ E) (v : E) : Set E :=
  (⋃ s ∈ {s | s ∈ K.faces ∧ v ∉ s}, convexHull ℝ (s : Set E))ᶜ

variable {K : SimplicialComplex ℝ E} {v x : E}

/-- It is open. -/
theorem isOpen_starOpen (hK : K.faces.Finite) : IsOpen (starOpen K v) :=
  ((hK.subset fun _ hs => hs.1).isClosed_biUnion fun s _ =>
    (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed).isOpen_compl

/-- The faces at a point of the star have the vertex. -/
theorem mem_of_mem_starOpen {s : Finset E} (hx : x ∈ starOpen K v) (hs : s ∈ K.faces)
    (hxs : x ∈ convexHull ℝ (s : Set E)) : v ∈ s := by
  by_contra hv
  exact hx (mem_biUnion (x := s) ⟨hs, hv⟩ hxs)

/-- An open face with the vertex is in the star. -/
theorem openFace_subset_starOpen {s : Finset E} (hs : s ∈ K.faces) (hv : v ∈ s) :
    openFace s ⊆ starOpen K v := by
  intro x hx hm
  obtain ⟨r, ⟨hr, hvr⟩, hxr⟩ := mem_iUnion₂.1 hm
  exact hvr (face_subset_of_mem hs hr hx hxr hv)

variable [DecidableEq E] {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ}

/-- The shadow lies in the manifold. -/
theorem IsSetting.subset_space (h : IsSetting oW X T K g) : X ⊆ W.space := by
  intro x hx
  rw [← h.fullSet_eq] at hx
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  exact h.isSubdivision.space_eq ▸ K.convexHull_subset_space hs.1 hxs

/-- In the star of a vertex the coordinates of a frame, times the scale, are small. -/
theorem IsSetting.frameCube_spec (h : IsSetting oW X T K g) (hv : v ∈ X)
    (hA : IsSheetFrame X (g v) κ A) (hx : x ∈ starOpen K v ∩ W.space) :
    modelScale • cornerCoord A (g v) x ∈ closedBall (0 : Fin 4 → ℝ) (1 / 4) ∧
      frameCube (g v) A (modelScale • cornerCoord A (g v) x) = x ∧ x ∈ g v '' Icc (-1) 1 := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (h.isSubdivision.space_eq.symm ▸ hx.2)
  have hvs := mem_of_mem_starOpen hx.1 hs hxs
  obtain ⟨p, hp, rfl⟩ := h.small v hv s hs (subset_convexHull ℝ _ hvs) hxs
  have hpc : p ∈ Icc (-1 : Fin 4 → ℝ) 1 := closedBall_zero_one_eq ▸
    closedBall_subset_closedBall (starRadius_le.trans (by norm_num)) hp
  have hc : cornerCoord A (g v) (g v p) = A p := by
    rw [cornerCoord, LineField.cubeCoord, (h.isPositiveCube v hv).1.1.leftInvOn_invFunOn hpc]
  have hM := modelScale_pos
  rw [hc]
  refine ⟨mem_closedBall_zero_iff.2 ?_, ?_, mem_image_of_mem _ hpc⟩
  · rw [norm_smul, Real.norm_of_nonneg hM.le]
    calc modelScale * ‖A p‖ ≤ modelScale * (modelScale * ‖p‖) :=
          mul_le_mul_of_nonneg_left (hA.scale p).1 hM.le
      _ ≤ modelScale * (modelScale * starRadius) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hp) hM.le) hM.le
      _ = 1 / 4 := by rw [starRadius]; field_simp
  · rw [frameCube, smul_smul, inv_mul_cancel₀ hM.ne', one_smul,
      Function.leftInverse_invFun hA.injective p]

/-- The cube of a frame is a side patch on the star of its vertex. -/
theorem IsSetting.isSidePatch_frameCube (h : IsSetting oW X T K g) (hv : v ∈ X)
    (hA : IsSheetFrame X (g v) κ A) :
    IsSidePatch oW X (frameCube (g v) A) κ (starOpen K v) := by
  set e := LinearMap.equivOfDetNeZero A hA.det_pos.ne'
  have hM := modelScale_pos
  let L : (Fin 4 → ℝ) →ᵃ[ℝ] Fin 4 → ℝ := (modelScale⁻¹ • e.symm.toLinearMap).toAffineMap
  have hL : frameCube (g v) A = g v ∘ L := funext fun q => by
    refine congrArg (g v) (hA.injective ?_)
    rw [show L q = e.symm (modelScale⁻¹ • q) by simp [L],
      Function.invFun_eq (f := A) ⟨_, e.apply_symm_apply (modelScale⁻¹ • q)⟩]
    exact (e.apply_symm_apply _).symm
  have hmaps : MapsTo L (Icc (-1) 1) (Icc (-1) 1) := fun q hq => by
    rw [← closedBall_zero_one_eq, mem_closedBall_zero_iff] at hq ⊢
    have hq' := (hA.scale (L q)).2
    rw [show A (L q) = modelScale⁻¹ • q by
      rw [show L q = e.symm (modelScale⁻¹ • q) by simp [L]]; exact e.apply_symm_apply _,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM.le), ← mul_assoc,
      mul_inv_cancel₀ hM.ne', one_mul] at hq'
    exact hq'.trans hq
  have hdet : 0 < LinearMap.det L.linear := by
    rw [show L.linear = modelScale⁻¹ • e.symm.toLinearMap from rfl, LinearMap.det_smul]
    refine mul_pos (pow_pos (inv_pos.2 hM) _) ?_
    have h1 : LinearMap.det e.symm.toLinearMap * LinearMap.det A = 1 := by
      rw [← LinearMap.det_comp]
      convert LinearMap.det_id
      ext q
      exact congrFun (e.symm_apply_apply _) _
    nlinarith [hA.det_pos]
  refine ⟨hL ▸ isPositiveCube_comp_affine (h.isPositiveCube v hv) hmaps hdet, h.subset_space,
    hL ▸ (image_comp _ _ _).trans_subset ((image_mono hmaps.image_subset).trans
      (h.image_subset v hv)), isOpen_starOpen h.isManifold.1, fun x hx => ?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2, -⟩ := h.frameCube_spec hv hA hx
    exact ⟨_, h1, h2⟩
  · rw [hL, Function.comp_apply, hA.mem_iff _ (hmaps hq),
      show A (L q) = modelScale⁻¹ • q by
        rw [show L q = e.symm (modelScale⁻¹ • q) by simp [L]]; exact e.apply_symm_apply _,
      InModel, show spacePart (modelScale⁻¹ • q) = modelScale⁻¹ • spacePart q by
        ext i; fin_cases i <;> simp [spacePart],
      smul_mem_sideModel_iff (inv_pos.2 hM)]
    simp [hM.ne']

/-- In the star the coordinates in the cube are those in the frame times the scale. -/
theorem IsSetting.cubeCoord_frameCube (h : IsSetting oW X T K g) (hv : v ∈ X)
    (hA : IsSheetFrame X (g v) κ A) (hx : x ∈ starOpen K v ∩ W.space) :
    LineField.cubeCoord (frameCube (g v) A) x = modelScale • cornerCoord A (g v) x := by
  obtain ⟨h1, h2, -⟩ := h.frameCube_spec hv hA hx
  conv_lhs => rw [← h2]
  exact (h.isSidePatch_frameCube hv hA).coord_apply
    (closedBall_zero_one_eq ▸ closedBall_subset_closedBall (by norm_num) h1)

/-- The side values in the cube are those in the frame times the scale. -/
theorem IsSetting.sideValue_frameCube (h : IsSetting oW X T K g) (hv : v ∈ X)
    (hA : IsSheetFrame X (g v) κ A) (hx : x ∈ starOpen K v ∩ W.space) (σ : ℝ) :
    sideValue (frameCube (g v) A) κ σ x = modelScale * sideCoord κ σ (cornerCoord A (g v) x) := by
  rw [sideValue, h.cubeCoord_frameCube hv hA hx, sideCoord_real_smul κ σ modelScale_pos.le]

variable [FiniteDimensional ℝ E] {hS : IsSpineComplex (restrict K X)} {t₀ t : Finset E}
  {ε : (restrict K X).RegionOrientation}

omit [FiniteDimensional ℝ E] in
/-- A point inside the copy of a face goes inside the face. -/
theorem sheetProj_mem_openFace (ht : t ∈ sheet hS t₀) {u : Finset E} (hu : u ⊆ t)
    {y : SheetSpace hS t₀} (hy : y ∈ openFace (u.image (cornerLift hS t₀ t))) :
    sheetProj hS t₀ y ∈ openFace u := by
  obtain ⟨c, hc, hc1, rfl⟩ := hy
  have hinj : InjOn (cornerLift hS t₀ t) u := (injOn_cornerLift ht).mono hu
  refine ⟨fun a => c (cornerLift hS t₀ t a), fun a ha => hc _ (Finset.mem_image_of_mem _ ha),
    by rwa [Finset.sum_image hinj] at hc1, ?_⟩
  rw [Finset.sum_image hinj, map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul, sheetProj_cornerLift ht (hu ha)]

omit [FiniteDimensional ℝ E] in
/-- At a point of the open star of the copy of a corner: a triangle on the arc with the carrier
among its copies. -/
theorem exists_of_mem_starOpen {y : SheetSpace hS t₀} (ht : t ∈ sheet hS t₀) (hvt : v ∈ t)
    (hy : y ∈ starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t v))
    (hyC : y ∈ (sheetSurface hS t₀).space) :
    ∃ t' ∈ sheet hS t₀, ∃ u ⊆ t', v ∈ u ∧ v ∈ t' ∧
      ArcLinked (linkEdges hS.finite v) (t.erase v) (t'.erase v) ∧
      cornerLift hS t₀ t v ∈ u.image (cornerLift hS t₀ t') ∧
      y ∈ openFace (u.image (cornerLift hS t₀ t')) ∧
      u.image (cornerLift hS t₀ t') ∈ (sheetSurface hS t₀).faces ∧
      sheetProj hS t₀ y ∈ openFace u := by
  obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace _ hyC
  have hw := mem_of_mem_starOpen hy hs (openFace_subset_convexHull s hys)
  obtain ⟨t', ht', u, hu, hvu, harc, rfl⟩ := exists_of_mem_face hs ht hvt hw
  exact ⟨t', ht', u, hu, hvu, hu hvu, harc, hw, hys, hs, sheetProj_mem_openFace ht' hu hys⟩

/-- **The chart of a corner.** -/
theorem IsSetting.isSheetChart_corner (h : IsSetting oW X T K g)
    (hA : IsSheetFrame X (g v) κ A) (hF : IsSectorFrame hS ε (g v) κ A v t)
    (hpos : ∀ t' ∈ (restrict K X).faces, t'.card = 3 → ∃ p, (restrict K X).IsOrderedFace p ∧
      Finset.univ.image p = t' ∧ ε.toFun p = 1)
    (ht : t ∈ sheet hS t₀) (hvt : v ∈ t) :
    IsSheetChart oW X (sheetSurface hS t₀) (sheetProj hS t₀) (frameCube (g v) A) κ
      (starOpen K v)
      ((sheetSurface hS t₀).space ∩ starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t v)) := by
  have hv : v ∈ X := (mem_sheet.1 ht).1.1.2 hvt
  refine ⟨h.isSidePatch_frameCube hv hA, inter_subset_left, fun z hz => inter_mem
    self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((isOpen_starOpen finite_sheetSurface).mem_nhds hz.2)), ?_, fun z hz => ?_⟩
  · refine (injOn_sheetProj_star ht hvt).mono fun z hz => ?_
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 hz.1
    exact ⟨s, hs, mem_of_mem_starOpen hz.2 hs hzs, hzs⟩
  · obtain ⟨t', ht', u, hu, hvu, hvt', harc, -, -, -, hfz⟩ :=
      exists_of_mem_starOpen ht hvt hz.2 hz.1
    obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 ht'
    have hfX : sheetProj hS t₀ z ∈ X := h.fullSet_eq.subset (mem_biUnion (x := t') htf
      (convexHull_mono (Finset.coe_subset.2 hu) (openFace_subset_convexHull u hfz)))
    have hfO : sheetProj hS t₀ z ∈ starOpen K v :=
      openFace_subset_starOpen (K.down_closed htf.1 hu ⟨v, hvu⟩) hvu hfz
    refine ⟨⟨hfO, hfX⟩, ?_⟩
    obtain ⟨p, hp, hpt, hpε⟩ := hpos t' htf ht3
    have hin := (hF t' htf ht3 hvt' harc p hp hpt hpε).inSheet (sheetProj hS t₀ z) (by
      rw [show range p = ((Finset.univ.image p : Finset E) : Set E) by simp, hpt]
      exact convexHull_mono (Finset.coe_subset.2 hu) (openFace_subset_convexHull u hfz))
    have hs := inSheet_real_smul modelScale_pos.le hin
    rw [← h.cubeCoord_frameCube hv hA ⟨hfO, h.subset_space hfX⟩] at hs
    exact ⟨_, hs.2.2, hs.eq_sheetPoint⟩

omit [FiniteDimensional ℝ E] in
/-- The coordinate in the chart of a corner. -/
theorem IsSetting.sheetParam_frameCube (h : IsSetting oW X T K g) (hA : IsSheetFrame X (g v) κ A)
    (ht : t ∈ sheet hS t₀) (hvt : v ∈ t) {z : SheetSpace hS t₀}
    (hz : z ∈ (sheetSurface hS t₀).space ∩
      starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t v)) :
    sheetParam (frameCube (g v) A) (sheetProj hS t₀) z =
      modelScale • LineField.planeCoord (cornerCoord A (g v) (sheetProj hS t₀ z)) := by
  obtain ⟨t', ht', u, hu, hvu, -, -, -, -, -, hfz⟩ := exists_of_mem_starOpen ht hvt hz.2 hz.1
  have htf := (mem_sheet.1 ht').1.1
  rw [sheetParam, h.cubeCoord_frameCube ((mem_sheet.1 ht).1.1.2 hvt) hA
    ⟨openFace_subset_starOpen (K.down_closed htf.1 hu ⟨v, hvu⟩) hvu hfz,
      h.subset_space (h.fullSet_eq.subset (mem_biUnion (x := t') htf
        (convexHull_mono (Finset.coe_subset.2 hu) (openFace_subset_convexHull u hfz))))⟩,
    planeCoord_real_smul]

end Canon.ShadowRow

end
