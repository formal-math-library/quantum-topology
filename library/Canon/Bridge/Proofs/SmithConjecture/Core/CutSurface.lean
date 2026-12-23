/-
The components of the surface exposed by a cut, with their Euler characteristics and axis points.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.CutData

/-!
# The cut surface

Cutting along an invariant disc replaces an annulus in the rim of the band by two caps. What is
exposed is compact, open in the boundary of the exterior and invariant; each cap has a fixed
point, each component holds a cap, and the Euler characteristic goes up by two. So the component
of one of the fixed points is invariant and has larger Euler characteristic, which is at most one
unless the cut surface is connected.

## Main results

* `SmithConjecture.IsCutData.isCompact_cutSurface`, `exists_isOpen_cutSurface`,
  `mapsTo_cutSurface`: the exposed surface.
* `SmithConjecture.IsCutData.exists_component`: the invariant component.
-/

open Set Function Topology Geometry
open scoped Classical

noncomputable section

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ} {P : E → ℝ} {S : Set E} {η r t : ℝ}
  {K₂ L₂ : SimplicialComplex ℝ E} {h : E → ℝ} {j : (Fin 2 → ℝ) → E} {q : E} {η₂ r₂ : ℝ}

namespace IsCutData

variable (hC : IsCutData K g p P S η r t K₂ L₂ h j q η₂ r₂)
include hC

omit [FiniteDimensional ℝ E] in
/-- The two caps lie in the cut surface. -/
theorem cap_subset {s : ℝ} (hs : s = r₂ ∨ s = -r₂) :
    bandRim L₂ h η₂ s (j '' plBall 2) ⊆ cutSurface K P S η t L₂ h j η₂ r₂ := fun x hx ↦ by
  have h' : |vertexMap L₂ h x| = r₂ := hx.2 ▸ abs_rimLevel hC.pos₂ hs
  exact ⟨⟨hx.1.1, fun hlt ↦ hlt.2.ne h'⟩, .inr ⟨hx.1, h'.le⟩⟩

/-- The cut surface is compact. -/
theorem isCompact_cutSurface : IsCompact (cutSurface K P S η t L₂ h j η₂ r₂) := by
  obtain ⟨L, hL, hsub, -, hQ, hW⟩ := hC.exists_cells
  exact (hW.inter ((hC.isCellUnion_rim.of_isSubdivision hsub).union hQ)).isCompact hL

omit [FiniteDimensional ℝ E] in
/-- The cut surface lies in the boundary of the exterior. -/
theorem cutSurface_subset_plBoundary : cutSurface K P S η t L₂ h j η₂ r₂ ⊆
    plBoundary 3 (outerPart L₂ h η₂ r₂ (j '' plBall 2)) := by
  rintro x ⟨hxW, hx⟩
  rw [hC.exterior_boundary]
  rcases hx with hx | hx
  · exact .inr ⟨hC.rim_subset_plBoundary hx, hxW.2⟩
  · exact .inl ⟨hx.1, hx.2.antisymm (not_lt.1 fun hlt ↦ hxW.2 ⟨hx.1, hlt⟩)⟩

/-- The cut surface is open in the boundary of the exterior. -/
theorem exists_isOpen_cutSurface : ∃ U, IsOpen U ∧ cutSurface K P S η t L₂ h j η₂ r₂ =
    U ∩ plBoundary 3 (outerPart L₂ h η₂ r₂ (j '' plBall 2)) := by
  obtain ⟨V, hV, hVeq⟩ := hC.exists_isOpen_rim
  have hc : IsClosed (plBoundary 3 L₂.space ∩ Vᶜ) :=
    ((isCellUnion_plBoundary hC.finite₂ hC.manifold).isCompact hC.finite₂).isClosed.inter
      hV.isClosed_compl
  refine ⟨_, hc.isOpen_compl, Set.Subset.antisymm
    (fun x hx ↦ ⟨fun hn ↦ ?_, hC.cutSurface_subset_plBoundary hx⟩) fun x hx ↦ ?_⟩
  · rcases hx.2 with hx' | hx'
    · exact hn.2 (hVeq.subset hx').1
    · exact hn.2 (hVeq.subset (hC.mem_rim_of_mem_boundary hx'.1 hn.1)).1
  · obtain ⟨hn, hb⟩ := hx
    refine ⟨hb.1, ?_⟩
    rw [hC.exterior_boundary] at hb
    rcases hb with hb | hb
    · exact .inr ⟨hb.1, hb.2.le⟩
    · exact .inl (hVeq.superset ⟨by_contra fun hV' ↦ hn ⟨hb.1, hV'⟩, hb.1⟩)

omit [FiniteDimensional ℝ E] in
/-- The exterior of the cut is invariant. -/
theorem mapsTo_exterior : MapsTo g (outerPart L₂ h η₂ r₂ (j '' plBall 2))
    (outerPart L₂ h η₂ r₂ (j '' plBall 2)) := by
  have hsp : MapsTo g L₂.space L₂.space := fun y hy ↦ by
    obtain ⟨u, hu, hyu⟩ := exists_face_mem_openFace L₂ hy
    exact openFace_subset_space (hC.image_mem u hu) (apply_mem_openFace hyu)
  refine SmithConjecture.mapsTo_exterior hC.image_mem hC.map_eq
    (mapsTo_iff_image_subset.2 hC.image_eq.subset) hsp (p := p - 1) fun x ↦ ?_
  rw [Nat.sub_add_cancel hC.periodic.prime.one_le]
  exact hC.periodic.iterate_eq x

omit [FiniteDimensional ℝ E] in
/-- The cut surface is invariant. -/
theorem mapsTo_cutSurface : MapsTo g (cutSurface K P S η t L₂ h j η₂ r₂)
    (cutSurface K P S η t L₂ h j η₂ r₂) := fun x hx ↦ by
  refine ⟨hC.mapsTo_exterior hx.1, hx.2.imp (fun hx' ↦ ?_) fun hx' ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := hC.mapsTo_band₀ hx'.1
    exact ⟨h₁, h₂.trans hx'.2⟩
  · obtain ⟨h₁, h₂⟩ := hC.mapsTo_band hx'.1
    exact ⟨h₁, (congrArg abs h₂).trans_le hx'.2⟩

omit [FiniteDimensional ℝ E] in
/-- The centre slid to a level is fixed. -/
theorem apply_levelFlow_centre {s : ℝ} (hs : |s| < η₂) :
    g (levelFlow L₂ h q s) = levelFlow L₂ h q s := by
  obtain ⟨hqD, hgq⟩ := hC.centre_spec
  obtain ⟨hqL, hq0⟩ := hC.mem_level₂ hqD
  exact (hC.periodic.apply_levelFlow_eq_iff hC.subset hC.le_abs₂ hqL
    (by rw [hq0, abs_zero]; exact hC.eta₂_pos) hs).2 hgq

/-- Each component of the cut surface holds a cap, and the caps are connected. -/
theorem mem_component_cap {b : E} (hb : b ∈ cutSurface K P S η t L₂ h j η₂ r₂) :
    ∃ s, (s = r₂ ∨ s = -r₂) ∧ levelFlow L₂ h q s ∈
      connectedComponentIn (cutSurface K P S η t L₂ h j η₂ r₂) b := by
  set Z := cutSurface K P S η t L₂ h j η₂ r₂
  set D := j '' plBall 2
  set C := connectedComponentIn Z b
  by_contra! hne
  obtain ⟨L, hL, hsub, hlev, hQ, hW⟩ := hC.exists_cells
  have hS : ∀ y ∈ D, y ∈ L₂.space ∧ vertexMap L₂ h y = 0 := fun _ hy ↦ hC.mem_level₂ hy
  -- the component misses the closed band of the disc
  have hCQ : ∀ x ∈ C, x ∉ closedBand L₂ h η₂ r₂ D := by
    intro x hx hxQ
    have hxW := (connectedComponentIn_subset _ _ hx).1
    have habs : |vertexMap L₂ h x| = r₂ :=
      hxQ.2.antisymm (not_lt.1 fun hlt ↦ hxW.2 ⟨hxQ.1, hlt⟩)
    set s := vertexMap L₂ h x
    have hs : s = r₂ ∨ s = -r₂ := (abs_eq hC.pos₂.le).1 habs
    have hsη : |s| < η₂ := habs ▸ hC.lt₂
    refine hne s hs ?_
    rw [show C = connectedComponentIn Z x from connectedComponentIn_eq hx]
    refine (isConnected_bandLevel hC.finite₂ hC.le_abs₂ hS hC.isConnected_disc
      hsη).isPreconnected.subset_connectedComponentIn (x := x) ⟨hxQ.1, rfl⟩ (hC.cap_subset hs) ?_
    exact ⟨(levelFlow_spec_level hC.le_abs₂ hS hsη hC.centre_spec.1).1,
      (levelFlow_spec_level hC.le_abs₂ hS hsη hC.centre_spec.1).2.1⟩
  have hCB : C ⊆ bandRim K P η t S := fun x hx ↦
    (connectedComponentIn_subset _ _ hx).2.resolve_right (hCQ x hx)
  have hCc : IsCompact C :=
    ((hW.inter ((hC.isCellUnion_rim.of_isSubdivision hsub).union hQ)).connectedComponentIn b
      ).isCompact hL
  have hCo : ∃ V, IsOpen V ∧ C = V ∩ Z := by
    have hZc := hW.inter ((hC.isCellUnion_rim.of_isSubdivision hsub).union hQ)
    have hc : IsCellUnion L (Z \ C) := by
      refine ⟨sdiff_subset.trans hZc.subset, fun s hs ⟨y, hy, hyZ, hyn⟩ z hz ↦ ?_⟩
      have hs' := hZc.convexHull_subset s hs ⟨y, hy, hyZ⟩
      refine ⟨hs' hz, fun hzC ↦ hyn ?_⟩
      rw [show C = connectedComponentIn Z z from connectedComponentIn_eq hzC]
      exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn hz hs'
        (openFace_subset_convexHull s hy)
    refine ⟨(Z \ C)ᶜ, (hc.isCompact hL).isClosed.isOpen_compl, ?_⟩
    ext y
    exact ⟨fun h ↦ ⟨fun h' ↦ h'.2 h, connectedComponentIn_subset _ _ h⟩,
      fun h ↦ by_contra fun h' ↦ h.1 ⟨h.2, h'⟩⟩
  obtain ⟨V, hV, hCV⟩ := hCo
  obtain ⟨z, hz⟩ : (j '' plSphere 1).Nonempty :=
    ⟨j ![1, 0], mem_image_of_mem j ⟨fun i ↦ by fin_cases i <;> simp, 0, by simp⟩⟩
  have hzD : z ∈ D := image_mono (plSphere_subset_plBall 1) hz
  have hzQ : z ∈ closedBand L₂ h η₂ r₂ D := ⟨mem_levelBand_of_mem hS hC.eta₂_pos hzD,
    by rw [(hS z hzD).2, abs_zero]; exact hC.pos₂.le⟩
  obtain ⟨w, hwB, ⟨hwV, hwQ⟩, hwC⟩ := hC.isConnected_rim.isPreconnected
    (V ∩ (closedBand L₂ h η₂ r₂ D)ᶜ) Cᶜ (hV.inter (hQ.isCompact hL).isClosed.isOpen_compl)
    hCc.isClosed.isOpen_compl
    (fun w _ ↦ (em (w ∈ C)).imp (fun h ↦ ⟨(hCV.subset h).1, hCQ w h⟩) id)
    ⟨b, hCB (mem_connectedComponentIn hb), (hCV.subset (mem_connectedComponentIn hb)).1,
      hCQ b (mem_connectedComponentIn hb)⟩
    ⟨z, hC.disc.rim_subset hz, fun h' ↦ hCQ z h' hzQ⟩
  refine hwC (hCV.superset ⟨hwV, ⟨(hC.rim_subset_plBoundary hwB).1, fun h' ↦ ?_⟩, .inl hwB⟩)
  exact hwQ ⟨h'.1, h'.2.le⟩

/-- The cut adds two to the Euler characteristic. -/
theorem hasPLEulerChar_cutSurface {χ : ℤ} (hχ : HasPLEulerChar S χ) :
    HasPLEulerChar (cutSurface K P S η t L₂ h j η₂ r₂) (χ + 2) := by
  set D := j '' plBall 2 with hD
  set R := j '' plSphere 1
  set B₀ := bandRim K P η t S
  set k := vertexMap L₂ h
  obtain ⟨U, hU, hDeq⟩ := hC.exists_isOpen
  obtain ⟨L, hL, hsub, hlev, hQ, hW⟩ := hC.exists_cells
  have hK := hC.finite₂
  have hP := hC.le_abs₂
  have hDc : IsCompact D := hC.isCompact_disc
  have hS : ∀ y ∈ D, y ∈ L₂.space ∧ k y = 0 := fun _ hy ↦ hC.mem_level₂ hy
  have hSK := hC.surface.polyhedron.finite
  obtain ⟨UK, hUK, hSeq⟩ := hC.surface.exists_isOpen
  have hχ₀ : HasPLEulerChar B₀ χ := hasPLEulerChar_bandLevel hSK hC.le_abs
    (fun _ hy ↦ hC.mem_level hy) hC.surface.isCompact ⟨UK, hUK, hSeq⟩ hχ hC.abs_side_lt
  obtain ⟨hcD, hcR⟩ := hasPLEulerChar_disc hC.disc.isPiecewiseAffineOn hC.disc.injOn
  have h0η : |(0 : ℝ)| < η₂ := by simpa using hC.eta₂_pos
  have hrη : ∀ s, s = r₂ ∨ s = -r₂ → |s| < η₂ := fun s hs ↦
    abs_rimLevel hC.pos₂ hs ▸ hC.lt₂
  have hcaps : ∀ s, s = r₂ ∨ s = -r₂ → cellEulerSum hL (bandRim L₂ h η₂ s D) = 1 := fun s hs ↦
    ((hlev s hs).hasPLEulerChar hL).unique
      (hasPLEulerChar_bandLevel hK hP hS hDc ⟨U, hU, hDeq⟩ hcD (hrη s hs))
  -- on the old surface the band of the disc is the band of its rim
  have hBL₂ := hC.isCellUnion_rim
  have hBL := hBL₂.of_isSubdivision hsub
  obtain ⟨KB, hKB, hKBs, hKBf⟩ := exists_subcomplex_space hK hBL₂.subset hBL₂.convexHull_subset
  have hKBsub : KB.faces ⊆ L₂.faces := fun s hs ↦ ((hKBf s).1 hs).1
  have hkB : ∀ x ∈ B₀, vertexMap KB h x = k x ∧ levelFlow KB h x 0 = levelFlow L₂ h x 0 :=
    fun x hx ↦ ⟨vertexMap_eq_of_subset hKBsub (hKBs.symm ▸ hx),
      levelFlow_eq_of_subset hKBsub (hKBs.symm ▸ hx) h 0⟩
  have hRD : R ⊆ D := image_mono (plSphere_subset_plBall 1)
  have hDB : D ∩ B₀ = R :=
    ((inter_subset_inter_right D hC.rim_subset_plBoundary).trans
      hC.disc.inter_plBoundary.subset).antisymm (subset_inter hRD hC.disc.rim_subset)
  have hband : levelBand KB h η₂ R = B₀ ∩ levelBand L₂ h η₂ D := by
    ext x
    constructor
    · rintro ⟨hx, hxη, hxR⟩
      rw [hKBs] at hx
      rw [(hkB x hx).1] at hxη
      rw [(hkB x hx).2] at hxR
      exact ⟨hx, hBL₂.subset hx, hxη, hRD hxR⟩
    · rintro ⟨hx, hxb⟩
      refine ⟨hKBs.symm ▸ hx, by rw [(hkB x hx).1]; exact hxb.2.1, ?_⟩
      rw [(hkB x hx).2, ← hDB]
      exact ⟨hxb.2.2, (hC.levelFlow_mem_rim_iff hxb h0η).2 hx⟩
  have hR0 : ∀ y ∈ R, y ∈ KB.space ∧ vertexMap KB h y = 0 := fun y hy ↦
    ⟨hKBs.symm ▸ hC.disc.rim_subset hy,
      (hkB y (hC.disc.rim_subset hy)).1.trans (hS y (hRD hy)).2⟩
  have hRo : ∃ U, IsOpen U ∧ R = U ∩ {y | y ∈ KB.space ∧ vertexMap KB h y = 0} := by
    refine ⟨U, hU, Set.Subset.antisymm (fun y hy ↦ ⟨(hDeq.subset (hRD hy)).1, hR0 y hy⟩) ?_⟩
    rintro y ⟨hyU, hy, hy0⟩
    rw [hKBs] at hy
    rw [← hDB]
    exact ⟨hDeq.superset ⟨hyU, hBL₂.subset hy, (hkB y hy).1.symm.trans hy0⟩, hy⟩
  have hRc : IsCompact R := (isCompact_plSphere 1).image_of_continuousOn
    (hC.disc.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall 1))
  have hPB : ∀ s ∈ KB.faces, ∀ v ∈ s, η₂ ≤ |h v| := fun s hs ↦ hP s (hKBsub hs)
  have hrims : ∀ s, s = r₂ ∨ s = -r₂ →
      cellEulerSum hL (B₀ ∩ bandRim L₂ h η₂ s D) = 0 := fun s hs ↦ by
    have h1 := hasPLEulerChar_bandLevel hKB hPB hR0 hRc hRo hcR (hrη s hs)
    rw [show {x | x ∈ levelBand KB h η₂ R ∧ vertexMap KB h x = s} =
      B₀ ∩ bandRim L₂ h η₂ s D by
        ext x
        rw [hband]
        exact ⟨fun ⟨⟨hx, hb⟩, e⟩ ↦ ⟨hx, hb, (hkB x hx).1.symm.trans e⟩,
          fun ⟨hx, hb, e⟩ ↦ ⟨⟨hx, hb⟩, (hkB x hx).1.trans e⟩⟩] at h1
    exact ((hBL.inter (hlev s hs)).hasPLEulerChar hL).unique h1
  have hBQ : cellEulerSum hL (B₀ ∩ closedBand L₂ h η₂ r₂ D) = 0 := by
    have h1 := (hasPLEulerChar_level hKB hPB hR0 hRc hRo h0η).2 r₂ hC.pos₂ hC.lt₂
    have h2 := hasPLEulerChar_bandLevel hKB hPB hR0 hRc hRo hcR h0η
    rw [(hasPLEulerChar_level hKB hPB hR0 hRc hRo h0η).1.unique h2] at h1
    rw [show {x | x ∈ levelBand KB h η₂ R ∧ |vertexMap KB h x| ≤ r₂} =
      B₀ ∩ closedBand L₂ h η₂ r₂ D by
        ext x
        rw [hband]
        exact ⟨fun ⟨⟨hx, hb⟩, e⟩ ↦ ⟨hx, hb, (congrArg abs (hkB x hx).1).symm.trans_le e⟩,
          fun ⟨hx, hb, e⟩ ↦ ⟨⟨hx, hb⟩, (congrArg abs (hkB x hx).1).trans_le e⟩⟩] at h1
    exact ((hBL.inter hQ).hasPLEulerChar hL).unique h1
  -- inclusion and exclusion
  set Q := closedBand L₂ h η₂ r₂ D
  set W := outerPart L₂ h η₂ r₂ D
  set c₁ := bandRim L₂ h η₂ r₂ D
  set c₂ := bandRim L₂ h η₂ (-r₂) D
  have hWQ : W ∩ Q = c₁ ∪ c₂ := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (union_subset ?_ ?_)
    · have : |k x| = r₂ := hx.2.2.antisymm (not_lt.1 fun h' ↦ hx.1.2 ⟨hx.2.1, h'⟩)
      exact (eq_or_eq_neg_of_abs_eq this).imp (⟨hx.2.1, ·⟩) (⟨hx.2.1, ·⟩)
    all_goals intro x hx
    · have : |k x| = r₂ :=
        (congrArg abs (show k x = r₂ from hx.2)).trans (abs_rimLevel hC.pos₂ (.inl rfl))
      exact ⟨⟨hx.1.1, fun hlt ↦ hlt.2.ne this⟩, hx.1, this.le⟩
    · have : |k x| = r₂ :=
        (congrArg abs (show k x = -r₂ from hx.2)).trans (abs_rimLevel hC.pos₂ (.inr rfl))
      exact ⟨⟨hx.1.1, fun hlt ↦ hlt.2.ne this⟩, hx.1, this.le⟩
  have hdisj : ∀ A B : Set E, IsCellUnion L A → IsCellUnion L B → A ∩ B = ∅ →
      cellEulerSum hL (A ∪ B) = cellEulerSum hL A + cellEulerSum hL B := fun A B hA hB he ↦ by
    have h1 := hA.cellEulerSum_union_add_inter hB hL
    have h0 : cellEulerSum hL (∅ : Set E) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      obtain ⟨hs, hs'⟩ := Finset.mem_filter.1 hs
      obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces (hL.mem_toFinset.1 hs)
      exact (hs' (subset_convexHull ℝ _ hv)).elim
    rw [he, h0] at h1
    linarith
  have hc₁ : IsCellUnion L c₁ := hlev r₂ (.inl rfl)
  have hc₂ : IsCellUnion L c₂ := hlev (-r₂) (.inr rfl)
  have hcc : c₁ ∩ c₂ = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
    have h1 : k x = r₂ := hx.1.2
    have h2 : k x = -r₂ := hx.2.2
    linarith [hC.pos₂]
  have hu : B₀ ∩ W ∪ B₀ ∩ Q = B₀ := by
    refine Set.Subset.antisymm (union_subset inter_subset_left inter_subset_left) fun x hx ↦ ?_
    by_cases h' : x ∈ levelBand L₂ h η₂ D ∧ |k x| < r₂
    · exact .inr ⟨hx, h'.1, h'.2.le⟩
    · exact .inl ⟨hx, hBL₂.subset hx, h'⟩
  have hi : B₀ ∩ W ∩ (B₀ ∩ Q) = B₀ ∩ (c₁ ∪ c₂) := by
    rw [← hWQ]; ext x; simp only [mem_inter_iff]; tauto
  have hi' : B₀ ∩ W ∩ (c₁ ∪ c₂) = B₀ ∩ (c₁ ∪ c₂) := by
    rw [← hWQ]; ext x; simp only [mem_inter_iff]; tauto
  have hZeq : cutSurface K P S η t L₂ h j η₂ r₂ = B₀ ∩ W ∪ (c₁ ∪ c₂) := by
    rw [← hWQ]
    show W ∩ (B₀ ∪ Q) = _
    rw [inter_union_distrib_left, inter_comm W B₀]
  have hre : cellEulerSum hL (B₀ ∩ (c₁ ∪ c₂)) = 0 := by
    rw [inter_union_distrib_left, hdisj _ _ (hBL.inter hc₁) (hBL.inter hc₂)
      (by rw [← inter_inter_distrib_left, hcc, inter_empty]),
      hrims r₂ (.inl rfl), hrims (-r₂) (.inr rfl), add_zero]
  have e1 := (hBL.inter hW).cellEulerSum_union_add_inter (hc₁.union hc₂) hL
  have e2 := (hBL.inter hW).cellEulerSum_union_add_inter (hBL.inter hQ) hL
  rw [hi', hre, hdisj _ _ hc₁ hc₂ hcc, hcaps r₂ (.inl rfl), hcaps (-r₂) (.inr rfl)] at e1
  rw [hu, hi, hre, hBQ, (hBL.hasPLEulerChar hL).unique hχ₀] at e2
  rw [hZeq]
  convert ((hBL.inter hW).union (hc₁.union hc₂)).hasPLEulerChar hL using 1
  linarith

/-- **The invariant component.** The component of a fixed cap point is invariant and has larger
Euler characteristic, which is at most one unless the cut surface is connected. -/
theorem exists_component {χ : ℤ} (hχ : HasPLEulerChar S χ) :
    let b := levelFlow L₂ h q r₂
    let C := connectedComponentIn (cutSurface K P S η t L₂ h j η₂ r₂) b
    b ∈ cutSurface K P S η t L₂ h j η₂ r₂ ∧
      (∃ U, IsOpen U ∧ C = U ∩ cutSurface K P S η t L₂ h j η₂ r₂) ∧ MapsTo g C C ∧
        ∃ χ', HasPLEulerChar C χ' ∧ χ < χ' ∧
          (χ' ≤ 1 ∨ χ' = χ + 2 ∧ C = cutSurface K P S η t L₂ h j η₂ r₂) := by
  set Z := cutSurface K P S η t L₂ h j η₂ r₂
  obtain ⟨UD, hUD, hDeq⟩ := hC.exists_isOpen
  obtain ⟨L, hL, hsub, hlev, hQ, hW⟩ := hC.exists_cells
  obtain ⟨UK, hUK, hSeq⟩ := hC.surface.exists_isOpen
  have hχ₀ := hasPLEulerChar_bandLevel hC.surface.polyhedron.finite hC.le_abs
    (fun _ hy ↦ hC.mem_level hy) hC.surface.isCompact ⟨UK, hUK, hSeq⟩ hχ hC.abs_side_lt
  have hcomp : ∀ b ∈ Z, (∃ U, IsOpen U ∧ connectedComponentIn Z b = U ∩ Z) ∧
      ∃ χ', HasPLEulerChar (connectedComponentIn Z b) χ' ∧ χ < χ' :=
    eulerChar_lt_of_cut hC.finite₂ hC.manifold hC.le_abs₂ hC.rim_subset_plBoundary
      hC.isCompact_rim hC.exists_isOpen_rim hC.isConnected_rim hχ₀ hC.disc hC.essential
      ⟨UD, hUD, hDeq⟩ hC.pos₂ hC.lt₂ hL hsub hlev hQ hW hC.exterior_manifold
      hC.exterior_boundary
  have hr : |r₂| < η₂ := by rw [abs_of_pos hC.pos₂]; exact hC.lt₂
  have hnr : |(-r₂)| < η₂ := by rwa [abs_neg]
  have hS : ∀ y ∈ j '' plBall 2, y ∈ L₂.space ∧ vertexMap L₂ h y = 0 := fun _ hy ↦ hC.mem_level₂ hy
  have hpt : ∀ {s}, (s = r₂ ∨ s = -r₂) → |s| < η₂ → levelFlow L₂ h q s ∈ Z := fun hs hsη ↦
    hC.cap_subset hs ⟨(levelFlow_spec_level hC.le_abs₂ hS hsη hC.centre_spec.1).1,
      (levelFlow_spec_level hC.le_abs₂ hS hsη hC.centre_spec.1).2.1⟩
  intro b C
  set b' := levelFlow L₂ h q (-r₂)
  have hbZ : b ∈ Z := hpt (.inl rfl) hr
  have hb'Z : b' ∈ Z := hpt (.inr rfl) hnr
  have hgb : g b = b := hC.apply_levelFlow_centre hr
  obtain ⟨hopen, χ₁, hχ₁, hlt₁⟩ := hcomp b hbZ
  refine ⟨hbZ, hopen, ?_, χ₁, hχ₁, hlt₁, ?_⟩
  · intro x hx
    refine (isPreconnected_connectedComponentIn.image g
      g.continuous.continuousOn).subset_connectedComponentIn (x := b)
        ⟨b, mem_connectedComponentIn hbZ, hgb⟩ ?_ (mem_image_of_mem g hx)
    rintro _ ⟨y, hy, rfl⟩
    exact hC.mapsTo_cutSurface (connectedComponentIn_subset _ _ hy)
  have hcases : ∀ x ∈ Z, connectedComponentIn Z x = connectedComponentIn Z b ∨
      connectedComponentIn Z x = connectedComponentIn Z b' := fun x hx ↦ by
    obtain ⟨s, hs, hmem⟩ := hC.mem_component_cap hx
    rcases hs with rfl | rfl
    exacts [.inl (connectedComponentIn_eq hmem), .inr (connectedComponentIn_eq hmem)]
  have hZcell : IsCellUnion L Z :=
    hW.inter ((hC.isCellUnion_rim.of_isSubdivision hsub).union hQ)
  have hsum := hC.hasPLEulerChar_cutSurface hχ
  by_cases heq : connectedComponentIn Z b = connectedComponentIn Z b'
  · have hCZ : connectedComponentIn Z b = Z :=
      Set.Subset.antisymm (connectedComponentIn_subset _ _) fun x hx ↦
        (hcases x hx).elim (fun h' ↦ h' ▸ mem_connectedComponentIn hx)
          fun h' ↦ heq ▸ h' ▸ mem_connectedComponentIn hx
    exact .inr ⟨(hCZ ▸ hχ₁ : HasPLEulerChar Z χ₁).unique hsum, hCZ⟩
  · left
    obtain ⟨-, χ₂, hχ₂, hlt₂⟩ := hcomp b' hb'Z
    have hU : connectedComponentIn Z b ∪ connectedComponentIn Z b' = Z :=
      Set.Subset.antisymm (union_subset (connectedComponentIn_subset _ _)
        (connectedComponentIn_subset _ _)) fun x hx ↦
          (hcases x hx).elim (fun h' ↦ .inl (h' ▸ mem_connectedComponentIn hx))
            fun h' ↦ .inr (h' ▸ mem_connectedComponentIn hx)
    have hI : connectedComponentIn Z b ∩ connectedComponentIn Z b' = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦
        heq ((connectedComponentIn_eq hx.1).trans (connectedComponentIn_eq hx.2).symm)
    have e := (hZcell.connectedComponentIn b).cellEulerSum_union_add_inter
      (hZcell.connectedComponentIn b') hL
    rw [hU, hI] at e
    have h0 : cellEulerSum hL (∅ : Set E) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      obtain ⟨hs, hs'⟩ := Finset.mem_filter.1 hs
      obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces (hL.mem_toFinset.1 hs)
      exact (hs' (subset_convexHull ℝ _ hv)).elim
    rw [h0, (hZcell.hasPLEulerChar hL).unique hsum,
      ((hZcell.connectedComponentIn b).hasPLEulerChar hL).unique hχ₁,
      ((hZcell.connectedComponentIn b').hasPLEulerChar hL).unique hχ₂] at e
    omega

end IsCutData

end SmithConjecture
