/-
The walls of a defect cobordism with external collars.
-/
import Canon.DefectTQFT.RTDefect.Proofs.LocalModels.RealisedPattern
import Canon.DefectTQFT.RTDefect.Proofs.LocalModels.SeamCharts
import Canon.DefectTQFT.RTDefect.Proofs.Value.States
import Canon.Lemmas.FieldTheoryResults.RTDefect.EndCollapse

/-!
# The walls of a defect cobordism with external collars

The walls of a defect cobordism read through the collapse of the rooms at its ends are, in the
rooms, products of the circles on the ends with the depth, and tame across the seams: they
make a wall bordism between the circles of the two surfaces.

## Main definitions and results

* `FieldTheoryResults.RTDefect.roomPattern`: the walls with external collars.
* `FieldTheoryResults.RTDefect.isProductNearEnd_roomPattern_in`,
  `FieldTheoryResults.RTDefect.isProductNearEnd_roomPattern_out`: they are products near the ends.
* `FieldTheoryResults.RTDefect.notMem_front_roomPattern`: no wall point is on a front side.
* `FieldTheoryResults.RTDefect.isTameOn_roomPattern`, `FieldTheoryResults.RTDefect.isWallBordism_roomPattern`.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open scoped Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : DefectData.{w} 3} {S S' : DefectSurface D}

/-- The walls of a defect cobordism read through the collapse of the rooms at its ends. -/
def roomPattern (M : DefectCobordism S S') (col : D.Label 2 → Option (WallAlgebra θ)) :
    WallPattern θ M.toExtendedBordismB.toBordismB.carrier where
  support := endCollapse _ ⁻¹' (cobordismPattern M col).support
  front := endCollapse _ ⁻¹' (cobordismPattern M col).front
  colour x := (cobordismPattern M col).colour ⟨_, x.2⟩

variable {M : DefectCobordism S S'} {col : D.Label 2 → Option (WallAlgebra θ)}

/-- A point of a wall of a defect cobordism is not on a front side. -/
theorem notMem_front_cobordismPattern {x : M.toExtendedBordismB.toBordismB.carrier}
    (hx : x ∈ (cobordismPattern M col).support) : x ∉ (cobordismPattern M col).front := by
  obtain ⟨y, -, hy, -⟩ := hx
  rintro ((⟨q, ⟨-, hq⟩, e⟩ | ⟨q, ⟨-, hq⟩, e⟩) | h)
  · exact notMem_frontSet ((labelAt_prismMap _ _ q).symm.trans ((congrArg _ e).trans hy)) hq
  · exact notMem_frontSet ((labelAt_prismMap _ _ q).symm.trans ((congrArg _ e).trans hy)) hq
  · exact notMem_frontSet hy h.1

/-- With external collars no point of a wall is on a front side. -/
theorem notMem_front_roomPattern {x : M.toExtendedBordismB.toBordismB.carrier}
    (hx : x ∈ (roomPattern M col).support) : x ∉ (roomPattern M col).front :=
  notMem_front_cobordismPattern (x := endCollapse _ x) hx

/-- In the room at the incoming end the walls are the product of the circles with the depth. -/
theorem isProductNearEnd_roomPattern_in :
    WallPattern.IsProductNearEnd M.toExtendedBordismB.toBordismB.inCollar (roomPattern M col)
      (surfacePattern S col) := by
  refine ⟨1, one_pos, fun t ht p => ?_⟩
  have hc := endCollapse_inCollar M.toExtendedBordismB.toBordismB (q := (t, p)) ht.le
  refine ⟨?_, ?_, fun h h' => ?_⟩
  · show endCollapse _ _ ∈ (cobordismPattern M col).support ↔ _
    rw [hc]
    exact exists_congr fun y => exists_congr fun A => by rw [labelAt_collaredSpace_inEnd]
  · show endCollapse _ _ ∈ (cobordismPattern M col).front ↔ _
    rw [hc, mem_front_inEnd]
  · obtain ⟨y, A, hy, -⟩ := id h'
    refine Option.some_inj.1 <| (colour_complexPattern (h := collaredSpace M) ⟨_, h⟩ ?_).symm.trans
      (colour_complexPattern (h := surfaceSpace S) ⟨p, h'⟩ hy)
    show M.shape.collaredBordism.complex.labelAt
      ((collaredSpace M).symm (endCollapse _ _)) = _
    rw [hc, labelAt_collaredSpace_inEnd, hy]

/-- In the room at the outgoing end the walls are the product of the circles with the depth. -/
theorem isProductNearEnd_roomPattern_out :
    WallPattern.IsProductNearEnd M.toExtendedBordismB.toBordismB.outCollar (roomPattern M col)
      (surfacePattern S' col) := by
  refine ⟨1, one_pos, fun t ht p => ?_⟩
  have hc := endCollapse_outCollar M.toExtendedBordismB.toBordismB (q := (t, p)) ht.le
  refine ⟨?_, ?_, fun h h' => ?_⟩
  · show endCollapse _ _ ∈ (cobordismPattern M col).support ↔ _
    rw [hc]
    exact exists_congr fun y => exists_congr fun A => by rw [labelAt_collaredSpace_outEnd]
  · show endCollapse _ _ ∈ (cobordismPattern M col).front ↔ _
    rw [hc, mem_front_outEnd]
  · obtain ⟨y, A, hy, -⟩ := id h'
    refine Option.some_inj.1 <| (colour_complexPattern (h := collaredSpace M) ⟨_, h⟩ ?_).symm.trans
      (colour_complexPattern (h := surfaceSpace S') ⟨p, h'⟩ hy)
    show M.shape.collaredBordism.complex.labelAt
      ((collaredSpace M).symm (endCollapse _ _)) = _
    rw [hc, labelAt_collaredSpace_outEnd, hy]

/-- The manifold of a bordism is a topological manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_carrier {P Q : BordismB.ClosedOrientedManifold 2}
    (V : BordismB P Q) : Canon.IsTopologicalManifoldWithBoundary (2 + 1) V.carrier :=
  have : SecondCountableTopology (EuclideanHalfSpace (2 + 1)) :=
    inferInstanceAs (SecondCountableTopology
      {x : EuclideanSpace ℝ (Fin (2 + 1)) // 0 ≤ x 0})
  have : SecondCountableTopology V.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (2 + 1)) _
  Canon.isTopologicalManifoldWithBoundary_of_chartedSpace

/-- The walls with external collars are tame at the points of the two rooms. -/
theorem exists_chart_room_in (hD : HasTwoSidedWalls D) (hS : HasNoLowerStrata S.shape.complex)
    {t : EuclideanHalfSpace 1} (h0 : 0 < Manifold.halfLineCoord t)
    (h1 : Manifold.halfLineCoord t ≤ 1) {p : S.toExtendedSurface.surface.carrier}
    (hp : M.toExtendedBordismB.toBordismB.inCollar (t, p) ∈ (roomPattern M col).support) :
    ∃ φ : OpenPartialHomeomorph M.toExtendedBordismB.toBordismB.carrier
        (EuclideanSpace ℝ (Fin 3)), M.toExtendedBordismB.toBordismB.inCollar (t, p) ∈ φ.source ∧
      ∀ x ∈ φ.source, (x ∈ (roomPattern M col).support ↔ φ x 0 = 0) ∧
        (0 < φ x 0 → x ∈ (roomPattern M col).front) ∧
        (φ x 0 < 0 → x ∉ (roomPattern M col).front) := by
  set V := M.toExtendedBordismB.toBordismB
  set G : S.toExtendedSurface.surface.carrier × ℝ → V.carrier := fun a =>
    collaredSpace M (inPrism M.shape
      ((surfaceSpace S).symm a.1, projIcc 0 2 zero_le_two a.2)) with hG
  have hGc : Continuous G :=
    (collaredSpace M).continuous.comp ((isClosedEmbedding_prismMap _ _).continuous.comp
      (((surfaceSpace S).symm.continuous.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd)))
  have hG0 : ∀ a, G (a, 0) = V.inEnd a := fun a => by
    simp only [hG, projIcc_left]
    exact (collaredSpace_inPrism_zero M _).trans (congrArg _ ((surfaceSpace S).apply_symm_apply a))
  refine exists_patternSeamChart (isTopologicalManifoldWithBoundary_carrier V)
    (isTameOn_surfacePattern (col := col) hD hS) (continuous_endSqueeze V)
    (endCollapse_endSqueeze V)
    V.isOpenEmbedding_inCollar hGc.continuousOn ?_ (fun t a ht => ?_) (fun a => ?_) ?_ h0 h1 ?_
  · intro a ha b hb he
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1
      ((isClosedEmbedding_prismMap _ _).injective ((collaredSpace M).injective he))
    refine Prod.ext ((surfaceSpace S).symm.injective h₁) ?_
    have := congrArg Subtype.val h₂
    rwa [projIcc_of_mem _ ⟨ha.2.1, ha.2.2.trans (by norm_num)⟩,
      projIcc_of_mem _ ⟨hb.2.1, hb.2.2.trans (by norm_num)⟩] at this
  · exact (endCollapse_inCollar V (q := (t, a)) ht).trans (hG0 a).symm
  · rw [hG0, endSqueeze]
    show Manifold.collarTwist _ _ (Manifold.collarTwist _ _ (V.inCollar _)) = _
    rw [Manifold.collarTwist_apply V.injective_inCollar, collarTwist_outCollar_inCollar]
    refine congrArg V.inCollar (Prod.ext ?_ rfl)
    show Manifold.halfLineMk _ = _
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, BordismPresentation.insetProfile_zero
      zero_le_one]
  · intro x a s hs hx
    have hle : ((projIcc (0 : ℝ) 2 zero_le_two s : Icc (0 : ℝ) 2) : ℝ) ≤ 1 / 2 := by
      rw [projIcc_of_mem _ ⟨hs.1, hs.2.trans (by norm_num)⟩]; exact hs.2
    refine ⟨exists_congr fun y => exists_congr fun A => ?_, ?_⟩
    · rw [hx, hG, Homeomorph.symm_apply_apply, inPrism, labelAt_prismMap]
    · show endCollapse _ x ∈ (cobordismPattern M col).front ↔ _
      rw [hx]
      show (collaredSpace M).symm (collaredSpace M _) ∈ endFront M.shape ↔ _
      rw [Homeomorph.symm_apply_apply]
      exact mem_endFront_inPrism M.shape hle
  · have h : endCollapse V (V.inCollar (t, p)) ∈ (cobordismPattern M col).support := hp
    rw [endCollapse_inCollar V (q := (t, p)) h1] at h
    obtain ⟨y, A, hy, hA⟩ := h
    exact ⟨y, A, (labelAt_collaredSpace_inEnd M p).symm.trans hy, hA⟩

/-- The walls with external collars are tame at the points of the room at the outgoing end. -/
theorem exists_chart_room_out (hD : HasTwoSidedWalls D) (hS : HasNoLowerStrata S'.shape.complex)
    {t : EuclideanHalfSpace 1} (h0 : 0 < Manifold.halfLineCoord t)
    (h1 : Manifold.halfLineCoord t ≤ 1) {p : S'.toExtendedSurface.surface.carrier}
    (hp : M.toExtendedBordismB.toBordismB.outCollar (t, p) ∈ (roomPattern M col).support) :
    ∃ φ : OpenPartialHomeomorph M.toExtendedBordismB.toBordismB.carrier
        (EuclideanSpace ℝ (Fin 3)), M.toExtendedBordismB.toBordismB.outCollar (t, p) ∈ φ.source ∧
      ∀ x ∈ φ.source, (x ∈ (roomPattern M col).support ↔ φ x 0 = 0) ∧
        (0 < φ x 0 → x ∈ (roomPattern M col).front) ∧
        (φ x 0 < 0 → x ∉ (roomPattern M col).front) := by
  set V := M.toExtendedBordismB.toBordismB
  set G : S'.toExtendedSurface.surface.carrier × ℝ → V.carrier := fun a =>
    collaredSpace M (outPrism M.shape
      ((surfaceSpace S').symm a.1, projIcc 0 2 zero_le_two (2 - a.2))) with hG
  have hGc : Continuous G :=
    (collaredSpace M).continuous.comp ((isClosedEmbedding_prismMap _ _).continuous.comp
      (((surfaceSpace S').symm.continuous.comp continuous_fst).prodMk
        (continuous_projIcc.comp (continuous_const.sub continuous_snd))))
  have hG0 : ∀ a, G (a, 0) = V.outEnd a := fun a => by
    simp only [hG, sub_zero, projIcc_right]
    exact (collaredSpace_outPrism_two M _).trans
      (congrArg _ ((surfaceSpace S').apply_symm_apply a))
  refine exists_patternSeamChart (isTopologicalManifoldWithBoundary_carrier V)
    (isTameOn_surfacePattern (col := col) hD hS) (continuous_endSqueeze V)
    (endCollapse_endSqueeze V)
    V.isOpenEmbedding_outCollar hGc.continuousOn ?_ (fun t a ht => ?_) (fun a => ?_) ?_ h0 h1 ?_
  · intro a ha b hb he
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1
      ((isClosedEmbedding_prismMap _ _).injective ((collaredSpace M).injective he))
    refine Prod.ext ((surfaceSpace S').symm.injective h₁) ?_
    have := congrArg Subtype.val h₂
    rw [projIcc_of_mem _ ⟨by linarith [ha.2.2], by linarith [ha.2.1]⟩,
      projIcc_of_mem _ ⟨by linarith [hb.2.2], by linarith [hb.2.1]⟩] at this
    exact sub_right_injective this
  · exact (endCollapse_outCollar V (q := (t, a)) ht).trans (hG0 a).symm
  · rw [hG0, endSqueeze]
    show Manifold.collarTwist _ _ (Manifold.collarTwist _ _ (V.outCollar _)) = _
    rw [collarTwist_inCollar_outCollar, Manifold.collarTwist_apply V.injective_outCollar]
    refine congrArg V.outCollar (Prod.ext ?_ rfl)
    show Manifold.halfLineMk _ = _
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, BordismPresentation.insetProfile_zero
      zero_le_one]
  · intro x a s hs hx
    have hle : 3 / 2 ≤ ((projIcc (0 : ℝ) 2 zero_le_two (2 - s) : Icc (0 : ℝ) 2) : ℝ) := by
      rw [projIcc_of_mem _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]; linarith [hs.2]
    refine ⟨exists_congr fun y => exists_congr fun A => ?_, ?_⟩
    · rw [hx, hG, Homeomorph.symm_apply_apply, outPrism, labelAt_prismMap]
    · show endCollapse _ x ∈ (cobordismPattern M col).front ↔ _
      rw [hx]
      show (collaredSpace M).symm (collaredSpace M _) ∈ endFront M.shape ↔ _
      rw [Homeomorph.symm_apply_apply]
      exact mem_endFront_outPrism M.shape hle
  · have h : endCollapse V (V.outCollar (t, p)) ∈ (cobordismPattern M col).support := hp
    rw [endCollapse_outCollar V (q := (t, p)) h1] at h
    obtain ⟨y, A, hy, hA⟩ := h
    exact ⟨y, A, (labelAt_collaredSpace_outEnd M p).symm.trans hy, hA⟩

/-- A cobordism without lower strata has none on its ends. -/
theorem hasNoLowerStrata_ends (hM : HasNoLowerStrata M.shape.complex) :
    HasNoLowerStrata S.shape.complex ∧ HasNoLowerStrata S'.shape.complex :=
  ⟨fun s x h => hM _ x ((M.shape.label_in s (mem_faces.2 (by rw [h]; rfl))).trans h),
    fun s x h => hM _ x ((M.shape.label_out s (mem_faces.2 (by rw [h]; rfl))).trans h)⟩

/-- **The walls with external collars are tame in the interior.** -/
theorem isTameOn_roomPattern (hD : HasTwoSidedWalls D) (hM : HasNoLowerStrata M.shape.complex) :
    (roomPattern M col).IsTameOn 3
      ((𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier) := by
  set V := M.toExtendedBordismB.toBordismB
  have ht := isTameOn_cobordismPattern (col := col) hD M hM
  refine ⟨ht.isClosed.preimage (continuous_endCollapse V), fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨hxs, hxi⟩ := hx
    have hb := Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hxi
    have hpos : ∀ q, 0 ≤ Manifold.halfLineCoord q ∧
        (Manifold.halfLineCoord q ≠ 0 → 0 < Manifold.halfLineCoord q) := fun q =>
      ⟨Manifold.halfLineCoord_nonneg q,
        fun h => (Manifold.halfLineCoord_nonneg q).lt_of_ne' h⟩
    have hin : ∀ q, V.inCollar q = x → 0 < Manifold.halfLineCoord q.1 := fun q hq =>
      (hpos q.1).2 fun h => hb (V.boundary_eq ▸ Or.inl ⟨q, h, hq⟩)
    have hout : ∀ q, V.outCollar q = x → 0 < Manifold.halfLineCoord q.1 := fun q hq =>
      (hpos q.1).2 fun h => hb (V.boundary_eq ▸ Or.inr ⟨q, h, hq⟩)
    rcases mem_rooms_or_mem_range_endSqueeze V x with
      ⟨⟨t, p⟩, hle, rfl⟩ | ⟨⟨t, p⟩, hle, rfl⟩ | ⟨x', rfl⟩
    · exact exists_chart_room_in hD (hasNoLowerStrata_ends hM).1 (hin _ rfl) hle hxs
    · exact exists_chart_room_out hD (hasNoLowerStrata_ends hM).2 (hout _ rfl) hle hxs
    by_cases hx'b : x' ∈ (𝓡∂ (2 + 1)).boundary V.carrier
    · rw [V.boundary_eq] at hx'b
      have hmk : Manifold.halfLineCoord (Manifold.halfLineMk (1 : ℝ)) = 1 :=
        Manifold.halfLineCoord_mk_of_nonneg zero_le_one
      rcases hx'b with ⟨⟨t, p⟩, ht0, rfl⟩ | ⟨⟨t, p⟩, ht0, rfl⟩
      · have e : endSqueeze V (V.inCollar (t, p)) = V.inCollar (Manifold.halfLineMk 1, p) := by
          rw [endSqueeze, Manifold.collarTwist_apply V.injective_inCollar,
            collarTwist_outCollar_inCollar]
          refine congrArg V.inCollar (Prod.ext ?_ rfl)
          show Manifold.halfLineMk _ = _
          rw [show Manifold.halfLineCoord t = 0 from ht0,
            BordismPresentation.insetProfile_zero zero_le_one]
        rw [e] at hxs ⊢
        exact exists_chart_room_in hD (hasNoLowerStrata_ends hM).1 (by rw [hmk]; norm_num)
          hmk.le hxs
      · have e : endSqueeze V (V.outCollar (t, p)) = V.outCollar (Manifold.halfLineMk 1, p) := by
          rw [endSqueeze, collarTwist_inCollar_outCollar,
            Manifold.collarTwist_apply V.injective_outCollar]
          refine congrArg V.outCollar (Prod.ext ?_ rfl)
          show Manifold.halfLineMk _ = _
          rw [show Manifold.halfLineCoord t = 0 from ht0,
            BordismPresentation.insetProfile_zero zero_le_one]
        rw [e] at hxs ⊢
        exact exists_chart_room_out hD (hasNoLowerStrata_ends hM).2 (by rw [hmk]; norm_num)
          hmk.le hxs
    have hV := isTopologicalManifoldWithBoundary_carrier V
    have hx' : x' ∈ (cobordismPattern M col).support := by
      have h : endCollapse V (endSqueeze V x') ∈ (cobordismPattern M col).support := hxs
      rwa [endCollapse_endSqueeze] at h
    have hx'i : x' ∈ (𝓡∂ (2 + 1)).interior V.carrier := by
      by_contra h
      exact hx'b ((ModelWithCorners.compl_interior (I := 𝓡∂ (2 + 1)) (M := V.carrier)).subset h)
    obtain ⟨φ, hxφ, hφ⟩ := ht.exists_chart x' ⟨hx', hx'i⟩
    have hopen : IsOpen ((𝓡∂ (2 + 1)).interior V.carrier) := by
      rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
      exact Canon.isClosed_manifoldBoundary.isOpen_compl
    obtain ⟨χ, hsrc, hχ⟩ := exists_chart_of_inverse hV (φ.isOpen_inter_preimage_symm hopen)
      (ψ := endSqueeze V ∘ φ.symm)
      ((continuous_endSqueeze V).comp_continuousOn (φ.continuousOn_symm.mono inter_subset_left))
      fun a ha b hb h => φ.symm.injOn ha.1 hb.1 (by
        have := congrArg (endCollapse V) h
        rwa [comp_apply, comp_apply, endCollapse_endSqueeze, endCollapse_endSqueeze] at this)
    refine ⟨χ, hsrc ▸ ⟨φ x', ⟨φ.map_source hxφ, by
      rw [mem_preimage, φ.left_inv hxφ]; exact hx'i⟩,
      by simp [φ.left_inv hxφ]⟩, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hsrc.subset hy
    rw [hχ z hz]
    have h := hφ _ (φ.map_target hz.1)
    rw [φ.right_inv hz.1] at h
    show (endCollapse V (endSqueeze V (φ.symm z)) ∈ (cobordismPattern M col).support ↔ _) ∧
      (_ → endCollapse V (endSqueeze V (φ.symm z)) ∈ (cobordismPattern M col).front) ∧
      (_ → endCollapse V (endSqueeze V (φ.symm z)) ∉ (cobordismPattern M col).front)
    rw [endCollapse_endSqueeze]
    exact h
  · exact ((((continuous_endCollapse V).comp continuous_subtype_val).subtype_mk
      fun y => y.2).tendsto x).eventually (ht.eventually_colour_eq ⟨_, x.2⟩)

/-- **The walls of a defect cobordism with external collars are a wall bordism** between the
circles on its two ends. -/
theorem isWallBordism_roomPattern (hD : HasTwoSidedWalls D)
    (hM : HasNoLowerStrata M.shape.complex) :
    IsWallBordism M.toExtendedBordismB.toBordismB (roomPattern M col) (surfacePattern S col)
      (surfacePattern S' col) :=
  ⟨isTameOn_roomPattern hD hM, isProductNearEnd_roomPattern_in, isProductNearEnd_roomPattern_out⟩

end FieldTheoryResults.RTDefect

end
