/-
The turns of the handlebody do not move the rows of points.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.TopTurn

/-!
# The turns do not move the rows of points

The turn above a hole and the turn about a gap are made at abscissae greater than `3/2`, while the
rows of marked points lie at abscissae in `[-9/10, 9/10]`.  So the diffeomorphisms of the
handlebody that extend the twists about the meridians and about the gap ovals can be taken to fix
all points left of `3/2`, and with them the collar over the surface left of `1`, near the boundary.

## Main results

* `FieldTheoryResults.DGGPR.exists_topTurnDiffeo_left`, `FieldTheoryResults.DGGPR.exists_gapTurnDiffeo_left`.
* `FieldTheoryResults.DGGPR.exists_collar_left`: the collars are respected left of `1`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter DefectTQFT DefectTQFT.HandlebodyModel
open Canon.HandlebodyProfile (edge rounded)
open Canon.StandardSurface (arcCurve gapOval)
open DGGPR.StateSpace.Handlebody (toSpace openSolid surface bordism)

noncomputable section

namespace FieldTheoryResults.DGGPR

variable {g : ℕ}

/-- **The twist about a meridian extends over the handlebody without moving the left part.** -/
theorem exists_topTurnDiffeo_left (j : Fin (g + 1)) :
    ∃ (Φ : HandlebodyDiffeo g)
      (f : (surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (surface g).carrier),
      (bordism g).orientation.Preserves (bordism g).orientation Φ ∧
      (∀ y, Φ ((bordism g).outEnd y) = (bordism g).outEnd (f y)) ∧
      IsTurnNearGraph g (topTurn j) Φ ∧
      (∀ w, (toSpace g w).1 < 3 / 2 → Φ w = w) ∧
      ∀ t : Surface.Mod (surface g).orientation (∅ : Set (surface g).carrier),
        Surface.IsDehnTwist (surface g).orientation ∅ (arcCurve (g + 1) true j.2).range t →
        ∃ F : Surface.diffeoGroup (surface g).orientation (∅ : Set (surface g).carrier),
          QuotientGroup.mk F = t ∧ (F : _ ≃ₜ _) = f.toHomeomorph := by
  set S := topSlices g j
  set a := holeMiddle j - 3 / 10 with ha
  set b := holeMiddle j + 3 / 10 with hb
  have hab : a < b := by rw [ha, hb]; linarith
  have hE := Canon.HandlebodyProfile.edge_pos
  have hp₀ : ((-(3 / 2) : ℝ), (0 : ℝ), (0 : ℝ)) ∈ openSolid g := by
    show Canon.StandardCollar.level (g + 1) / 2 < rounded (g + 1) _
    rw [rounded, profile_left]
    simp [Skein.ofCoords3_apply]
    linarith [middle_le_half_edge g]
  obtain ⟨Φ, f, hΦ, hT, hbd⟩ := S.exists_diffeo (A := topAngle j)
    (fun p hp hl => topAngle_int hp hl) (contDiff_topAngle j) hp₀ (notMem_turned_top j 0)
  refine ⟨Φ, f, hΦ, hbd, ?_, fun w hw => ?_, fun t ht => ?_⟩
  · obtain ⟨V, hV, hsub, hVT⟩ := exists_nhd_topTurn j
    exact ⟨V, hV, hsub, fun w hw => by rw [hT, hVT _ hw]⟩
  · refine DGGPR.StateSpace.Handlebody.injective_toSpace g ((hT w).trans ?_)
    refine S.turn_of_notMem fun p hp _ e => ?_
    have h := hp.1
    rw [← e] at hw
    change p.1 < 3 / 2 at hw
    rw [holeMiddle] at h
    linarith [(abs_lt.1 h).1, Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  -- a point of the surface that does not move
  set q₀ : ℝ × ℝ × ℝ := (-(3 / 2), 0, √(edge - Canon.StandardCollar.level (g + 1) / 2))
  have hq₀ : rounded (g + 1) (Skein.ofCoords3 q₀) = Canon.StandardCollar.level (g + 1) / 2 := by
    rw [rounded, profile_left]
    simp [q₀, Skein.ofCoords3_apply, Real.sq_sqrt
      (show 0 ≤ edge - Canon.StandardCollar.level (g + 1) / 2 by linarith [middle_le_half_edge g])]
  have hy₀ : (collarCoord g q₀).1 ∉ range (S.annulus a b) := by
    rintro ⟨p, hp⟩
    have h1 := S.toSpace_annulus (topDiscs_rim g j) hab.le p
    rw [hp, (toSpace_outEnd_collarCoord hq₀).2] at h1
    exact notMem_turned_top j _
      ⟨_, ⟨_, S.rim_mem_discs (topDiscs_rim g j) hab.le p, rfl⟩, h1.symm⟩
  obtain ⟨F, hF, hFt⟩ := S.exists_isDehnTwist (topDiscs_rim g j) (A := topAngle j) hab
    (fun t _ => rfl) (fun p _ hr hpt => topAngle_int (fun h => hpt h.1) hr.le) hT hbd
    (preservesAt_topAnnulus j) hy₀
  refine ⟨F, ?_, hF⟩
  obtain ⟨h, hh, hcc⟩ := S.exists_isotopy_sliceCircle (t := holeMiddle j)
    (top_le_topField j (p := (holeMiddle j, 0)) (by simp) (by simp)).1
    (fun u hu => topField_ray j (by simp) hu)
    (Canon.StandardCollar.orientation (g + 1)) (arcCurve (g + 1) true j.2) (arcCurve_mem_slice j)
  rw [topAnnulus_core j] at hFt
  have key : ∀ (o : Manifold.Orientation (𝓡 2) (Canon.HandlebodyProfile.Surface (g + 1))),
      o = Canon.StandardSurface.leftOrientation (g + 1) →
      ∀ (c c' : Set (Canon.HandlebodyProfile.Surface (g + 1))), h '' c = c' →
      ∀ s u : Surface.Mod o (∅ : Set (Canon.HandlebodyProfile.Surface (g + 1))),
        Surface.IsDehnTwist o ∅ c s → Surface.IsDehnTwist o ∅ c' u → s = u := by
    rintro o rfl c c' hc s u hs hu
    exact isDehnTwist_left_eq_of_isotopic hh hc hs hu
  exact key _ (DefectTQFT.AGS.handlebodySurface_orientation g) _ _ hcc _ _ hFt ht

/-- **The twist about a gap oval extends over the handlebody without moving the left part.** -/
theorem exists_gapTurnDiffeo_left (j : Fin g) :
    ∃ (Φ : HandlebodyDiffeo g)
      (f : (surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (surface g).carrier),
      (bordism g).orientation.Preserves (bordism g).orientation Φ ∧
      (∀ y, Φ ((bordism g).outEnd y) = (bordism g).outEnd (f y)) ∧
      IsTurnNearGraph g (gapTurn j) Φ ∧
      (∀ w, (toSpace g w).1 < 3 / 2 → Φ w = w) ∧
      ∀ t : Surface.Mod (surface g).orientation (∅ : Set (surface g).carrier),
        Surface.IsDehnTwist (surface g).orientation ∅ (gapOval (g + 1) (j + 1)) t →
        ∃ F : Surface.diffeoGroup (surface g).orientation (∅ : Set (surface g).carrier),
          QuotientGroup.mk F = t ∧ (F : _ ≃ₜ _) = f.toHomeomorph := by
  set S := gapSlices g j
  have hE := Canon.HandlebodyProfile.edge_pos
  have hp₀ : ((-(3 / 2) : ℝ), (0 : ℝ), (0 : ℝ)) ∈ openSolid g := by
    show Canon.StandardCollar.level (g + 1) / 2 < rounded (g + 1) _
    rw [rounded, profile_left]
    simp [Skein.ofCoords3_apply]
    linarith [middle_le_half_edge g]
  obtain ⟨Φ, f, hΦ, hT, hbd⟩ := S.exists_diffeo (A := gapAngle)
    (fun p hp hl => gapAngle_int hp hl) contDiff_gapAngle hp₀ (notMem_turned_gap j 0)
  refine ⟨Φ, f, hΦ, hbd, ?_, fun w hw => ?_, fun t ht => ?_⟩
  · obtain ⟨V, hV, hsub, hVT⟩ := exists_nhd_gapTurn j
    exact ⟨V, hV, hsub, fun w hw => by rw [hT, hVT _ hw]⟩
  · refine DGGPR.StateSpace.Handlebody.injective_toSpace g ((hT w).trans ?_)
    refine S.turn_of_notMem fun p hp _ e => ?_
    have hb := (re_bound hp).1
    rw [← e] at hw
    simp [S, gapSlices, gapPlace, gapMiddle] at hw
    linarith [(abs_lt.1 hb).2, Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  -- a point of the surface that does not move
  set q₀ : ℝ × ℝ × ℝ := (-(3 / 2), 0, √(edge - Canon.StandardCollar.level (g + 1) / 2))
  have hq₀ : rounded (g + 1) (Skein.ofCoords3 q₀) = Canon.StandardCollar.level (g + 1) / 2 := by
    rw [rounded, profile_left]
    simp [q₀, Skein.ofCoords3_apply, Real.sq_sqrt
      (show 0 ≤ edge - Canon.StandardCollar.level (g + 1) / 2 by linarith [middle_le_half_edge g])]
  have hy₀ : (collarCoord g q₀).1 ∉ range (S.annulus (-(1 / 8)) (1 / 8)) := by
    rintro ⟨p, hp⟩
    have h1 := S.toSpace_annulus (gapDiscs_rim g) (by norm_num : (-(1 / 8) : ℝ) ≤ 1 / 8) p
    rw [hp, (toSpace_outEnd_collarCoord hq₀).2] at h1
    exact notMem_turned_gap j _
      ⟨_, ⟨_, S.rim_mem_discs (gapDiscs_rim g) (by norm_num) p, rfl⟩, h1.symm⟩
  have hAout : ∀ p : ℝ × ℂ, Complex.normSq p.2 = S.rimSq → p.1 ∉ Icc (-(1 / 8) : ℝ) (1 / 8) →
      ∃ n : ℤ, gapAngle (p.1, Complex.normSq p.2) = n * (2 * Real.pi) := by
    intro p hr hpt
    rw [hr]
    show ∃ n : ℤ, gapAngle (p.1, gapRimSq g) = _
    rw [gapAngle_rim]
    rcases lt_or_ge p.1 (-(1 / 8)) with h | h
    · refine ⟨0, ?_⟩
      rw [Surface.AnnulusTwist.profile_of_le]
      · simp
      · rw [div_le_iff₀ (by norm_num)]; linarith
    · have h' : 1 / 8 < p.1 := not_le.1 fun h' => hpt ⟨h, h'⟩
      refine ⟨1, ?_⟩
      rw [Surface.AnnulusTwist.profile_of_ge]
      · simp
      · rw [le_div_iff₀ (by norm_num)]; linarith
  obtain ⟨F, hF, hFt⟩ := S.exists_isDehnTwist (gapDiscs_rim g) (A := gapAngle)
    (by norm_num : (-(1 / 8) : ℝ) < 1 / 8) (fun t _ => gapAngle_rim g t)
    (fun p _ hr hpt => hAout p hr hpt) hT hbd (preservesAt_gapAnnulus j) hy₀
  refine ⟨F, ?_, hF⟩
  rw [gapAnnulus_core j] at hFt
  have key : ∀ (o : Manifold.Orientation (𝓡 2) (Canon.HandlebodyProfile.Surface (g + 1))),
      o = Canon.StandardSurface.leftOrientation (g + 1) →
      ∀ s u : Surface.Mod o (∅ : Set (Canon.HandlebodyProfile.Surface (g + 1))),
        Surface.IsDehnTwist o ∅ (gapOval (g + 1) (j + 1)) s →
        Surface.IsDehnTwist o ∅ (gapOval (g + 1) (j + 1)) u → s = u := by
    rintro o rfl s u hs hu
    exact isDehnTwist_left_eq hs hu
  exact key _ (DefectTQFT.AGS.handlebodySurface_orientation g) _ _ hFt ht

/-- The boundary left of `1`. -/
def leftPart (g : ℕ) : Set (surface g).carrier :=
  {y | (toSpace g ((bordism g).outEnd y)).1 < 1}

theorem isOpen_leftPart : IsOpen (leftPart g) :=
  isOpen_lt (continuous_fst.comp ((DGGPR.StateSpace.Handlebody.contMDiff_toSpace g).continuous.comp
    ((bordism g).isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)))) continuous_const

/-- **A map which fixes the points left of `3/2` fixes the boundary left of `1` and respects the
collar over it near the boundary.** -/
theorem exists_collar_left {Φ : HandlebodyDiffeo g}
    {f : (surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (surface g).carrier}
    (hbd : ∀ y, Φ ((bordism g).outEnd y) = (bordism g).outEnd (f y))
    (hfix : ∀ w, (toSpace g w).1 < 3 / 2 → Φ w = w) :
    (∀ y ∈ leftPart g, f y = y) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ p : EuclideanHalfSpace 1 × (surface g).carrier, f p.2 ∈ leftPart g →
        Manifold.halfLineCoord p.1 < ε →
        Φ ((bordism g).outCollar p) = (bordism g).outCollar (p.1, f p.2) := by
  have hinj : Injective (bordism g).outEnd := fun x y h =>
    congrArg Prod.snd ((bordism g).injective_outCollar h)
  have h1 : ∀ y ∈ leftPart g, f y = y := fun y hy => hinj ((hbd y).symm.trans
    (hfix _ (lt_trans hy (by norm_num))))
  have hc : Continuous fun p => (toSpace g ((bordism g).outCollar p)).1 :=
    continuous_fst.comp ((DGGPR.StateSpace.Handlebody.contMDiff_toSpace g).continuous.comp
      (bordism g).isLocalDiffeomorph_outCollar.contMDiff.continuous)
  obtain ⟨ε, hε, h⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (O := {p | (toSpace g ((bordism g).outCollar p)).1 < 3 / 2} ∪
      {p | 1 < (toSpace g ((bordism g).outEnd p.2)).1})
    ((isOpen_lt hc continuous_const).union (isOpen_lt continuous_const
      (hc.comp (continuous_const.prodMk continuous_snd))))
    fun x => by
      rcases lt_or_ge (toSpace g ((bordism g).outEnd x)).1 (3 / 2) with hx | hx
      · exact Or.inl hx
      · exact Or.inr (show (1 : ℝ) < _ from lt_of_lt_of_le (by norm_num) hx)
  refine ⟨h1, ε, hε, fun p hp hs => ?_⟩
  have hfp : f p.2 = p.2 := f.injective (h1 _ hp)
  rw [hfp] at hp ⊢
  exact hfix _ ((h p hs).resolve_right fun h' : (1 : ℝ) < _ => not_lt.2 hp.le h')

end FieldTheoryResults.DGGPR

end
