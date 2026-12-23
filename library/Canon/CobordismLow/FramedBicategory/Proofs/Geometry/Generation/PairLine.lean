import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CurveFramingIso
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CylinderShift
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StateFamily
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.TurnUnique
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.TurningCell

/-!
# Lines over the standard pair with turns on one strand

The sheet of the standard pair of length two with its strand at the origin turned `n` times. After
a turned coevaluation it adds the numbers of turns.

## Main definitions

* `CobordismLow.FramedModel.pairLine n`: the turned lines.

## Main results

* `CobordismLow.FramedModel.exists_stateTurn_comp_pairLine_iso`: turns add.
* `CobordismLow.FramedModel.isPreconnected_coev_before`: the seam at a coevaluation is connected.
-/

open Set Topology Filter CategoryTheory
open scoped ContDiff Real

noncomputable section

namespace CobordismLow.FramedModel

open FramedSurface FramedBordism

/-- The sheet of the standard pair of length two. -/
abbrev pairSheet : FramedBordism pairEnd pairEnd := cylinder pairEnd 2 zero_le_two

/-- On the two points of the pair the turns are whole from time `7/8` on. -/
theorem isWholeTurn_stateAngle {n : ℤ} {x : ℝ × Ambient} (hx : x.2 ∈ pairEnd.carrier)
    (h : 7 / 8 ≤ x.1) : IsWholeTurn (stateAngle n x) := by
  rw [stateAngle_of_ge h]
  rcases mem_pairEnd.1 hx with e | e <;> rw [e]
  · exact ⟨n, by simp⟩
  · exact ⟨0, by simp [Canon.firstCoord_firstAxis]⟩

/-- The turns are whole near both ends of the sheet. -/
theorem isWholeNearEnds_pairLine (n : ℤ) : pairSheet.IsWholeNearEnds (stateAngle n) :=
  ⟨3 / 4, 7 / 8, by norm_num, show (7 / 8 : ℝ) < 2 by norm_num, fun x hx h ↦ h.elim
    (fun h ↦ by rw [stateAngle_of_le h.le]; exact isWholeTurn_zero)
    fun h ↦ isWholeTurn_stateAngle hx h.le⟩

/-- The sheet of the standard pair turned `n` times on the strand at the origin. -/
def pairLine (n : ℤ) : FramedBordism pairEnd pairEnd :=
  pairSheet.rotate (stateAngle n) (contDiff_stateAngle n).contDiffOn (isWholeNearEnds_pairLine n)

/-- The turned lines have the oriented sheet. -/
theorem oriented_pairLine (n : ℤ) : (pairLine n).oriented = pairSheet.oriented :=
  pairSheet.oriented_rotate _ _

/-- After time one the coevaluation followed by the sheet is on the pair. -/
theorem mem_pairEnd_of_curve_comp {x : ℝ × Ambient} (hx : x ∈ (coev.comp pairSheet).curve)
    (h : 3 / 4 < x.1) : x.2 ∈ pairEnd.carrier := by
  have hx' : ((0 : ℝ), x) ∈ coev.toSurface.carrier := by
    rw [← coev.toSurface_comp_cylinder (Y := pairEnd) zero_le_two]
    exact hx
  exact (agreeOn_coev_pairEnd ((0 : ℝ), x) h).1.1 hx'

/-- The shifted turns are whole near both ends of the coevaluation followed by the sheet. -/
theorem isWholeNearEnds_shifted (n m : ℤ) : (coev.comp pairSheet).IsWholeNearEnds
    fun x ↦ stateAngle n (x.1 - 1, x.2) + stateAngle m x :=
  ⟨3 / 4, 15 / 8, by norm_num, show (15 / 8 : ℝ) < 1 + 2 by norm_num, fun x hx h ↦ h.elim
    (fun h ↦ by
      change IsWholeTurn (stateAngle n (x.1 - 1, x.2) + stateAngle m x)
      rw [stateAngle_of_le (x := (x.1 - 1, x.2)) (show x.1 - 1 ≤ 3 / 4 by linarith),
        stateAngle_of_le h.le, add_zero]
      exact isWholeTurn_zero)
    fun h ↦
      (isWholeTurn_stateAngle (x := (x.1 - 1, x.2))
        (mem_pairEnd_of_curve_comp (x := x) hx (by linarith) : x.2 ∈ _)
        (show 7 / 8 ≤ x.1 - 1 by linarith)).add
      (isWholeTurn_stateAngle (mem_pairEnd_of_curve_comp hx (by linarith)) (by linarith))⟩

/-- The turns of a state are whole near both ends of it followed by the sheet. -/
theorem isWholeNearEnds_stateTurn_comp (m : ℤ) :
    (coev.comp pairSheet).IsWholeNearEnds (stateAngle m) := by
  simpa using isWholeNearEnds_shifted 0 m

/-- A turned coevaluation followed by the sheet is the turned composite. -/
theorem stateTurn_comp_pairSheet (m : ℤ) : (stateTurn m).comp pairSheet =
    (coev.comp pairSheet).rotate (stateAngle m) (contDiff_stateAngle m).contDiffOn
      (isWholeNearEnds_stateTurn_comp m) :=
  rotate_comp coev pairSheet _ (isWholeNearEnds_stateAngle m) _ _
    (fun x _ _ ↦ by rw [sub_self]; exact isWholeTurn_zero) fun x hx h ↦
      have h' : 1 < x.1 := h
      isWholeTurn_stateAngle (mem_pairEnd_of_curve_comp hx (by linarith)) (by linarith)

/-- The surface of a coevaluation followed by a turned line has the orientation of the
coevaluation. -/
theorem orientation_comp_pairLine {M : FramedBordism FramedPoints.empty pairEnd}
    (hM : M.oriented = coev.oriented) (n : ℤ) :
    (M.comp (pairLine n)).toSurface.orientation = coev.toSurface.orientation := by
  rw [← FramedBordism.cylinder_oriented, FramedBordism.oriented_comp, hM, oriented_pairLine,
    ← FramedBordism.oriented_comp, FramedBordism.cylinder_oriented,
    coev.toSurface_comp_cylinder (Y := pairEnd) zero_le_two]

/-- A coevaluation followed by a turned line has the curve of the coevaluation. -/
theorem carrier_comp_pairLine {M : FramedBordism FramedPoints.empty pairEnd}
    (hM : M.oriented = coev.oriented) (n : ℤ) :
    (M.comp (pairLine n)).toSurface.carrier = coev.toSurface.carrier :=
  (congrArg Canon.SignedSubmanifold.carrier (orientation_comp_pairLine hM n) : _)

/-- A coevaluation followed by a turned line reaches its ends. -/
theorem reachesEnds_comp_pairLine {M : FramedBordism FramedPoints.empty pairEnd}
    (hM : M.oriented = coev.oriented) (n : ℤ) :
    (M.comp (pairLine n)).toSurface.ReachesEnds := by
  intro p hp R
  simp only [carrier_comp_pairLine hM n] at hp ⊢
  exact reachesEnds_coev p hp R

/-- A coevaluation followed by a turned line is connected and not empty. -/
theorem connected_comp_pairLine {M : FramedBordism FramedPoints.empty pairEnd}
    (hM : M.oriented = coev.oriented) (n : ℤ) :
    IsPreconnected (M.comp (pairLine n)).curve ∧ (M.comp (pairLine n)).curve.Nonempty := by
  have h : (M.comp (pairLine n)).curve = coev.curve := by
    change {x : ℝ × Ambient | _ ∈ (M.comp (pairLine n)).toSurface.carrier} = _
    rw [carrier_comp_pairLine hM n]
    rfl
  rw [h]
  exact ⟨isPreconnected_coev, _, coevArc_mem 1⟩

/-- A turned coevaluation followed by a turned line is the coevaluation with both numbers of
turns, followed by the sheet, up to an isomorphism over an identification. -/
theorem exists_stateTurn_comp_pairLine_iso {m n l : ℤ} (h : m + n = l) :
    ∃ (e : (stateTurn m).comp (pairLine n) ≅ (stateTurn l).comp pairSheet)
      (he : ((stateTurn m).comp (pairLine n)).oriented =
        ((stateTurn l).comp pairSheet).oriented),
      FramedTwoCell.oriented e.hom = eqToHom he := by
  have hsh : ContDiff ℝ ∞ fun x : ℝ × Ambient ↦ stateAngle n (x.1 - 1, x.2) :=
    (contDiff_stateAngle n).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hw : ((stateTurn m).comp pairSheet).IsWholeNearEnds
      fun x ↦ stateAngle n (x.1 - 1, x.2) := by
    rw [stateTurn_comp_pairSheet]
    obtain ⟨a, b, ha, hb, hab⟩ := isWholeNearEnds_shifted n 0
    exact ⟨a, b, ha, hb, fun x hx hx' ↦ by simpa using hab x hx hx'⟩
  have hs : (stateTurn m).comp (pairLine n) = (coev.comp pairSheet).rotate
      (fun x ↦ stateAngle n (x.1 - 1, x.2) + stateAngle m x)
      (hsh.add (contDiff_stateAngle m)).contDiffOn (isWholeNearEnds_shifted n m) := by
    refine (comp_rotate (stateTurn m) pairSheet _ (isWholeNearEnds_pairLine n) hsh.contDiffOn hw
      (fun x _ h ↦ ?_) fun x _ _ ↦ ?_).trans ?_
    · rw [stateAngle_of_le (x := (x.1 - 1, x.2))
        (show x.1 - 1 ≤ 3 / 4 by linarith [show x.1 ≤ 1 from h])]
      exact isWholeTurn_zero
    · rw [show (stateTurn m).length = 1 from rfl, sub_self]
      exact isWholeTurn_zero
    · simp only [stateTurn_comp_pairSheet]
      exact rotate_rotate _ _ _ _ _
  have key : IsTurningAngle ((stateTurn m).comp (pairLine n)) ((stateTurn l).comp pairSheet)
      fun x ↦ stateAngle l x - (stateAngle n (x.1 - 1, x.2) + stateAngle m x) := by
    rw [hs, stateTurn_comp_pairSheet]
    refine isTurningAngle_rotate_rotate _ _ _ _ (a := 3 / 4) (b := 15 / 8) (by norm_num)
      fun x _ hx ↦ ?_
    rcases hx with hx | hx
    · rw [stateAngle_of_le (x := (x.1 - 1, x.2)) (show x.1 - 1 ≤ 3 / 4 by linarith),
        stateAngle_of_le hx.le, stateAngle_of_le hx.le, add_zero]
    · rw [stateAngle_of_ge (x := (x.1 - 1, x.2)) (show 7 / 8 ≤ x.1 - 1 by linarith),
        stateAngle_of_ge (show 7 / 8 ≤ x.1 by linarith),
        stateAngle_of_ge (show 7 / 8 ≤ x.1 by linarith), ← h]
      push_cast
      ring
  obtain ⟨e, he⟩ := key.exists_iso rfl (reachesEnds_comp_pairLine (oriented_stateTurn m) n)
  exact ⟨e, _, he⟩

/-- The curve of the coevaluation before a time after one is connected. -/
theorem isPreconnected_coev_before {η : ℝ} (hη : 0 < η) :
    IsPreconnected {x : ℝ × Ambient | ((0 : ℝ), x) ∈ coev.toSurface.carrier ∧ x.1 < 1 + η} := by
  have heq : {x : ℝ × Ambient | ((0 : ℝ), x) ∈ coev.toSurface.carrier ∧ x.1 < 1 + η} =
      coevArc '' Ioo (-(1 + 2 * η)) (1 + 2 * η) := by
    ext x
    refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, ?_⟩
    · obtain ⟨h0, he⟩ := (tangentialFraming isRegularFunction_neg_elbowFn).mem_surface.1 hx
      simp only [bandCoords_apply, Canon.Bord2.sheet, timeFn] at h0
      set y := Canon.firstCoord x.2 with hy
      set u := x.1
      have hsq : (2 * y - 1) ^ 2 = -Canon.Bord2.elbowFn u := by linarith
      have hx2 : x.2 = y • Canon.firstAxis :=
        (congrArg (fun p : SurfaceSpace ↦ p.2.2) he).symm.trans
          (by simp [bandEmbed_apply, bandCoords_apply, hy])
      have hu : 1 / 2 ≤ u := by
        by_contra h
        have h0' : (0 : ℝ) ≤ Canon.Bord2.elbowFn u :=
          ((Canon.Bord2.elbowFn_eq_zero_iff.2 (rfl : (1 / 2 : ℝ) = 1 / 2)).symm.trans_le
            (antitone_elbowFn (not_le.1 h).le))
        have : u = 1 / 2 := Canon.Bord2.elbowFn_eq_zero_iff.1
          (le_antisymm (by linarith [sq_nonneg (2 * y - 1)]) h0')
        linarith [not_le.1 h]
      by_cases hs : 0 ≤ 2 * y - 1
      · refine ⟨2 * u - 1, ⟨by linarith, by linarith [show u < 1 + η from hlt]⟩, ?_⟩
        simp only [coevArc, elbowPoint, abs_of_nonneg (show 0 ≤ 2 * u - 1 by linarith),
          if_pos (show 0 ≤ 2 * u - 1 by linarith), show 1 / 2 + 1 * (2 * u - 1) / 2 = u by ring,
          ← hsq, Real.sqrt_sq hs]
        refine Prod.ext rfl ?_
        rw [hx2]
        ring_nf
      · rcases hu.eq_or_lt with hu' | hu'
        · exfalso
          have := Canon.Bord2.elbowFn_eq_zero_iff.2 (hu'.symm)
          nlinarith [not_le.1 hs]
        refine ⟨-(2 * u - 1), ⟨by linarith [show u < 1 + η from hlt], by linarith⟩, ?_⟩
        simp only [coevArc, elbowPoint, abs_neg, abs_of_nonneg (show 0 ≤ 2 * u - 1 by linarith),
          if_neg (show ¬0 ≤ -(2 * u - 1) by linarith), show 1 / 2 + 1 * (2 * u - 1) / 2 = u by ring,
          ← hsq, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.1 hs)]
        refine Prod.ext rfl ?_
        rw [hx2]
        ring_nf
    · rintro ⟨v, hv, rfl⟩
      refine ⟨coevArc_mem v, ?_⟩
      change 1 / 2 + 1 * |v| / 2 < 1 + η
      linarith [abs_lt.2 ⟨hv.1, hv.2⟩]
  rw [heq]
  exact isPreconnected_Ioo.image _ continuous_coevArc.continuousOn

end CobordismLow.FramedModel
