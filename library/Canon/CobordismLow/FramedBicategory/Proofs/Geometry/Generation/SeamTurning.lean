import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.SeamClear
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StdCircles
import Canon.Lemmas.CobordismLow.Exchange
import Canon.Lemmas.CobordismLow.RotationWhisker

/-!
# Weighted turnings at all heights

The cylinder on a framed 1-bordism is turned by a weighted number of turns between two given
heights. Its class does not depend on the heights, its orientation is that of the cylinder, and
along a seam on which the weight is one it turns by the number of turns.

## Main definitions

* `CobordismLow.IsSeamTurning`: a family of classes with representatives turning along a seam.

## Main results

* `CobordismLow.FramedBordism.isSeamTurning_of_weight`: weighted turnings are such a family.
-/

open Set Topology Filter
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y : FramedPoints}

/-- The classes `e k` have, beside every height `d`, representatives with the orientation of the
cylinder which are cylinders outside the heights from `d` to `d + 1` and turn `k` times along the
seam of `A` over the times in `J`. -/
def IsSeamTurning {M : FramedBordism X Y} (e : ℤ → FramedTwoCell M M) (A : FramedSurface)
    (J : Set ℝ) : Prop :=
  ∀ (k : ℤ) (d : ℝ), ∃ R : FramedTwoBordism M M, FramedTwoCell.mk R = e k ∧
    R.toSurface.orientation = M.toSurface.orientation ∧
    AgreeOn (belowHeight d) R.toSurface M.toSurface ∧
    AgreeOn (aboveHeight (d + 1)) R.toSurface M.toSurface ∧
    IsSeamBand A R.toSurface J d (d + 1) ∧
    ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ A.carrier → x.1 ∈ J →
      seamWinding A R.toSurface d (d + 1) x = k

/-- The weighted angle of turns made between the heights `d` and `d + 1`. -/
def weightedTurnAt (w : ℝ → ℝ) (k : ℤ) (d : ℝ) (q : SurfaceSpace) : ℝ :=
  weightedTurn w k (q.1 - d, q.2)

/-- A shifted weighted angle is smooth. -/
theorem contDiff_weightedTurnAt {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (k : ℤ) (d : ℝ) :
    ContDiff ℝ ∞ (weightedTurnAt w k d) :=
  (contDiff_weightedTurn hw k).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)

/-- A shifted weighted angle that starts at height zero is the weighted angle. -/
theorem weightedTurnAt_zero (w : ℝ → ℝ) (k : ℤ) : weightedTurnAt w k 0 = weightedTurn w k :=
  funext fun q ↦ by simp [weightedTurnAt]

namespace FramedBordism

/-- The weighted turning of the cylinder, at a given height, of a bordism on whose ends the weight
vanishes. -/
def turningAt (M : FramedBordism X Y) {w : ℝ → ℝ} (hw : M.IsIntegralWeight w)
    (hends : ∃ a b, 0 < a ∧ ∀ q ∈ M.toSurface.carrier, (q.2.1 < a ∨ b < q.2.1) → w q.2.1 = 0)
    (k : ℤ) (d : ℝ) : FramedTwoBordism M M :=
  M.turning (weightedTurnAt w k d) (contDiff_weightedTurnAt hw.1 k d).contDiffOn
    (let ⟨a, b, ha, he⟩ := hends;
      ⟨a, b, ha, fun q hq hab ↦ ⟨0, by simp [weightedTurnAt, weightedTurn, he q hq hab]⟩⟩)
    ⟨d, agreeOn_turningSurface_self _ fun q (hq : q.1 < d) hqc ↦
      hw.isWholeTurn k (q := (q.1 - d, q.2)) ((M.isHeightInvariant.mem_iff _ q).1 hqc)
        (Or.inl (show q.1 - d ≤ 0 by linarith))⟩
    ⟨d + 1, agreeOn_turningSurface_self _ fun q (hq : d + 1 < q.1) hqc ↦
      hw.isWholeTurn k (q := (q.1 - d, q.2)) ((M.isHeightInvariant.mem_iff _ q).1 hqc)
        (Or.inr (show 1 ≤ q.1 - d by linarith))⟩

/-- The height of a weighted turning does not change its class. -/
theorem mk_turningAt (M : FramedBordism X Y) {w : ℝ → ℝ} (hw : M.IsIntegralWeight w)
    (hends : ∃ a b, 0 < a ∧ ∀ q ∈ M.toSurface.carrier, (q.2.1 < a ∨ b < q.2.1) → w q.2.1 = 0)
    (k : ℤ) (d : ℝ) :
    FramedTwoCell.mk (M.turningAt hw hends k d) = FramedTwoCell.mk (M.turningAt hw hends k 0) := by
  have hsm : ∀ d : ℝ, ContDiffOn ℝ ∞ (weightedTurnAt w k d) M.toSurface.carrier := fun d ↦
    (contDiff_weightedTurnAt hw.1 k d).contDiffOn
  have hshift : ∀ d e : ℝ, (M.turningAt hw hends k d).toSurface.translate e 0 =
      (M.turningAt hw hends k (d + e)).toSurface := fun d e ↦ by
    have he : (fun q : SurfaceSpace ↦ weightedTurnAt w k d (q.1 - e, q.2)) =
        weightedTurnAt w k (d + e) := funext fun q ↦ by
      simp [weightedTurnAt, sub_sub, add_comm e d]
    refine (translate_turningSurface (M := M) (hsm d) (c := e) (he ▸ hsm (d + e))).trans ?_
    simp only [he]
    rfl
  refine FramedTwoCell.mk_eq_mk_iff.2 ?_
  rcases le_total 0 d with hd | hd
  · refine FramedSurface.IsEquivalent.symm ?_
    have := FramedTwoBordism.isEquivalent_translate (M.turningAt hw hends k 0) hd
    rwa [hshift, zero_add] at this
  · have := FramedTwoBordism.isEquivalent_translate (M.turningAt hw hends k d) (neg_nonneg.2 hd)
    rwa [hshift, add_neg_cancel] at this

/-- The classes of the weighted turnings turn along a seam of times on which the weight is one. -/
theorem isSeamTurning_of_weight (M : FramedBordism X Y) {w : ℝ → ℝ} (hw : M.IsIntegralWeight w)
    (hends : ∃ a b, 0 < a ∧ ∀ q ∈ M.toSurface.carrier, (q.2.1 < a ∨ b < q.2.1) → w q.2.1 = 0)
    {A : FramedSurface} {J : Set ℝ} (hA : A.IsHeightInvariant) (hJ : IsOpen J)
    (hMA : AgreeOn {q | q.2.1 ∈ J} M.toSurface A)
    (h1 : ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ A.carrier → x.1 ∈ J → w x.1 = 1) :
    IsSeamTurning (fun k ↦ FramedTwoCell.mk (M.turningAt hw hends k 0)) A J := by
  intro k d
  have hsm : ContDiffOn ℝ ∞ (weightedTurnAt w k d) M.toSurface.carrier :=
    (contDiff_weightedTurnAt hw.1 k d).contDiffOn
  have hwhole : ∀ q ∈ M.toSurface.carrier, q.1 ≤ d ∨ d + 1 ≤ q.1 →
      IsWholeTurn (weightedTurnAt w k d q) := fun q hq hqd ↦
    hw.isWholeTurn k (q := (q.1 - d, q.2)) ((M.isHeightInvariant.mem_iff _ q).1 hq)
      (hqd.imp (fun h ↦ show q.1 - d ≤ 0 by linarith) fun h ↦ show 1 ≤ q.1 - d by linarith)
  refine ⟨M.turningAt hw hends k d, M.mk_turningAt hw hends k d, M.orientation_turningSurface hsm,
    agreeOn_turningSurface_self hsm fun q (hq : q.1 < d) hqc ↦ hwhole q hqc (.inl hq.le),
    agreeOn_turningSurface_self hsm fun q (hq : d + 1 < q.1) hqc ↦ hwhole q hqc (.inr hq.le),
    ⟨hA, hJ, fun q hq ↦ (hMA q hq).1, lt_add_one d, fun q hq hqJ hqs ↦ ?_⟩, fun x hx hxJ ↦ ?_⟩
  · change recombine (rotation2 (weightedTurnAt w k d q)) (M.toSurface.frame q) = _
    have h01 : q.1 ≤ d ∨ d + 1 ≤ q.1 := by simpa only [mem_Ioo, not_and_or, not_lt] using hqs
    rw [(hwhole q ((hMA q hqJ).1.2 hq) h01).rotation2_eq, recombine_one2, (hMA q hqJ).2]
  · rw [seamWinding_of_rotation (χ := fun s ↦ weightedTurnAt w k d ((s, x) : SurfaceSpace))
      ((contDiff_weightedTurnAt hw.1 k d).continuous.comp (Continuous.prodMk_left x))
      (fun s ↦ (hA.mem_iff s ((0 : ℝ), x)).1 hx) fun s ↦ by
        change recombine (rotation2 _) (M.toSurface.frame (s, x)) = _
        rw [(hMA ((s, x) : SurfaceSpace) hxJ).2]]
    simp only [weightedTurnAt, weightedTurn, sub_self, add_sub_cancel_left,
      rotationAngle_of_nonpos (k := k) (le_refl (((0 : ℝ), x) : SurfaceSpace).1),
      rotationAngle_of_one_le (k := k) (le_refl (((1 : ℝ), x) : SurfaceSpace).1), h1 x hx hxJ]
    field_simp
    ring

end FramedBordism

end CobordismLow
