/-
The coupons on the runs and the corners of their legs.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunHeights

/-!
# The coupons on the runs

The squash carries the upright coupon of a triangle to an upright rectangle at the middle depth,
about the strand on the level of the layer.  A leg starts on its edge as its corner says.

## Main results

* `FurtherProofs.Orbifold.corner_screen`: the corner of a leg in the picture and on the screen.
* `FurtherProofs.Orbifold.RunSetting.box_apply`: the coupon after the squash.
* `FurtherProofs.Orbifold.RunSetting.scaled_zero`: the height at the start of a leg.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir)
open DefectTQFT.DualModel (abs_outward)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- **A corner of the picture on the screen of the pole**: upper where the screen is, counted with
the side of the sheet, and bent where the screen says. -/
theorem corner_screen {C : Type u} {g : ℕ} (T : C) (sl : Fin g → C) (x : RegionIndex g) (c : Bool)
    (j : Fin 4) :
    outward (legCorner x c j).1 * outward c = -outward (twistCorner x.isLeft j).1 ∧
      cornerBent T sl c x (legCorner x c j) = isBent (regionAbove x) x.isLeft j := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;> cases c <;> fin_cases j <;>
    simp [cornerBent, turnBent, legCorner, isBent, isStrand, twistCorner, regionAbove,
      layerPositive, DualModel.isUpper, isRight, outward, regionFactor, regionEmb, regionTri,
      pageFactor, SurgeryHQFT.OpenBook.Stages.rowTable,
      SurgeryHQFT.OpenBook.Stages.rowClockwise]

variable {C : Type u} [Category.{v} C] {g : ℕ} {E : Figure C} {T : C} {sl : Fin g → C}
  {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}
  {P : StraightenedPicture E T sl R N coupon}

namespace RunSetting

variable (S : RunSetting P)

/-- The place across of a point of a coupon from its strand. -/
def couponAcross (x : RegionIndex g) (a : ℝ) : ℝ :=
  |raySlope x| * P.lam x * (3 * Real.sqrt 2 / 5) * (a - 1 / 2)

/-- The coupon is well within the radius about its crossing. -/
theorem abs_couponAcross_le (x : RegionIndex g) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    |couponAcross (P := P) x a| ≤ 9 / 20 * (|raySlope x| * P.lam x) := by
  have hs : Real.sqrt 2 ≤ 3 / 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 : |a - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have h0 : 0 ≤ |raySlope x| * P.lam x := mul_nonneg (abs_nonneg _) (P.lam_pos x).le
  rw [couponAcross, abs_mul, abs_mul, abs_of_nonneg h0,
    abs_of_nonneg (show (0 : ℝ) ≤ 3 * Real.sqrt 2 / 5 by positivity)]
  calc |raySlope x| * P.lam x * (3 * Real.sqrt 2 / 5) * |a - 1 / 2|
      ≤ |raySlope x| * P.lam x * (9 / 10) * (1 / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h0) h2 (abs_nonneg _)
          (mul_nonneg h0 (by norm_num))
    _ = _ := by ring

/-- **A coupon after the squash** is an upright rectangle at the middle depth. -/
theorem box_apply (x : RegionIndex g) (c : Bool) {a : ℝ × ℝ} (ha : a ∈ unitSquare) :
    S.move (straightBox x c (P.lam x) P.p P.q a) = (1 / 2,
      rayPlace (.inl x) + couponAcross (P := P) x a.1,
      1 / 2 + outward c * S.centreLevel x +
        S.ε * (P.q - P.p) * (P.lam x / 10) * (a.2 - 1 / 2)) := by
  obtain ⟨ha₁, ha₂⟩ := ha
  set y := straightBox x c (P.lam x) P.p P.q a
  have hU := abs_couponAcross_le (P := P) x ha₁
  obtain ⟨f₁, f₂, f₃⟩ := S.coupon_fits x
  have hlam := P.lam_pos x
  have hbl : 0 ≤ |raySlope x| * P.lam x := mul_nonneg (abs_nonneg _) hlam.le
  have hy1 : y.1 = (crossingCentre x).1 -
      straightScale (g + 2) * (slitDir.im / 20) * (couponAcross (P := P) x a.1 / raySlope x) := rfl
  have hy2 : y.2.1 = rayPlace (.inl x) + couponAcross (P := P) x a.1 := rfl
  have hdepth : |y.1 - (crossingCentre x).1| ≤ S.ρ := by
    have hs : raySlope x ≠ 0 := fun h => by simpa [h] using (raySlope_pos x).1
    rw [hy1, sub_sub_cancel_left, abs_neg, abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) f₃
    rw [abs_div, div_le_iff₀ (abs_pos.2 hs)]
    nlinarith
  have hρ : S.ρ ≤ P.room := by linarith [S.ρ_room, S.ρ_pos]
  have hρ48 : S.ρ ≤ 1 / 48 := by linarith [S.ρ_turn, P.m_le]
  have hbox : (y.1, y.2.1) ∈ layerBox (layerOf x) S.e := by
    obtain ⟨⟨c₁, c₂⟩, -⟩ := S.centre_box x
    obtain ⟨u₁, u₂⟩ := abs_le.1 hU
    obtain ⟨d₁, d₂⟩ := abs_le.1 hdepth
    have hc : |(crossingCentre x).1 - 1 / 2| = 1 / 16 := by
      rw [show (crossingCentre x).1 - 1 / 2 = -(outward (regionAbove x) / 16) by
        simp [crossingCentre], abs_neg, abs_div, abs_outward]
      norm_num
    refine ⟨?_, S.near_mem x ⟨by linarith [hy2], by linarith [hy2]⟩⟩
    cases hb : regionAbove x <;>
      simp only [crossingCentre, layerOf, layerSide, hb, outward, cond_true, cond_false,
        Bool.false_eq_true, if_false, if_true, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue] at d₁ d₂ ⊢ <;>
      constructor <;> linarith
  have hT : sheetTime c y.2.2 =
      (P.p + P.q) / 2 + outward c * ((P.q - P.p) * (P.lam x / 10) * (a.2 - 1 / 2)) := by
    cases c <;> simp [y, straightBox, sheetTime, outward] <;> ring
  have hband : |runBandTime P.p P.q c y.2.2| ≤ P.lam x / 20 := by
    rw [runBandTime, hT, sub_add_cancel_left, abs_div, abs_neg, abs_mul, abs_outward, one_mul,
      abs_mul, abs_mul, abs_of_pos (sub_pos.2 P.p_lt), abs_of_pos (div_pos hlam (by norm_num))]
    rw [div_le_iff₀ (sub_pos.2 P.p_lt)]
    have h2 : |a.2 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ha₂.1], by linarith [ha₂.2]⟩
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_pos (sub_pos.2 P.p_lt) hlam).le]
  have hmem : sheetTime c y.2.2 ∈ Icc P.p P.q :=
    (abs_runBandTime_le P.p_lt c _).1 (hband.trans (by linarith))
  have hplace : |y.2.1 - rayPlace (.inl x)| ≤ 3 / 2 * P.room := by
    rw [hy2, add_sub_cancel_left]
    linarith [S.coupon_room x, P.room_pos]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [show S.move = S.motion 1 from rfl, S.run.coupon x c y hbox hdepth
      (by rw [hy2, add_sub_cancel_left]; linarith) (hband.trans (by linarith)), hy1, hy2]
    ring
  · rw [show S.move = S.motion 1 from rfl, (S.run.place _ y hbox).1]
    exact hy2
  · have h := S.run.level (layerOf x) c y hbox hmem
    rw [hT, bandLevel, (S.flat_about x hplace).2, show S.motion 1 = S.move from rfl] at h
    rw [centreLevel, bandLevel]
    have hc : outward c * outward c = 1 := by cases c <;> simp [outward]
    have e := half_add_sheetTime c (S.move y).2.2
    simp only
    linear_combination outward c * h - e + (S.ε * (P.q - P.p) * (P.lam x / 10) * (a.2 - 1 / 2)) * hc

/-- **At its start a leg is at the height of its edge of the coupon.** -/
theorem scaled_zero (x : RegionIndex g) (c : Bool) (j : Fin 4) :
    |P.across x c j 0 - rayPlace (.inl x)| < P.room ∧
      S.scaled x c j 0 = outward (twistCorner x.isLeft j).1 * (P.lam x / 20) := by
  obtain ⟨a, ha, e⟩ := P.leg_start x c j
  set b : ℝ := if (legCorner x c j).1 then 1 else 0 with hb
  have hb' : b - 1 / 2 = outward (legCorner x c j).1 / 2 := by
    rw [hb]
    rcases Bool.eq_false_or_eq_true (legCorner x c j).1 with h | h <;> rw [h] <;>
      norm_num [outward]
  have hmem : ((a, b) : ℝ × ℝ) ∈ unitSquare := by
    refine ⟨Ioo_subset_Icc_self ha, ?_⟩
    cases hk : (legCorner x c j).1 <;> simp [hb, hk]
  refine ⟨?_, ?_⟩
  · rw [StraightenedPicture.across, e]
    show |rayPlace (.inl x) + couponAcross (P := P) x a - rayPlace (.inl x)| < P.room
    rw [add_sub_cancel_left]
    have h0 : 0 ≤ |raySlope x| * P.lam x := mul_nonneg (abs_nonneg _) (P.lam_pos x).le
    linarith [abs_couponAcross_le (P := P) x (Ioo_subset_Icc_self ha), S.coupon_room x]
  · rw [scaled, height, leg, Function.comp_apply, e, S.box_apply x c hmem]
    have hk := (corner_screen T sl x c j).1
    simp only [sheetTime, hb']
    rw [div_eq_iff S.unit_pos.ne']
    have hc : outward c * outward c = 1 := by cases c <;> simp [outward]
    linear_combination (-(S.centreLevel x)) * hc -
      (S.ε * (P.q - P.p) * (P.lam x / 20)) * hk

end RunSetting

end FurtherProofs.Orbifold

end
