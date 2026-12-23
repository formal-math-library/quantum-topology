import Canon.HigherFusion.Ribbon.Proofs.BeadPictures
import Canon.HigherFusion.Ribbon.Proofs.BeadShrink
import Canon.HigherFusion.Ribbon.Proofs.SpreadRescale
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Spread tubes with beads through pictures

Rescalings of spread tubes keep colours, heights and zones.  With the straight homotopy of the
height to its step and of the third rows of the frames they join a spread tube with beads to the
spread tube with beads of its picture.

## Main definitions

* `HigherFusion.Rescaling.beadResult`: a rescaled spread tube with beads.
* `HigherFusion.BeadSpreadSimplex.stepping`: the height on the way to its step.
* `HigherFusion.BeadSpreadSimplex.mixing`: the frames on the way to other third rows.

## Main results

* `HigherFusion.fibreHomotopic_spreadInto_intoSpread`
-/

open CategoryTheory Simplicial Opposite HigherBord Set MonoidalCategory CartesianMonoidalCategory
open scoped ContDiff Matrix Topology

noncomputable section

namespace HigherFusion

/-- The straight way of a width to a sixteenth that keeps the zones. -/
def stepWidth (u w : ℝ) : ℝ :=
  (1 - u) * (1 - u / 2) * w + u / 16

/-- The logarithm of the width on the way. -/
def stepLog (u L : ℝ) : ℝ :=
  Real.log ((stepWidth u (zoneWidth L))⁻¹ - 8)

/-- The width on the way is positive and below an eighth. -/
theorem stepWidth_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (L : ℝ) :
    stepWidth u (zoneWidth L) ∈ Ioo (0 : ℝ) 8⁻¹ := by
  have h₀ := zoneWidth_pos L
  have h₁ := zoneWidth_lt L
  have h₂ : (1 - u) * (1 - u / 2) ≤ 1 - u :=
    mul_le_of_le_one_right (sub_nonneg.2 hu.2) (by linarith [hu.1])
  have h₃ : 0 ≤ (1 - u) * (1 - u / 2) :=
    mul_nonneg (sub_nonneg.2 hu.2) (by linarith [hu.2])
  refine ⟨?_, ?_⟩ <;> rw [stepWidth]
  · rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      linarith
    · linarith [mul_nonneg h₃ h₀.le]
  · have h₄ : (1 - u) * (1 - u / 2) * zoneWidth L ≤ (1 - u) * 8⁻¹ :=
      mul_le_mul h₂ h₁.le h₀.le (sub_nonneg.2 hu.2)
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      linarith
    · linarith

/-- The width with the logarithm on the way. -/
theorem zoneWidth_stepLog {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (L : ℝ) :
    zoneWidth (stepLog u L) = stepWidth u (zoneWidth L) := by
  obtain ⟨h₀, h₁⟩ := stepWidth_mem hu L
  have h : 8 < (stepWidth u (zoneWidth L))⁻¹ := by
    rw [← inv_inv (8 : ℝ)]
    exact inv_strictAnti₀ h₀ h₁
  rw [zoneWidth, stepLog, Real.exp_log (sub_pos.2 h), add_sub_cancel, inv_inv]

variable {J : Cell} {len : Fin 3 → ℕ} {S : Type} {c p q : ℕ}

namespace Rescaling

variable {a : BeadSpreadSimplex S c J p} (r : Rescaling a.toFramedSpreadSimplex)

/-- The rescaled spread tube with the colour, height and zones. -/
def beadResult : BeadSpreadSimplex S c J p where
  toFramedSpreadSimplex := r.result
  rot_eq := a.rot_eq
  colour := colourOn r.W a.colour
  height := r.W.indicator a.height
  zoneRate := a.zoneRate
  isBeadTube := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x hx => indicator_of_notMem hx _,
      (a.isBeadTube.smooth_height.mono fun v hv => r.subset hv).congr
        fun v hv => indicator_of_mem (show spaceRetract v ∈ r.W from hv) _,
      a.isBeadTube.smooth_rate, fun x hx hle j hj hz => ?_⟩
    · by_cases hx : x ∈ r.W
      · have h : colourOn r.W a.colour x = a.colour x := colourOn_of_mem _ hx
        exact iff_of_true (h ▸ (a.isBeadTube.isSome_iff x).2 (r.subset hx)) hx
      · have h : colourOn r.W a.colour x = none := colourOn_of_notMem _ hx
        exact iff_of_false (by simp [h]) hx
    · have hx' : x ∈ r.W := hx
      filter_upwards [r.isOpen.mem_nhds hx', a.isBeadTube.colour_eventually x (r.subset hx')]
        with y hy hy'
      rw [colourOn_of_mem _ hy, colourOn_of_mem _ hx', hy']
    · have hx' : x ∈ r.W := hx
      have hh : r.W.indicator a.height x = a.height x := indicator_of_mem hx' _
      rw [hh] at hz
      obtain ⟨hs, hpos⟩ := a.isBeadTube.zone x (r.subset hx') (r.norm_le hx' hle) j hj hz
      refine ⟨hs, fun t ht => ?_⟩
      let b := r.power x.2 + t * (1 - r.power x.2)
      have hb : b ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg (r.power_mem _).1
        (mul_nonneg ht.1 (sub_nonneg.2 (r.power_mem _).2)),
        by nlinarith [(r.power_mem x.2).2, ht.2]⟩
      have e : sliceDeriv r.coord x - (t • sliceDeriv r.log x).smulRight (r.coord x) =
          Real.exp (-(r.power x.2 * a.δ x)) •
            (sliceDeriv a.φ x - (b • sliceDeriv a.δ x).smulRight (a.φ x)) := by
        refine ContinuousLinearMap.ext fun v => ?_
        simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
        rw [r.sliceDeriv_coord hx', r.sliceDeriv_log (a.isSpreadTube.subset (r.subset hx')).1,
          show r.coord x = _ from indicator_of_mem (s := r.W) hx' _]
        module
      refine lt_of_lt_of_eq ?_ (congrArg₂ (fun (D : (Fin 3 → ℝ) →L[ℝ] ℝ) R => D (rowCross R))
        (sliceDeriv_indicator r.isOpen a.height hx') e).symm
      rw [rowCross_smul, map_smul, smul_eq_mul]
      exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (hpos b hb)

/-- Restricted rescalings give restricted results. -/
theorem beadResult_restrict (α : Fin (q + 1) →o Fin (p + 1))
    (r' : Rescaling (a.restrict α).toFramedSpreadSimplex)
    (h : r'.result = r.result.restrict α) : r'.beadResult = r.beadResult.restrict α := by
  have hW : r'.W = overParam α ⁻¹' r.W := congrArg (fun s => s.W) h
  refine BeadSpreadSimplex.ext' h ?_ ?_ rfl
  · change colourOn r'.W (a.colour ∘ overParam α) = colourOn r.W a.colour ∘ overParam α
    rw [hW, colourOn_comp]
  · funext x
    change r'.W.indicator (a.height ∘ overParam α) x = r.W.indicator a.height (overParam α x)
    rw [hW]
    exact indicator_comp_right (overParam α)

end Rescaling

namespace BeadSpreadSimplex

/-- Colours and heights are those on the set. -/
theorem colourOn_W (a : BeadSpreadSimplex S c J p) : colourOn a.W a.colour = a.colour := by
  funext x
  by_cases hx : x ∈ a.W
  · exact colourOn_of_mem _ hx
  · rw [colourOn_of_notMem _ hx]
    exact (Option.not_isSome_iff_eq_none.1 fun h => hx ((a.isBeadTube.isSome_iff x).1 h)).symm

/-- The height is that on the set. -/
theorem indicator_W (a : BeadSpreadSimplex S c J p) : a.W.indicator a.height = a.height := by
  funext x
  by_cases hx : x ∈ a.W
  · exact indicator_of_mem hx _
  · exact (indicator_of_notMem hx _).trans (a.isBeadTube.height_eq_zero x hx).symm

variable (a : BeadSpreadSimplex (GapColour len) (len 2) J p)

/-- The height at the share `u` of the way to its step. -/
def stepHeight (u : ExtSimplex p → ℝ) : SpacePoint p → ℝ :=
  a.W.indicator fun x => (1 - u x.2) * a.height x + u x.2 * ((a.pictureHeight x + 2) / 4)

/-- The height on the way to its step, with the zones on the way to the width a sixteenth. -/
def stepping (β : (Δ[1] : SSet.{0}) _⦋p⦌) : BeadSpreadSimplex (GapColour len) (len 2) J p where
  toFramedSpreadSimplex := a.toFramedSpreadSimplex
  rot_eq := a.rot_eq
  colour := a.colour
  height := a.stepHeight (clock β)
  zoneRate t s := stepLog (clock β s) (a.zoneRate t s)
  isBeadTube := by
    have hu : ∀ s, clock β s ∈ Icc (0 : ℝ) 1 := fun s => ⟨clock_nonneg β s, clock_le_one β s⟩
    have hcv : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (p + 1) → ℝ) =>
        clock β (spaceRetract v).2 := (contDiff_clock β).comp contDiff_snd
    refine ⟨a.isBeadTube.isSome_iff, a.isBeadTube.colour_eventually,
      fun x hx => indicator_of_notMem hx _, ?_, ?_,
      fun x hx hle j hj hz => ?_⟩
    · exact (((contDiffOn_const.sub hcv.contDiffOn).mul a.isBeadTube.smooth_height).add
        (hcv.contDiffOn.mul ((a.contDiffOn_pictureHeight.add contDiffOn_const).div_const 4))).congr
          fun v hv => indicator_of_mem (show spaceRetract v ∈ a.W from hv) _
    · have hc : ContDiff ℝ ∞ fun v : ℝ × (Fin (p + 1) → ℝ) => clock β (retractToSimplex v.2) :=
        (contDiff_clock β).comp contDiff_snd
      have hg : ContDiff ℝ ∞ fun v : ℝ × (Fin (p + 1) → ℝ) =>
          zoneWidth (a.zoneRate v.1 (retractToSimplex v.2)) :=
        (contDiff_const.add a.isBeadTube.smooth_rate.exp).inv
          fun v => (add_pos (by norm_num : (0 : ℝ) < 8) (Real.exp_pos _)).ne'
      have h₀ := fun v : ℝ × (Fin (p + 1) → ℝ) => (stepWidth_mem (hu (retractToSimplex v.2))
        (a.zoneRate v.1 (retractToSimplex v.2))).1
      have h8 : ∀ v : ℝ × (Fin (p + 1) → ℝ), (8 : ℝ) < (stepWidth (clock β (retractToSimplex v.2))
          (zoneWidth (a.zoneRate v.1 (retractToSimplex v.2))))⁻¹ := fun v => by
        rw [← inv_inv (8 : ℝ)]
        exact inv_strictAnti₀ (h₀ v) (stepWidth_mem (hu _) _).2
      exact ((((((contDiff_const.sub hc).mul (contDiff_const.sub (hc.div_const 2))).mul hg).add
        (hc.div_const 16)).inv fun v => (h₀ v).ne').sub contDiff_const).log
          fun v => (sub_pos.2 (h8 v)).ne'
    · have hh : a.stepHeight (clock β) x = _ := indicator_of_mem hx _
      replace hz : abs (a.stepHeight (clock β) x - ((j : ℝ) + 1 / 2)) ≤
          zoneWidth (stepLog (clock β x.2) (a.zoneLog x)) := hz
      rw [zoneWidth_stepLog (hu x.2), hh, show (a.pictureHeight x + 2) / 4 =
        zoneStep (len 2) (zoneWidth (a.zoneLog x)) (a.height x) by
          change (4 * zoneStep (len 2) (zoneWidth (a.zoneLog x)) (a.height x) - 2 + 2) / 4 = _
          ring] at hz
      have hw₀ := zoneWidth_pos (a.zoneLog x)
      have hw₁ : zoneWidth (a.zoneLog x) ≤ 1 / 2 := by
        linarith [zoneWidth_lt (a.zoneLog x)]
      obtain ⟨hu₀, hu₁⟩ := hu x.2
      have hz' : abs (a.height x - ((j : ℝ) + 1 / 2)) ≤ zoneWidth (a.zoneLog x) :=
        (abs_sub_le_of_homotopy_zoneStep hw₀ hw₁ hu₀ hu₁ hj hz).trans
          (mul_le_of_le_one_left hw₀.le (by linarith))
      obtain ⟨hs, hpos⟩ := a.isBeadTube.zone x hx hle j hj hz'
      have hg := deriv_homotopy_zoneStep_pos hw₀ hw₁ hu₀ hu₁ hj hz
      rw [(hasDerivAt_homotopy_zoneStep _ _ _ _).deriv] at hg
      refine ⟨hs, fun t ht => ?_⟩
      have hd : sliceDeriv (a.stepHeight (clock β)) x = (1 - clock β x.2 + clock β x.2 *
          deriv (zoneStep (len 2) (zoneWidth (a.zoneLog x))) (a.height x)) •
            sliceDeriv a.height x := by
        have h₁ : HasFDerivAt (fun y => a.height (y, x.2)) (sliceDeriv a.height x) x.1 :=
          (hasFDerivAt_slice_of_contDiffOn a.isSpreadTube.isOpen a.isBeadTube.smooth_height
            hx).differentiableAt.hasFDerivAt
        have h₂ : HasFDerivAt (fun y => a.pictureHeight (y, x.2))
            (sliceDeriv a.pictureHeight x) x.1 :=
          (hasFDerivAt_slice_of_contDiffOn a.isSpreadTube.isOpen a.contDiffOn_pictureHeight
            hx).differentiableAt.hasFDerivAt
        have h₃ := (h₁.const_mul (1 - clock β x.2)).fun_add
          ((((h₂.add_const (2 : ℝ)).mul_const (4 : ℝ)⁻¹)).const_mul (clock β x.2))
        refine (sliceDeriv_indicator a.isSpreadTube.isOpen _ hx).trans (h₃.fderiv.trans ?_)
        rw [a.sliceDeriv_pictureHeight_of_not_inSlab hx hs]
        module
      refine lt_of_lt_of_eq ?_ (congrArg (fun D : (Fin 3 → ℝ) →L[ℝ] ℝ => D _) hd).symm
      exact mul_pos hg (hpos t ht)

/-- Stepping commutes with restriction. -/
theorem stepping_restrict (α : Fin (q + 1) →o Fin (p + 1)) (β : (Δ[1] : SSet.{0}) _⦋p⦌) :
    (a.restrict α).stepping ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) =
      (a.stepping β).restrict α := by
  refine BeadSpreadSimplex.ext' rfl rfl ?_ ?_
  · funext x
    refine Eq.trans ?_ (indicator_comp_right (M := ℝ) (s := a.W) (overParam α) (g := fun x =>
      (1 - clock β x.2) * a.height x + clock β x.2 * ((a.pictureHeight x + 2) / 4)) (x := x))
    change (a.restrict α).stepHeight
      (clock ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β)) x = _
    unfold stepHeight
    rw [a.pictureHeight_restrict α]
    change (overParam α ⁻¹' a.W).indicator (fun y => (1 - clock
        ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) y.2) * a.height (overParam α y) +
      clock ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) y.2 *
        ((a.pictureHeight (overParam α y) + 2) / 4)) x = _
    refine congrFun (congrArg (indicator (M := ℝ) (overParam α ⁻¹' a.W)) (funext fun y => ?_)) x
    exact congrArg (fun u => (1 - u) * a.height (overParam α y) +
      u * ((a.pictureHeight (overParam α y) + 2) / 4)) (clock_map α β y.2)
  · exact funext fun t => funext fun s => congrArg
      (fun u => stepLog u (a.zoneRate t (ExtSimplex.map α s))) (clock_map α β s)

/-- Without stepping a spread tube with beads is kept. -/
theorem stepping_start : a.stepping (SSet.stdSimplex.const 1 0 (op ⦋p⦌)) = a := by
  refine BeadSpreadSimplex.ext' rfl rfl ?_ ?_
  · refine Eq.trans ?_ a.indicator_W
    exact congrArg (indicator a.W) (funext fun x => by simp [clock_const_zero])
  · funext t s
    change stepLog _ _ = _
    have h := zoneWidth_stepLog (u := 0) ⟨le_rfl, zero_le_one⟩ (a.zoneRate t s)
    simp only [stepWidth, zoneWidth, sub_zero, zero_div, add_zero, one_mul, inv_inj,
      add_right_inj, Real.exp_eq_exp] at h
    rw [clock_const_zero]
    exact h

/-- The zones at the end of stepping have the width a sixteenth. -/
theorem stepLog_one (L : ℝ) : stepLog 1 L = Real.log 8 := by
  norm_num [stepLog, stepWidth]

/-- The frames at the share of the way to other frames with the same plane rows. -/
def mixFrame (a : BeadSpreadSimplex S c J p)
    (G : SpacePoint p → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) (u : ExtSimplex p → ℝ)
    (x : SpacePoint p) (t : unitInterval) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - u x.2) • a.frame x t + u x.2 • G x t

/-- A spread tube with beads with its frames mixed with others with the same plane rows. -/
def mixing (a : BeadSpreadSimplex S c J p)
    (G : SpacePoint p → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)
    (hG : IsFrameOn a.W a.rot G (sliceDeriv a.φ))
    (hrows : ∀ x ∈ a.W, ∀ t, planeRows (G x t) = planeRows (a.frame x t))
    (β : (Δ[1] : SSet.{0}) _⦋p⦌) : BeadSpreadSimplex S c J p where
  toFramedSpreadSimplex :=
    { toSpreadSimplex := a.toSpreadSimplex
      rot := a.rot
      frame := a.mixFrame G (clock β)
      isFrame := by
        have hp : ∀ x ∈ a.W, ∀ t, planeRows (a.mixFrame G (clock β) x t) =
            planeRows (a.frame x t) := fun x hx t => by
          refine ContinuousLinearMap.ext fun v => funext fun i => ?_
          have h := congrFun (DFunLike.congr_fun (hrows x hx t) v) i
          rw [planeRows_apply, planeRows_apply] at h
          simp only [mixFrame, planeRows_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]
          ring
        refine ⟨fun x hx t => by simp [mixFrame, hG.eq_zero x hx t, a.isFrame.eq_zero x hx t],
          ?_, fun x hx t => ?_, fun x hx => ?_, fun x hx => ?_⟩
        · have hc : Continuous fun z : SpacePoint p × unitInterval => clock β z.1.2 :=
            (continuous_clock β).comp' (continuous_snd.comp' continuous_fst)
          exact ((continuous_const.sub hc).continuousOn.smul a.isFrame.continuousOn).add
            (hc.continuousOn.smul hG.continuousOn)
        · have h₁ := a.isFrame.det_pos x hx t
          have h₂ := hG.det_pos x hx t
          rw [← frameMatrix_planeRows (a.frame x t), det_frameMatrix] at h₁
          rw [← frameMatrix_planeRows (G x t), det_frameMatrix, hrows x hx t] at h₂
          rw [← frameMatrix_planeRows (a.mixFrame G (clock β) x t), det_frameMatrix, hp x hx t,
            show a.mixFrame G (clock β) x t 2 = (1 - clock β x.2) • a.frame x t 2 +
              clock β x.2 • G x t 2 from rfl,
            add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          rcases (clock_le_one β x.2).lt_or_eq with h | h
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) h₁)
              (mul_nonneg (clock_nonneg β _) h₂.le)
          · rw [h, sub_self, zero_mul, zero_add, one_mul]
            exact h₂
        · rw [mixFrame, a.isFrame.frame_one x hx, hG.frame_one x hx, ← add_smul, sub_add_cancel,
            one_smul]
        · rw [hp x hx]
          exact a.isFrame.rows x hx }
  rot_eq := a.rot_eq
  colour := a.colour
  height := a.height
  zoneRate := a.zoneRate
  isBeadTube := a.isBeadTube

/-- Without mixing a spread tube with beads is kept. -/
theorem mixing_start (a : BeadSpreadSimplex S c J p)
    (G : SpacePoint p → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)
    (hG : IsFrameOn a.W a.rot G (sliceDeriv a.φ))
    (hrows : ∀ x ∈ a.W, ∀ t, planeRows (G x t) = planeRows (a.frame x t)) :
    a.mixing G hG hrows (SSet.stdSimplex.const 1 0 (op ⦋p⦌)) = a := by
  refine BeadSpreadSimplex.ext' (FramedSpreadSimplex.ext' rfl rfl ?_) rfl rfl rfl
  funext x t
  change (1 - clock (SSet.stdSimplex.const 1 0 (op ⦋p⦌)) x.2) • a.frame x t +
    clock (SSet.stdSimplex.const 1 0 (op ⦋p⦌)) x.2 • G x t = _
  rw [clock_const_zero, sub_zero, one_smul, zero_smul, add_zero]

/-- Rescaled to the points within the radius with the height stepped all the way. -/
def stepped : BeadSpreadSimplex (GapColour len) (len 2) J p :=
  (a.toFramedSpreadSimplex.stretching (SSet.stdSimplex.const 1 1 (op ⦋p⦌))).beadResult.stepping
    (SSet.stdSimplex.const 1 1 (op ⦋p⦌))

/-- The frames of the spread tube of the picture. -/
def pictureThird : SpacePoint p → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  a.toInto.toBeadSpread.frame

/-- The framed spread tube of the stepped one is that of the picture into the point. -/
theorem stepped_framed : a.stepped.toFramedSpreadSimplex = a.toPicture.toFramedSpread :=
  stretching_end J a.toFramedSpreadSimplex

/-- The map of the picture. -/
theorem toInto_ψ {x : SpacePoint p} (hx : x ∈ a.inside) :
    a.toInto.picture.tube.ψ x = ![centreOf (a.colour x) 0 + a.isSpreadTube.toTubeMap.ψ x 0,
      centreOf (a.colour x) 1 + a.isSpreadTube.toTubeMap.ψ x 1, a.pictureHeight x] := by
  change gapMap a.isSpreadTube.toTubeMap a.colour a.pictureHeight x = _
  exact indicator_of_mem hx _

/-- The gap of the picture is the colour. -/
theorem inGap_toInto {x : SpacePoint p} (hx : x ∈ a.inside) {σ : GapColour len}
    (hσ : a.colour x = some σ) : InGap σ (a.toInto.picture.tube.ψ x) := by
  obtain ⟨h0, h1, -, -⟩ :=
    mem_tubeSpace_pointCell.1 (a.isSpreadTube.toTubeMap.mapsTo x hx)
  have he := a.toInto_ψ hx
  intro i
  rw [he, hσ]
  fin_cases i
  · simpa [centreOf] using h0
  · simpa [centreOf] using h1

/-- The spread tube of the picture and the stepped one are one but for the frames. -/
theorem stepped_spread :
    a.toInto.toBeadSpread.toSpreadSimplex = a.stepped.toSpreadSimplex ∧
      a.toInto.toBeadSpread.rot = a.stepped.rot ∧
      a.toInto.toBeadSpread.colour = a.stepped.colour ∧
      a.toInto.toBeadSpread.height = a.stepped.height ∧
      a.toInto.toBeadSpread.zoneRate = a.stepped.zoneRate := by
  have hU : a.toInto.fold.picture.tube.U = a.toPicture.picture.tube.U :=
    a.toInto.fold_U.trans a.isGapHeight.tube_U
  refine ⟨?_, a.toInto.toBeadSpread.rot_eq.trans a.stepped.rot_eq.symm, ?_, ?_, ?_⟩
  · rw [show a.stepped.toSpreadSimplex = a.toPicture.toFramedSpread.toSpreadSimplex from
      congrArg (fun s => s.toSpreadSimplex) a.stepped_framed]
    refine SpreadSimplex.ext' rfl hU (funext fun x => ?_) rfl
    change normalPart a.toInto.fold.picture.tube x = normalPart a.toPicture.picture.tube x
    by_cases hx : x ∈ a.inside
    · obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 ((a.isBeadTube.isSome_iff x).2 hx.1)
      have he := a.toInto_ψ hx
      funext i
      refine (congrFun (a.toInto.fold_ψ hx (a.inGap_toInto hx hσ)) i.castSucc).trans ?_
      change _ = a.isSpreadTube.toTubeMap.ψ x i.castSucc
      rw [he, hσ]
      fin_cases i <;> simp [centreOf]
    · funext i
      exact (congrFun (a.toInto.fold.picture.tube.eq_zero x
        (fun h => hx ((Set.ext_iff.1 a.toInto.fold_U x).1 h))) i.castSucc).trans
          (congrFun (a.toPicture.picture.tube.eq_zero x hx) i.castSucc).symm
  · funext x
    change a.toInto.colour x = colourOn a.inside a.colour x
    by_cases hx : x ∈ a.inside
    · obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 ((a.isBeadTube.isSome_iff x).2 hx.1)
      rw [colourOn_of_mem _ hx, hσ]
      exact a.toInto.colour_of_inGap hx (a.inGap_toInto hx hσ)
    · exact (colourOn_of_notMem _ hx).trans (colourOn_of_notMem _ hx).symm
  · funext x
    let r := a.toFramedSpreadSimplex.stretching (SSet.stdSimplex.const 1 1 (op ⦋p⦌))
    change a.toInto.height x = a.inside.indicator (fun y =>
      (1 - clock (SSet.stdSimplex.const 1 1 (op ⦋p⦌)) y.2) * r.beadResult.height y +
        clock (SSet.stdSimplex.const 1 1 (op ⦋p⦌)) y.2 *
          ((r.beadResult.pictureHeight y + 2) / 4)) x
    by_cases hx : x ∈ a.inside
    · rw [indicator_of_mem hx]
      have h₁ : a.toInto.height x = a.pictureHeight x / 4 + 1 / 2 :=
        (indicator_of_mem hx _).trans (congrArg (fun z : Fin 3 → ℝ => z 2 / 4 + 1 / 2)
          (a.toInto_ψ hx))
      have h₂ : r.beadResult.pictureHeight x = a.pictureHeight x :=
        congrArg (fun z => 4 * zoneStep (len 2) (zoneWidth (a.zoneLog x)) z - 2)
          (indicator_of_mem hx _)
      rw [h₁, h₂, clock_const_one]
      ring
    · exact (indicator_of_notMem hx _).trans (indicator_of_notMem hx _).symm
  · funext t s
    exact (stepLog_one _).symm.trans
      (congrArg (fun u => stepLog u (a.zoneRate t s)) (clock_const_one (p := p) s).symm)

/-- The frames of the picture frame the stepped spread tube. -/
theorem isFrameOn_pictureThird :
    IsFrameOn a.stepped.W a.stepped.rot a.pictureThird (sliceDeriv a.stepped.φ) := by
  obtain ⟨h₁, h₂, -⟩ := a.stepped_spread
  rw [← h₂, show a.stepped.W = a.toInto.toBeadSpread.W from
      (congrArg (fun s => s.W) h₁).symm,
    show a.stepped.φ = a.toInto.toBeadSpread.φ from (congrArg (fun s => s.φ) h₁).symm]
  exact a.toInto.toBeadSpread.isFrame

/-- The plane rows of the frames of the picture. -/
theorem planeRows_pictureThird {x : SpacePoint p} (hx : x ∈ a.stepped.W) (t : unitInterval) :
    planeRows (a.pictureThird x t) = planeRows (a.stepped.frame x t) := by
  have hx' : x ∈ a.inside := hx
  have e₂ : a.stepped.frame x t = pushThird (a.pictureFrame x t) (1 - (t : ℝ)) :=
    (congrArg (fun s : FramedSpreadSimplex J p => s.frame x t) a.stepped_framed).trans
      (congrFun (indicator_of_mem (s := a.inside) hx' a.toPicture.pushedFrame) t)
  have e₁ : a.pictureThird x t = pushThird (a.toInto.fold.picture.frame x t) (1 - (t : ℝ)) :=
    congrFun (indicator_of_mem ((Set.ext_iff.1 a.toInto.fold_U x).2 hx')
      a.toInto.fold.pushedFrame) t
  rw [e₁, e₂, planeRows_pushThird, planeRows_pushThird, a.toInto.fold_frame hx' t,
    show a.toInto.picture.frame x t = addThird (a.pictureFrame x t)
      (slideBack 1 (t : ℝ) • rowOf (sliceDeriv a.pictureHeight x)) from
        congrFun (indicator_of_mem (s := a.inside) hx' fun y (t : unitInterval) =>
          addThird (a.pictureFrame y t)
            (slideBack 1 (t : ℝ) • rowOf (sliceDeriv a.pictureHeight y))) t]
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  rw [planeRows_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    show planeRows (a.pictureFrame x t) v i =
      planeRows (addThird (a.pictureFrame x t)
        (slideBack 1 (t : ℝ) • rowOf (sliceDeriv a.pictureHeight x))) v i by
      rw [addThird, planeRows_frameMatrix], planeRows_apply]
  fin_cases i <;> simp

end BeadSpreadSimplex

variable (J)

/-- The homotopy of shrinking spread tubes with beads. -/
def beadShrinking : beadSpreadSSet S c J ⊗ Δ[1] ⟶ beadSpreadSSet S c J where
  app _ := TypeCat.ofHom fun z =>
    (FramedSpreadSimplex.shrinking (BeadSpreadSimplex.toFramedSpreadSimplex z.1) z.2).beadResult
  naturality _ _ f := by
    ext z : 3
    exact Rescaling.beadResult_restrict _ f.unop.toOrderHom _ (ConcreteCategory.congr_hom
      ((shrinkingHomotopy J).naturality f)
        ((BeadSpreadSimplex.toFramedSpreadSimplex z.1, z.2) :
          (framedSpreadSSet J ⊗ Δ[1] : SSet.{0}).obj _))

/-- The homotopy of stretching spread tubes with beads. -/
def beadStretching : beadSpreadSSet S c J ⊗ Δ[1] ⟶ beadSpreadSSet S c J where
  app _ := TypeCat.ofHom fun z =>
    (FramedSpreadSimplex.stretching (BeadSpreadSimplex.toFramedSpreadSimplex z.1) z.2).beadResult
  naturality _ _ f := by
    ext z : 3
    exact Rescaling.beadResult_restrict _ f.unop.toOrderHom _ (ConcreteCategory.congr_hom
      ((stretchingHomotopy J).naturality f)
        ((BeadSpreadSimplex.toFramedSpreadSimplex z.1, z.2) :
          (framedSpreadSSet J ⊗ Δ[1] : SSet.{0}).obj _))

/-- Stretching at a vertex of the interval commutes with restriction. -/
theorem stretching_const_restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : BeadSpreadSimplex S c J p) (i : Fin 2) :
    ((a.restrict α).toFramedSpreadSimplex.stretching
        (SSet.stdSimplex.const 1 i (op ⦋q⦌))).beadResult =
      (a.toFramedSpreadSimplex.stretching
        (SSet.stdSimplex.const 1 i (op ⦋p⦌))).beadResult.restrict α :=
  ConcreteCategory.congr_hom ((beadStretching (S := S) (c := c) J).naturality
    (SimplexCategory.mkHom α).op)
      ((a, SSet.stdSimplex.const 1 i (op ⦋p⦌)) :
        (beadSpreadSSet S c J ⊗ Δ[1] : SSet.{0}).obj (op ⦋p⦌))

/-- The homotopy of stepping the height of a fully stretched spread tube with beads. -/
def beadStepping : beadSpreadSSet (GapColour len) (len 2) J ⊗ Δ[1] ⟶
    beadSpreadSSet (GapColour len) (len 2) J where
  app L := TypeCat.ofHom fun z =>
    (FramedSpreadSimplex.stretching (BeadSpreadSimplex.toFramedSpreadSimplex z.1)
      (SSet.stdSimplex.const 1 1 (op ⦋L.unop.len⦌))).beadResult.stepping z.2
  naturality _ _ f := by
    ext z : 3
    exact (congrArg (fun b : BeadSpreadSimplex (GapColour len) (len 2) J _ => b.stepping _)
      (stretching_const_restrict J f.unop.toOrderHom z.1 1)).trans
        (BeadSpreadSimplex.stepping_restrict _ f.unop.toOrderHom z.2)

/-- The stepped spread tube commutes with restriction. -/
theorem stepped_restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : BeadSpreadSimplex (GapColour len) (len 2) J p) :
    (a.restrict α).stepped = a.stepped.restrict α :=
  ConcreteCategory.congr_hom ((beadStepping (len := len) J).naturality
    (SimplexCategory.mkHom α).op)
      ((a, SSet.stdSimplex.const 1 1 (op ⦋p⦌)) :
        (beadSpreadSSet (GapColour len) (len 2) J ⊗ Δ[1] : SSet.{0}).obj (op ⦋p⦌))

/-- The homotopy of mixing the third rows with those of the picture. -/
def beadMixing : beadSpreadSSet (GapColour len) (len 2) J ⊗ Δ[1] ⟶
    beadSpreadSSet (GapColour len) (len 2) J where
  app _ := TypeCat.ofHom fun z => BeadSpreadSimplex.mixing (BeadSpreadSimplex.stepped z.1)
    (BeadSpreadSimplex.pictureThird z.1) (BeadSpreadSimplex.isFrameOn_pictureThird z.1)
    (fun _ hx t => BeadSpreadSimplex.planeRows_pictureThird z.1 hx t) z.2
  naturality _ _ f := by
    ext z : 3
    have h := stepped_restrict J f.unop.toOrderHom z.1
    refine BeadSpreadSimplex.ext' (FramedSpreadSimplex.ext'
      (congrArg (fun b => b.toSpreadSimplex) h :) (congrArg (fun b => b.rot) h :) ?_)
      (congrArg BeadSpreadSimplex.colour h :) (congrArg BeadSpreadSimplex.height h :)
      (congrArg BeadSpreadSimplex.zoneRate h :)
    funext x t
    have h₁ : (BeadSpreadSimplex.restrict f.unop.toOrderHom z.1).stepped.frame x t =
        (BeadSpreadSimplex.stepped z.1).frame (overParam f.unop.toOrderHom x) t :=
      congrArg (fun b => b.frame x t) h
    have h₂ : (BeadSpreadSimplex.restrict f.unop.toOrderHom z.1).pictureThird x t =
        BeadSpreadSimplex.pictureThird z.1 (overParam f.unop.toOrderHom x) t :=
      congrArg (fun b => b.frame x t)
        ((congrArg IntoSimplex.toBeadSpread
          (BeadSpreadSimplex.toInto_restrict z.1 f.unop.toOrderHom)).trans
            ((BeadSpreadSimplex.toInto z.1).toBeadSpread_restrict f.unop.toOrderHom))
    have h₃ := congrArg₂ (fun A B : Matrix (Fin 3) (Fin 3) ℝ =>
      (1 - clock z.2 (ExtSimplex.map f.unop.toOrderHom x.2)) • A +
        clock z.2 (ExtSimplex.map f.unop.toOrderHom x.2) • B) h₁ h₂
    refine Eq.trans ?_ h₃
    exact congrArg (fun u : ℝ =>
      (1 - u) • (BeadSpreadSimplex.restrict f.unop.toOrderHom z.1).stepped.frame x t +
        u • (BeadSpreadSimplex.restrict f.unop.toOrderHom z.1).pictureThird x t)
      (clock_map f.unop.toOrderHom z.2 x.2)

/-- **Through pictures, spread tubes with beads are homotopic to themselves over the
parameters.** -/
theorem fibreHomotopic_spreadInto_intoSpread :
    FibreHomotopic (beadSpreadProj (GapColour len) (len 2) J)
      (beadSpreadProj (GapColour len) (len 2) J) (spreadInto J len ≫ intoSpread J len)
      (𝟙 (beadSpreadSSet (GapColour len) (len 2) J)) := by
  refine .symm _ _ (.trans _ (SSet.ι₁ ≫ beadShrinking J) _
    (.rel _ _ ⟨beadShrinking J, rfl, ?_, rfl⟩) (.trans _ (SSet.ι₁ ≫ beadStretching J) _
      (.rel _ _ ⟨beadStretching J, rfl, ?_, rfl⟩) (.trans _ (SSet.ι₁ ≫ beadStepping J) _
        (.rel _ _ ⟨beadStepping J, rfl, ?_, rfl⟩)
        (.rel _ _ ⟨beadMixing J, rfl, ?_, ?_⟩))))
  · ext L a : 4
    have h := shrinking_start J a.toFramedSpreadSimplex
    have hW := congrArg (fun s => s.W) h
    exact BeadSpreadSimplex.ext' h
      ((congrArg (fun W => colourOn W a.colour) hW).trans a.colourOn_W)
      ((congrArg (fun W => Set.indicator W a.height) hW).trans a.indicator_W) rfl
  · ext L a : 4
    have h := (shrinking_end J a.toFramedSpreadSimplex).symm
    have hW := congrArg (fun s => s.W) h
    exact BeadSpreadSimplex.ext' h (congrArg (fun W => colourOn W a.colour) hW)
      (congrArg (fun W => Set.indicator W a.height) hW) rfl
  · ext L a : 4
    let b := (FramedSpreadSimplex.stretching (BeadSpreadSimplex.toFramedSpreadSimplex a)
      (SSet.stdSimplex.const 1 1 (op ⦋L.unop.len⦌))).beadResult
    have h₀ : (SSet.ι₀ ≫ beadStepping J).app L a =
        b.stepping (SSet.stdSimplex.const 1 0 (op ⦋L.unop.len⦌)) := rfl
    have h₁ : (SSet.ι₁ ≫ beadStretching J).app L a = b := rfl
    exact h₀.trans (b.stepping_start.trans h₁.symm)
  · ext L a : 4
    exact BeadSpreadSimplex.mixing_start (BeadSpreadSimplex.stepped a)
      (BeadSpreadSimplex.pictureThird a) (BeadSpreadSimplex.isFrameOn_pictureThird a)
      (fun _ hx t => BeadSpreadSimplex.planeRows_pictureThird a hx t)
  · ext L a : 4
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := a.stepped_spread
    refine BeadSpreadSimplex.ext' (FramedSpreadSimplex.ext' h₁.symm h₂.symm ?_) h₃.symm h₄.symm
      h₅.symm
    funext x t
    change (1 - clock (SSet.stdSimplex.const 1 1 (op ⦋L.unop.len⦌)) x.2) • a.stepped.frame x t +
      clock (SSet.stdSimplex.const 1 1 (op ⦋L.unop.len⦌)) x.2 • a.pictureThird x t = _
    rw [clock_const_one, sub_self, one_smul, zero_smul, zero_add]
    rfl

end HigherFusion

end
