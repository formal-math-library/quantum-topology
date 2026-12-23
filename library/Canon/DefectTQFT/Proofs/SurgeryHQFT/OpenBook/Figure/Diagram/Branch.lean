/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Rays
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# A leg continued to a level

The leg of a spider and the strand of its face up to a level make one smooth framed curve on the
unit interval: it runs as the leg up to a depth within the straightened collar, then changes
smoothly to run along the strand linearly in time.  Its framing near the level is a given multiple
of the framing of the strand.

## Main definitions

* `Cell.branchTime`, `Cell.branch`, `Cell.branchFraming`: the curve.

## Main results

* `Cell.contDiff_branch`, `Cell.branch_eventually_level`, `Cell.linearIndependent_branch`.
* `Cell.curveFigureOn_branch`: its figure is the leg and the strand up to the level.
-/

open Set Filter Function CategoryTheory RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ} {C : Type u} [Category.{v} C]

/-- A point of the last axis. -/
def axisPoint (s : ℝ) : ℝ × ℝ × ℝ :=
  (0, 0, s)

/-- The depth at a face of a point of a leg near it. -/
def legDepth (t : ℝ) : ℝ :=
  17 / 20 * (1 - t)

/-- The parameter of a leg at which it passes to the strand: within the depth `δ`. -/
def legCut (δ : ℝ) : ℝ :=
  1 - 10 / 17 * min δ (17 / 200)

/-- The share of the linear time along a leg continued to a level. -/
def levelShare (δ t : ℝ) : ℝ :=
  Real.smoothTransition ((4 * t - 2 - 2 * legCut δ) / (1 - legCut δ))

/-- The time of a leg continued to the level `L`. -/
def branchTime (f : Flip (Vertex n) N) (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F k : ℕ) (j : Fin 4)
    (δ L t : ℝ) : ℝ :=
  (1 - levelShare δ t) * rayTime f S F k j (axisPoint (legDepth t)) +
    levelShare δ t * (L + sense f j / (8 * F) * (1 - t))

/-- **A leg continued to the level `L`.** -/
def branch (c : ℝ → Fin n → ℂ) (f : Flip (Vertex n) N) (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F k : ℕ)
    (j : Fin 4) (δ L t : ℝ) : ℝ × ℝ × ℝ :=
  if t ≤ legCut δ then spider (c ((k + 1 / 2) / F)) f S F k (DualModel.leg j t)
  else laneMap c (faceCorners f j) (axisPoint (branchTime f S F k j δ L t))

/-- Its framing in the coordinates about the strand, `e` times that of the strand at the end. -/
def branchTilt (f : Flip (Vertex n) N) (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F k : ℕ) (j : Fin 4)
    (δ e t : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - levelShare δ t) / 2 + levelShare δ t * e, 0, (1 - levelShare δ t) / 2 *
    fderiv ℝ (rayTime f S F k j) (axisPoint (legDepth t)) (1, 0, 0))

/-- The framing of a leg continued to a level. -/
def branchFraming (c : ℝ → Fin n → ℂ) (f : Flip (Vertex n) N) (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (F k : ℕ) (j : Fin 4) (δ L e t : ℝ) : ℝ × ℝ × ℝ :=
  if t ≤ legCut δ then fderiv ℝ (spider (c ((k + 1 / 2) / F)) f S F k) (DualModel.leg j t)
    (DualModel.legFraming j t)
  else fderiv ℝ (laneMap c (faceCorners f j)) (axisPoint (branchTime f S F k j δ L t))
    (branchTilt f S F k j δ e t)

/-! ### The cut and the share -/

section Share

variable {δ : ℝ} (hδ : 0 < δ)

include hδ

theorem legCut_mem : legCut δ ∈ Ico (19 / 20 : ℝ) 1 := by
  constructor <;> rw [legCut] <;> linarith [min_le_right δ (17 / 200), lt_min hδ
    (show (0 : ℝ) < 17 / 200 by norm_num)]

/-- Beyond the cut a leg is within the collar. -/
theorem legDepth_lt {t : ℝ} (ht : t ∈ Ico (legCut δ) 1) :
    legDepth t ∈ Ioo 0 δ ∧ legDepth t < 17 / 200 ∧ 9 / 10 < t := by
  have hm := lt_min hδ (show (0 : ℝ) < 17 / 200 by norm_num)
  have h₁ := ht.1
  rw [legCut] at h₁
  refine ⟨⟨mul_pos (by norm_num) (sub_pos.2 ht.2), ?_⟩, ?_, ?_⟩
  · rw [legDepth]
    linarith [min_le_left δ (17 / 200)]
  · rw [legDepth]
    linarith [min_le_right δ (17 / 200)]
  · linarith [(legCut_mem hδ).1, ht.1]

theorem levelShare_eq_zero {t : ℝ} (ht : t ≤ (1 + legCut δ) / 2) : levelShare δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [(legCut_mem hδ).2]))

theorem levelShare_eq_one {t : ℝ} (ht : (3 + legCut δ) / 4 ≤ t) : levelShare δ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith [(legCut_mem hδ).2])).2
    (by linarith))

omit hδ in
theorem levelShare_mem (t : ℝ) : levelShare δ t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

omit hδ in
theorem contDiff_levelShare : ContDiff ℝ ∞ (levelShare δ) :=
  Real.smoothTransition.contDiff.comp
    ((((contDiff_const.mul contDiff_id).sub contDiff_const).sub contDiff_const).div_const _)

theorem deriv_levelShare_nonneg (t : ℝ) : 0 ≤ deriv (levelShare δ) t := by
  refine Monotone.deriv_nonneg fun x y h => Real.smoothTransition.monotone ?_
  exact div_le_div_of_nonneg_right (by linarith) (by linarith [(legCut_mem hδ).2])

theorem levelShare_one : levelShare δ 1 = 1 :=
  levelShare_eq_one hδ (by linarith [(legCut_mem hδ).2])

end Share

/-! ### The curve -/

section Branch

variable {c : ℝ → Fin n → ℂ} {f : Flip (Vertex n) N} {r : Ratios} {δ : ℝ}
  {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F k : ℕ} {j : Fin 4} {L e : ℝ}

theorem contDiff_axisPoint : ContDiff ℝ ∞ axisPoint :=
  contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)

theorem hasDerivAt_axisPoint {g : ℝ → ℝ} {g' t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun x => axisPoint (g x)) (g' • (0, 0, 1)) t :=
  ((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h)).congr_deriv
    (by simp)

theorem contDiff_legDepth : ContDiff ℝ ∞ legDepth :=
  contDiff_const.mul (contDiff_const.sub contDiff_id)

theorem hasDerivAt_legDepth (t : ℝ) : HasDerivAt legDepth (-(17 / 20)) t := by
  exact (((hasDerivAt_id' t).const_sub 1).const_mul (17 / 20 : ℝ)).congr_deriv (by norm_num)

theorem contDiff_branchTime (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (branchTime f S F k j δ L) :=
  ((contDiff_const.sub contDiff_levelShare).mul
    ((contDiff_rayTime f hS).comp (contDiff_axisPoint.comp contDiff_legDepth))).add
      (contDiff_levelShare.mul (contDiff_const.add
        (contDiff_const.mul (contDiff_const.sub contDiff_id))))

theorem contDiff_branchTilt (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (branchTilt f S F k j δ e) :=
  (((contDiff_const.sub contDiff_levelShare).div_const _).add
      (contDiff_levelShare.mul contDiff_const)).prodMk (contDiff_const.prodMk
    (((contDiff_const.sub contDiff_levelShare).div_const _).mul
      ((((contDiff_rayTime f hS).fderiv_right (m := ∞) (by simp)).comp
        (contDiff_axisPoint.comp contDiff_legDepth)).clm_apply contDiff_const)))

/-- The coordinates about the strand of the time of the leg, `(1 / 2, 0, ∂W / 2)` being its
framing. -/
def rayTilt (f : Flip (Vertex n) N) (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F k : ℕ) (j : Fin 4) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  (1 / 2, 0, 1 / 2 * fderiv ℝ (rayTime f S F k j) (axisPoint (legDepth t)) (1, 0, 0))

theorem branchTilt_of_le (hδ : 0 < δ) {t : ℝ} (ht : t ≤ (1 + legCut δ) / 2) :
    branchTilt f S F k j δ e t = rayTilt f S F k j t := by
  simp [branchTilt, rayTilt, levelShare_eq_zero hδ ht]

theorem branchTime_of_le (hδ : 0 < δ) {t : ℝ} (ht : t ≤ (1 + legCut δ) / 2) :
    branchTime f S F k j δ L t = rayTime f S F k j (axisPoint (legDepth t)) := by
  simp [branchTime, levelShare_eq_zero hδ ht]

theorem branchTime_one (hδ : 0 < δ) : branchTime f S F k j δ L 1 = L := by
  simp [branchTime, levelShare_one hδ]

variable (hc : ContDiff ℝ ∞ c) (hS : IsStraightening (slope r) δ S) (hF : 0 < F)
  (hcut : IsCut r (flipCorner (c ((k + 1 / 2) / F)) f))
  (hwindow : ∀ t : ℝ, |(F : ℝ) * t - (k + 1 / 2)| ≤ 1 / 10 → c t = c ((k + 1 / 2) / F))

include hc hS hF hcut hwindow

/-- **Within the collar a leg of a spider is the strand.** -/
theorem spider_leg_eq_lane {t : ℝ} (hd : legDepth t ∈ Ioo 0 δ) (hd' : legDepth t ≤ 17 / 200)
    (ht' : 9 / 10 ≤ t) :
    spider (c ((k + 1 / 2) / F)) f S F k (DualModel.leg j t) =
        laneMap c (faceCorners f j) (axisPoint (rayTime f S F k j (axisPoint (legDepth t)))) ∧
      fderiv ℝ (spider (c ((k + 1 / 2) / F)) f S F k) (DualModel.leg j t)
          (DualModel.legFraming j t) =
        fderiv ℝ (laneMap c (faceCorners f j))
          (axisPoint (rayTime f S F k j (axisPoint (legDepth t)))) (rayTilt f S F k j t) := by
  have hev := eventually_spider_ray (j := j) f hS hF hcut hwindow hd hd'
  have hleg : DualModel.leg j t = TetraSystem.faceDiffeo j (axisPoint (legDepth t)) := by
    rw [TetraSystem.faceDiffeo_apply]
    exact TetraSystem.leg_eq_inward (by linarith)
  refine ⟨hleg ▸ hev.self_of_nhds, ?_⟩
  set P := spider (c ((k + 1 / 2) / F)) f S F k
  set G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (z.1, z.2.1, rayTime f S F k j z)
  set z₀ := axisPoint (legDepth t)
  have hP : Differentiable ℝ P :=
    (contDiff_spider _ _ hS.contDiff _ _).differentiable (by simp)
  have hface : Differentiable ℝ (TetraSystem.faceDiffeo j) :=
    (TetraSystem.faceDiffeo j).contMDiff.contDiff.differentiable (by simp)
  have hW := ((contDiff_rayTime (F := F) (k := k) (j := j) f hS.contDiff).differentiable (by simp)
    z₀).hasFDerivAt
  have hG : HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (fderiv ℝ (rayTime f S F k j) z₀))) z₀ :=
    hasFDerivAt_fst.prodMk (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.prodMk hW)
  have hfr : fderiv ℝ (TetraSystem.faceDiffeo j) z₀ (1 / 2, 0, 0) = DualModel.legFraming j t := by
    refine ((hface z₀).hasFDerivAt.hasLineDerivAt _).unique ?_
    have e : (fun x : ℝ => TetraSystem.faceDiffeo j (z₀ + x • (1 / 2, 0, 0))) = fun x =>
        TetraSystem.faceDiffeo j z₀ + x • DualModel.legFraming j t := by
      funext x
      have : DualModel.firstVertex j = j.succAbove 0 ∧
          DualModel.lastVertex j = j.succAbove 2 := by fin_cases j <;> exact ⟨rfl, rfl⟩
      simp only [TetraSystem.faceDiffeo_apply, TetraSystem.inward, z₀, axisPoint,
        DualModel.legFraming_eq ht', this.1, this.2, Prod.smul_mk, Prod.mk_add_mk,
        smul_eq_mul, mul_zero, zero_add, add_zero]
      module
    show HasDerivAt (fun x : ℝ => TetraSystem.faceDiffeo j (z₀ + x • (1 / 2, 0, 0))) _ 0
    rw [e]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _)
  have hd' : fderiv ℝ (P ∘ TetraSystem.faceDiffeo j) z₀ (1 / 2, 0, 0) =
      fderiv ℝ (laneMap c (faceCorners f j) ∘ G) z₀ (1 / 2, 0, 0) :=
    congrArg (fun M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => M (1 / 2, 0, 0)) (hev.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp z₀ (hP _) (hface z₀),
    fderiv_comp z₀ ((contDiff_laneMap hc _).differentiable (by simp) _) hG.differentiableAt,
    hG.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hfr, ← hleg] at hd'
  refine hd'.trans ?_
  have : fderiv ℝ (rayTime f S F k j) z₀ (1 / 2, 0, 0) =
      1 / 2 * fderiv ℝ (rayTime f S F k j) z₀ (1, 0, 0) := by
    rw [← smul_eq_mul, ← map_smul, Prod.smul_mk, Prod.smul_mk]
    simp
  rw [rayTilt, ← this]
  rfl

omit hc hS hF hcut hwindow in
theorem branch_eventually_leg {t : ℝ} (ht : t < legCut δ) :
    branch c f S F k j δ L =ᶠ[𝓝 t] spider (c ((k + 1 / 2) / F)) f S F k ∘ DualModel.leg j ∧
      branchFraming c f S F k j δ L e =ᶠ[𝓝 t] fun s =>
        fderiv ℝ (spider (c ((k + 1 / 2) / F)) f S F k) (DualModel.leg j s)
          (DualModel.legFraming j s) := by
  constructor <;> filter_upwards [eventually_lt_nhds ht] with s hs <;>
    simp [branch, branchFraming, hs.le]

/-- Beyond a little before the cut the curve is along the strand. -/
theorem branch_eventually_lane {t : ℝ} (ht : legCut δ ≤ t) :
    branch c f S F k j δ L =ᶠ[𝓝 t] (fun s =>
        laneMap c (faceCorners f j) (axisPoint (branchTime f S F k j δ L s))) ∧
      branchFraming c f S F k j δ L e =ᶠ[𝓝 t] fun s =>
        fderiv ℝ (laneMap c (faceCorners f j)) (axisPoint (branchTime f S F k j δ L s))
          (branchTilt f S F k j δ e s) := by
  rcases ht.lt_or_eq with h | h
  · constructor <;> filter_upwards [eventually_gt_nhds h] with s hs <;>
      simp [branch, branchFraming, not_le.2 hs]
  subst h
  have hpos := hS.pos
  obtain ⟨hmem₀, hmem₁⟩ := legCut_mem hpos
  have hev : ∀ᶠ s in 𝓝 (legCut δ), s ≤ (1 + legCut δ) / 2 ∧
      (s ≤ legCut δ → legDepth s ∈ Ioo 0 δ ∧ legDepth s < 17 / 200 ∧ 9 / 10 < s) := by
    obtain ⟨h₁, h₂, h₃⟩ := legDepth_lt hpos (left_mem_Ico.2 hmem₁)
    filter_upwards [eventually_le_nhds (show legCut δ < (1 + legCut δ) / 2 by linarith),
      contDiff_legDepth.continuous.continuousAt.eventually_mem (Ioo_mem_nhds h₁.1 h₁.2),
      contDiff_legDepth.continuous.continuousAt.eventually_lt continuousAt_const h₂,
      eventually_gt_nhds h₃] with s a b c' d
    exact ⟨a, fun _ => ⟨b, c', d⟩⟩
  have key : ∀ᶠ s in 𝓝 (legCut δ), s ≤ legCut δ →
      spider (c ((k + 1 / 2) / F)) f S F k (DualModel.leg j s) =
          laneMap c (faceCorners f j) (axisPoint (rayTime f S F k j (axisPoint (legDepth s)))) ∧
        fderiv ℝ (spider (c ((k + 1 / 2) / F)) f S F k) (DualModel.leg j s)
            (DualModel.legFraming j s) =
          fderiv ℝ (laneMap c (faceCorners f j))
            (axisPoint (rayTime f S F k j (axisPoint (legDepth s)))) (rayTilt f S F k j s) := by
    filter_upwards [hev] with s hs hle
    obtain ⟨hd, hd', h9⟩ := hs.2 hle
    exact spider_leg_eq_lane hc hS hF hcut hwindow hd hd'.le h9.le
  constructor <;> filter_upwards [hev, key] with s hs hk <;>
    by_cases hle : s ≤ legCut δ
  · simp only [branch, if_pos hle, branchTime_of_le hpos hs.1, (hk hle).1]
  · simp only [branch, if_neg hle]
  · simp only [branchFraming, if_pos hle, branchTime_of_le hpos hs.1, branchTilt_of_le hpos hs.1,
      (hk hle).2]
  · simp only [branchFraming, if_neg hle]

/-- The curve is smooth. -/
theorem contDiff_branch : ContDiff ℝ ∞ (branch c f S F k j δ L) ∧
    ContDiff ℝ ∞ (branchFraming c f S F k j δ L e) := by
  have hP := contDiff_spider (c ((k + 1 / 2) / F)) f hS.contDiff F k
  have hΛ := contDiff_laneMap hc (faceCorners f j)
  have hθ := contDiff_branchTime (f := f) (F := F) (k := k) (j := j) (δ := δ) (L := L) hS.contDiff
  constructor <;> refine contDiff_iff_contDiffAt.2 fun t => ?_ <;>
    rcases lt_or_ge t (legCut δ) with h | h
  · exact (hP.comp (DualModel.contDiff_leg j)).contDiffAt.congr_of_eventuallyEq
      (branch_eventually_leg (L := L) (e := e) h).1
  · exact (hΛ.comp (contDiff_axisPoint.comp hθ)).contDiffAt.congr_of_eventuallyEq
      (branch_eventually_lane (L := L) (e := e) hc hS hF hcut hwindow h).1
  · exact (((hP.fderiv_right (m := ∞) (by simp)).comp (DualModel.contDiff_leg j)).clm_apply
      (DualModel.contDiff_legFraming j)).contDiffAt.congr_of_eventuallyEq
        (branch_eventually_leg (L := L) (e := e) h).2
  · exact (((hΛ.fderiv_right (m := ∞) (by simp)).comp (contDiff_axisPoint.comp hθ)).clm_apply
      (contDiff_branchTilt hS.contDiff)).contDiffAt.congr_of_eventuallyEq
        (branch_eventually_lane (L := L) (e := e) hc hS hF hcut hwindow h).2

omit hc hF hcut hwindow in
/-- **At the level it runs along the strand linearly in time**, framed `e` times. -/
theorem branch_eventually_level : ∀ᶠ t in 𝓝 (1 : ℝ),
    branch c f S F k j δ L t =
        laneMap c (faceCorners f j) (axisPoint (L + sense f j / (8 * F) * (1 - t))) ∧
      branchFraming c f S F k j δ L e t = fderiv ℝ (laneMap c (faceCorners f j))
        (axisPoint (L + sense f j / (8 * F) * (1 - t))) (e, 0, 0) := by
  have h₁ := (legCut_mem hS.pos).2
  filter_upwards [eventually_ge_nhds (show (3 + legCut δ) / 4 < 1 by linarith)] with t ht
  have hnle : ¬t ≤ legCut δ := by linarith
  have hs := levelShare_eq_one hS.pos ht
  simp [branch, branchFraming, hnle, branchTime, branchTilt, hs]

omit hc hcut hwindow in
/-- The level is reached from the window side: `σ (E - L)` is a margin. -/
theorem deriv_branchTime_neg
    (hgap : 1 / (8 * F) ≤ sense f j * (windowEdge f F k j - L)) {t : ℝ}
    (ht : t ∈ Icc (legCut δ) 1) :
    sense f j * deriv (branchTime f S F k j δ L) t < 0 := by
  set σ := sense f j
  have hF' : (0 : ℝ) < F := Nat.cast_pos.2 hF
  have hσ : σ * σ = 1 := by rw [← abs_mul_abs_self, abs_sense, one_mul]
  set φ := levelShare δ
  set A : ℝ → ℝ := fun x => rayTime f S F k j (axisPoint (legDepth x))
  have hA := ((contDiff_rayTime (F := F) (k := k) (j := j) f hS.contDiff).differentiable (by simp)
    (axisPoint (legDepth t))).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_axisPoint (hasDerivAt_legDepth t))
  have hd : HasDerivAt (branchTime f S F k j δ L)
      (-deriv φ t * A t + (1 - φ t) *
          fderiv ℝ (rayTime f S F k j) (axisPoint (legDepth t)) (-(17 / 20 : ℝ) • (0, 0, 1)) +
        (deriv φ t * (L + σ / (8 * F) * (1 - t)) + φ t * (σ / (8 * F) * -1))) t :=
    ((((contDiff_levelShare (δ := δ)).differentiable (by simp) t).hasDerivAt.const_sub 1).mul
      hA).add (((contDiff_levelShare (δ := δ)).differentiable (by simp) t).hasDerivAt.mul
        ((((hasDerivAt_id' t).const_sub 1).const_mul (σ / (8 * F))).const_add L))
  rw [hd.deriv, map_smul, smul_eq_mul]
  set m := fderiv ℝ (rayTime f S F k j) (axisPoint (legDepth t)) (0, 0, 1)
  obtain ⟨hφ₀, hφ₁⟩ := levelShare_mem (δ := δ) t
  have hφ' := deriv_levelShare_nonneg hS.pos t
  have hv : 0 < 1 / (8 * (F : ℝ)) := by positivity
  rcases ht.2.lt_or_eq with hlt | rfl
  · obtain ⟨hdep, -, -⟩ := legDepth_lt hS.pos ⟨ht.1, hlt⟩
    have hm : 0 < σ * m := sense_mul_fderiv_rayTime_pos f hS hF hdep
    have hA' : A t = windowEdge f F k j +
        MoveBall.rate / 4 * MoveBall.rise (slope r) (f.order.symm j) / F * legDepth t :=
      rayTime_axis f hS ⟨hdep.1.le, hdep.2.le⟩
    have hκ : 0 ≤ MoveBall.rate / 4 * (σ * MoveBall.rise (slope r) (f.order.symm j)) / F *
        legDepth t := by
      have := sense_mul_rise_pos f r j
      have hr : (0 : ℝ) < MoveBall.rate := by norm_num [MoveBall.rate]
      have := hdep.1
      positivity
    have hle : 1 - t ≤ 1 := by linarith [ht.1, (legCut_mem hS.pos).1]
    have hAB : 0 ≤ σ * (A t - (L + σ / (8 * F) * (1 - t))) := by
      have e : σ * (A t - (L + σ / (8 * F) * (1 - t))) = σ * (windowEdge f F k j - L) +
          MoveBall.rate / 4 * (σ * MoveBall.rise (slope r) (f.order.symm j)) / F * legDepth t -
            σ * σ / (8 * F) * (1 - t) := by
        rw [hA']
        ring
      rw [e, hσ]
      linarith [mul_le_of_le_one_right hv.le hle]
    have e : σ * (-deriv φ t * A t + (1 - φ t) * (-(17 / 20) * m) +
        (deriv φ t * (L + σ / (8 * F) * (1 - t)) + φ t * (σ / (8 * F) * -1))) =
        -(deriv φ t * (σ * (A t - (L + σ / (8 * F) * (1 - t))))) -
          17 / 20 * ((1 - φ t) * (σ * m)) - φ t * (1 / (8 * F)) * (σ * σ) := by ring
    rw [e, hσ, mul_one]
    rcases hφ₁.lt_or_eq with h1 | h1
    · linarith [mul_pos (sub_pos.2 h1) hm, mul_nonneg hφ' hAB, mul_nonneg hφ₀ hv.le]
    · have h1' : φ t = 1 := h1
      rw [h1']
      linarith [mul_nonneg hφ' hAB]
  · have h1 : φ 1 = 1 := levelShare_one hS.pos
    have h0 : deriv φ 1 = 0 := by
      have hev : φ =ᶠ[𝓝 1] fun _ => 1 := (eventually_ge_nhds
        (show (3 + legCut δ) / 4 < 1 by linarith [(legCut_mem hS.pos).2])).mono
          fun x hx => levelShare_eq_one hS.pos hx
      rw [hev.deriv_eq, deriv_const]
    rw [h1, h0]
    linear_combination hv - (1 / (8 * (F : ℝ))) * hσ

omit hF hwindow hcut in
/-- Along the strand the velocity is that of the time. -/
theorem deriv_lane_branchTime (t : ℝ) :
    deriv (fun s => laneMap c (faceCorners f j) (axisPoint (branchTime f S F k j δ L s))) t =
      deriv (branchTime f S F k j δ L) t • fderiv ℝ (laneMap c (faceCorners f j))
        (axisPoint (branchTime f S F k j δ L t)) (0, 0, 1) := by
  rw [← map_smul]
  exact (((contDiff_laneMap hc _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_axisPoint (((contDiff_branchTime (f := f) (F := F) (k := k) (j := j) (δ := δ)
      (L := L) hS.contDiff).differentiable (by simp) t).hasDerivAt))).deriv

omit hc hcut hwindow in
/-- The times of the strand passed by the curve. -/
theorem image_branchTime (hgap : 1 / (8 * F) ≤ sense f j * (windowEdge f F k j - L)) :
    branchTime f S F k j δ L '' Icc (legCut δ) 1 = faceSpan f F k j L ∪
      (fun t => rayTime f S F k j (axisPoint (legDepth t))) '' Ico (legCut δ) 1 := by
  obtain ⟨hT₀, hT₁⟩ := legCut_mem hS.pos
  set σ := sense f j with hσdef
  have hσ : σ * σ = 1 := by rw [← abs_mul_abs_self, abs_sense, one_mul]
  set θ := branchTime f S F k j δ L
  set A := fun t => rayTime f S F k j (axisPoint (legDepth t))
  have hcont : Continuous θ := (contDiff_branchTime hS.contDiff).continuous
  have hmono : StrictAntiOn (fun t => σ * θ t) (Icc (legCut δ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_const.mul hcont).continuousOn
      fun t ht => ?_
    rw [interior_Icc] at ht
    rw [deriv_const_mul_field]
    exact deriv_branchTime_neg hS hF hgap (Ioo_subset_Icc_self ht)
  set κ := MoveBall.rate / 4 * (σ * MoveBall.rise (slope r) (f.order.symm j)) / F * (17 / 20)
  have hκ : 0 < κ := by
    have := sense_mul_rise_pos f r j
    have hr : (0 : ℝ) < MoveBall.rate := by norm_num [MoveBall.rate]
    have hF' : (0 : ℝ) < F := Nat.cast_pos.2 hF
    positivity
  set E := windowEdge f F k j
  have hA : ∀ t ∈ Icc (legCut δ) 1, σ * A t = σ * E + κ * (1 - t) := fun t ht => by
    have hd : legDepth t ∈ Icc 0 δ := by
      rcases ht.2.lt_or_eq with h | rfl
      · exact Ioo_subset_Icc_self (legDepth_lt hS.pos ⟨ht.1, h⟩).1
      · simp [legDepth, hS.pos.le]
    show σ * rayTime f S F k j (0, 0, legDepth t) = _
    rw [rayTime_axis f hS hd]
    simp only [legDepth, κ, E]
    ring
  have hθ₀ : θ (legCut δ) = A (legCut δ) := branchTime_of_le hS.pos (by linarith)
  have hθ₁ : θ 1 = L := branchTime_one hS.pos
  have hθ : (fun t => σ * θ t) '' Icc (legCut δ) 1 =
      Icc (σ * L) (σ * A (legCut δ)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      rw [← hθ₀, ← hθ₁]
      exact ⟨hmono.antitoneOn ht (right_mem_Icc.2 hT₁.le) ht.2,
        hmono.antitoneOn (left_mem_Icc.2 hT₁.le) ht ht.1⟩
    · rw [← hθ₀, ← hθ₁]
      exact intermediate_value_Icc' hT₁.le (continuous_const.mul hcont).continuousOn
  have hAim : (fun t => σ * A t) '' Ico (legCut δ) 1 = Ioc (σ * E) (σ * A (legCut δ)) := by
    ext y
    rw [hA _ (left_mem_Icc.2 hT₁.le)]
    constructor
    · rintro ⟨t, ht, rfl⟩
      show σ * A t ∈ _
      rw [hA t (Ico_subset_Icc_self ht)]
      exact ⟨by linarith [mul_pos hκ (sub_pos.2 ht.2)],
        by linarith [mul_le_mul_of_nonneg_left ht.1 hκ.le]⟩
    · rintro ⟨h₁, h₂⟩
      have hy : (y - σ * E) / κ ∈ Ioc (0 : ℝ) (1 - legCut δ) :=
        ⟨div_pos (sub_pos.2 h₁) hκ, (div_le_iff₀ hκ).2 (by linarith)⟩
      refine ⟨1 - (y - σ * E) / κ, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
      show σ * A _ = y
      rw [hA _ ⟨by linarith [hy.2], by linarith [hy.1]⟩]
      field_simp
      ring
  have hlev : σ * L ≤ σ * E := by
    have : 0 < 1 / (8 * (F : ℝ)) := by
      have : (0 : ℝ) < F := Nat.cast_pos.2 hF
      positivity
    linarith [hgap]
  have hEA : σ * E ≤ σ * A (legCut δ) := by
    rw [hA _ (left_mem_Icc.2 hT₁.le)]
    linarith [mul_nonneg hκ.le (sub_nonneg.2 hT₁.le)]
  have key := congrArg (fun B => (fun x => σ * x) '' B)
    (hθ.trans ((Icc_union_Ioc_eq_Icc hlev hEA).symm.trans (congrArg _ hAim.symm)))
  simp only [image_union, image_image, ← mul_assoc, hσ, one_mul] at key
  rw [key]
  congr 1
  rw [faceSpan, ← hσdef]
  rcases sense_eq_or f j with h | h <;> rw [← hσdef] at h <;> rw [h]
  · simp [E]
  · rw [if_neg (by norm_num)]
    simp [E]

/-- The framing is nowhere along the curve. -/
theorem linearIndependent_branch
    (hgap : 1 / (8 * F) ≤ sense f j * (windowEdge f F k j - L)) (he : 0 < e)
    (hleg : ∀ t ∈ Ico (0 : ℝ) 1, Injective
      (fderiv ℝ (spider (c ((k + 1 / 2) / F)) f S F k) (DualModel.leg j t)))
    (hlane : ∀ t ∈ Icc (legCut δ) 1, Injective
      (fderiv ℝ (laneMap c (faceCorners f j)) (axisPoint (branchTime f S F k j δ L t))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (branch c f S F k j δ L) t,
      branchFraming c f S F k j δ L e t] := by
  obtain ⟨hT₀, hT₁⟩ := legCut_mem hS.pos
  rcases lt_or_ge t (legCut δ) with h | h
  · obtain ⟨h₁, h₂⟩ := branch_eventually_leg (c := c) (f := f) (S := S) (F := F) (k := k)
      (j := j) (L := L) (e := e) h
    rw [h₁.deriv_eq, h₂.self_of_nhds, fderiv_comp_deriv t
      ((contDiff_spider _ _ hS.contDiff _ _).differentiable (by simp) _)
      ((DualModel.contDiff_leg j).differentiable (by simp) _)]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact LinearIndependent.pair_iff.1 (DualModel.linearIndependent_legFraming j ht) a b
      (hleg t ⟨ht.1, by linarith⟩ (hab.trans (map_zero _).symm))
  · obtain ⟨h₁, h₂⟩ := branch_eventually_lane (L := L) (e := e) hc hS hF hcut hwindow h
    rw [h₁.deriv_eq, h₂.self_of_nhds, deriv_lane_branchTime hc hS]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [smul_smul, ← map_smul, ← map_smul, ← map_add] at hab
    have hv := hlane t ⟨h, ht.2⟩ (hab.trans (map_zero _).symm)
    simp only [branchTilt, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, zero_add,
      mul_one, Prod.mk_eq_zero] at hv
    obtain ⟨hφ₀, hφ₁⟩ := levelShare_mem (δ := δ) t
    have hpos : 0 < (1 - levelShare δ t) / 2 + levelShare δ t * e := by
      rcases hφ₀.lt_or_eq with h0 | h0
      · linarith [mul_pos h0 he]
      · rw [← h0]; norm_num
    have hb := (mul_eq_zero.1 hv.1).resolve_right hpos.ne'
    refine ⟨?_, hb⟩
    have hd : deriv (branchTime f S F k j δ L) t ≠ 0 :=
      right_ne_zero_of_mul (deriv_branchTime_neg hS hF hgap ⟨h, ht.2⟩).ne
    exact (mul_eq_zero.1 (show a * deriv (branchTime f S F k j δ L) t = 0 by
      simpa [hb] using hv.2.2)).resolve_right hd

omit hS hF hcut hwindow in
/-- The curve from the cut on is the stretch of the strand at its times. -/
theorem curveFigureOn_axisTime {I : Set ℝ} {γ ν : ℝ → ℝ × ℝ × ℝ} {θ : ℝ → ℝ}
    {T : ℝ → ℝ × ℝ × ℝ} (σ : ℝ) (X : C) (hθ : Differentiable ℝ θ)
    (hγ : ∀ t ∈ I, γ =ᶠ[𝓝 t] fun s => laneMap c (faceCorners f j) (axisPoint (θ s)))
    (hν : ∀ t ∈ I, ν t = fderiv ℝ (laneMap c (faceCorners f j)) (axisPoint (θ t)) (T t))
    (hT : ∀ t ∈ I, 0 < (T t).1 ∧ (T t).2.1 = 0)
    (hneg : ∀ t ∈ I, sense f j * deriv θ t < 0) :
    curveFigureOn I γ ν σ X = Figure.map (laneMap c (faceCorners f j))
      (axisFigure (θ '' I) (-σ * sense f j) X) := by
  set Λ := laneMap c (faceCorners f j)
  have hΛ : Differentiable ℝ Λ := (contDiff_laneMap hc _).differentiable (by simp)
  have hσ : sense f j * sense f j = 1 := by rw [← abs_mul_abs_self, abs_sense, one_mul]
  have hd : ∀ t ∈ I, deriv γ t = deriv θ t • fderiv ℝ Λ (axisPoint (θ t)) (0, 0, 1) :=
    fun t ht => by
      rw [(hγ t ht).deriv_eq, ← map_smul]
      exact ((hΛ _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_axisPoint (hθ t).hasDerivAt)).deriv
  refine Prod.ext (Set.ext fun z => ?_) (by simp [Figure.map, axisFigure_snd])
  simp only [curveFigureOn, Figure.map, mem_image, mem_axisFigure, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, a, ha, b, hb, e', rfl⟩
    obtain ⟨h₁, h₂⟩ := hT t ht
    refine ⟨_, ⟨θ t, ⟨t, ht, rfl⟩, a * -(sense f j * deriv θ t), mul_pos ha
      (neg_pos.2 (hneg t ht)), b * (T t).1, mul_pos hb h₁, b * (T t).2.2 + e' * deriv θ t, rfl⟩, ?_⟩
    have hsplit : fderiv ℝ Λ (axisPoint (θ t)) (T t) =
        (T t).1 • fderiv ℝ Λ (axisPoint (θ t)) (1, 0, 0) +
          (T t).2.2 • fderiv ℝ Λ (axisPoint (θ t)) (0, 0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg _ (Prod.ext (by simp) (Prod.ext (by simp [h₂]) (by simp)))
    rw [(hγ t ht).self_of_nhds, hν t ht, hd t ht]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [map_smul, smul_smul, axisPoint]
      congr 1
      linear_combination (a * deriv θ t * σ) * hσ
    · simp only [map_add, map_smul, hsplit, smul_add, smul_smul]
      simp only [axisPoint]
      module
  · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, a, ha, b, hb, e', rfl⟩, rfl⟩
    obtain ⟨h₁, h₂⟩ := hT t ht
    have hθ' : deriv θ t ≠ 0 := right_ne_zero_of_mul (hneg t ht).ne
    refine ⟨t, ht, a / -(sense f j * deriv θ t), div_pos ha (neg_pos.2 (hneg t ht)),
      b / (T t).1, div_pos hb h₁, (e' - b / (T t).1 * (T t).2.2) / deriv θ t, ?_⟩
    have hsplit : fderiv ℝ Λ (axisPoint (θ t)) (T t) =
        (T t).1 • fderiv ℝ Λ (axisPoint (θ t)) (1, 0, 0) +
          (T t).2.2 • fderiv ℝ Λ (axisPoint (θ t)) (0, 0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg _ (Prod.ext (by simp) (Prod.ext (by simp [h₂]) (by simp)))
    rw [(hγ t ht).self_of_nhds, hν t ht, hd t ht]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [map_smul, smul_smul, axisPoint]
      congr 1
      have hne := (neg_pos.2 (hneg t ht)).ne'
      have e : deriv θ t / -(sense f j * deriv θ t) = -sense f j := by
        rw [div_eq_iff hne]
        linear_combination -deriv θ t * hσ
      linear_combination (-(a * σ)) * e
    · simp only [map_add, map_smul, hsplit, smul_add, smul_smul]
      rw [div_mul_cancel₀ _ h₁.ne', div_mul_cancel₀ _ hθ']
      simp only [axisPoint]
      module

/-- **The figure of the curve** is the leg and the strand of the face up to the level. -/
theorem curveFigureOn_branch (σ : ℝ) (X : C) (he : 0 < e)
    (hgap : 1 / (8 * F) ≤ sense f j * (windowEdge f F k j - L)) :
    curveFigureOn (Icc 0 1) (branch c f S F k j δ L) (branchFraming c f S F k j δ L e) σ X =
      (curveFigureOn (Ico 0 1) (DualModel.leg j) (DualModel.legFraming j) σ X).map
          (spider (c ((k + 1 / 2) / F)) f S F k) ⊔
        Figure.map (laneMap c (faceCorners f j))
          (axisFigure (faceSpan f F k j L) (-σ * sense f j) X) := by
  obtain ⟨hT₀, hT₁⟩ := legCut_mem hS.pos
  set P := spider (c ((k + 1 / 2) / F)) f S F k
  have hP : Differentiable ℝ P := (contDiff_spider _ _ hS.contDiff _ _).differentiable (by simp)
  have hl : Differentiable ℝ (DualModel.leg j) :=
    (DualModel.contDiff_leg j).differentiable (by simp)
  rw [← Ico_union_Icc_eq_Icc (show (0 : ℝ) ≤ legCut δ by linarith) hT₁.le, curveFigureOn_union,
    ← Ico_union_Ico_eq_Ico (show (0 : ℝ) ≤ legCut δ by linarith) hT₁.le, curveFigureOn_union,
    Figure.map_sup, curveFigureOn_map hP hl, curveFigureOn_map hP hl, sup_assoc]
  refine congrArg₂ (· ⊔ ·) ?_ ?_
  · refine Prod.ext (Set.ext fun z => exists_congr fun t => and_congr_right fun ht => ?_) rfl
    obtain ⟨h₁, h₂⟩ := branch_eventually_leg (c := c) (f := f) (S := S) (F := F) (k := k)
      (j := j) (L := L) (e := e) ht.2
    rw [h₁.self_of_nhds, h₁.deriv_eq, h₂.self_of_nhds]
  · rw [curveFigureOn_axisTime hc σ X ((contDiff_branchTime hS.contDiff).differentiable (by simp))
        (fun t ht => (branch_eventually_lane (L := L) (e := e) hc hS hF hcut hwindow ht.1).1)
        (fun t ht => (branch_eventually_lane (L := L) (e := e)
          hc hS hF hcut hwindow ht.1).2.self_of_nhds)
        (fun t ht => ⟨?_, rfl⟩) (fun t ht => deriv_branchTime_neg hS hF hgap ht),
      image_branchTime hS hF hgap, axisFigure_union, Figure.map_sup, sup_comm]
    · congr 1
      symm
      have hcollar : ∀ t ∈ Ico (legCut δ) 1, ∀ᶠ s in 𝓝 t,
          (legDepth s ∈ Ioo 0 δ ∧ legDepth s ≤ 17 / 200) ∧ 9 / 10 ≤ s := fun t ht => by
        obtain ⟨h₁, h₂, h₃⟩ := legDepth_lt hS.pos ht
        filter_upwards [contDiff_legDepth.continuous.continuousAt.eventually_mem
            (Ioo_mem_nhds h₁.1 h₁.2),
          contDiff_legDepth.continuous.continuousAt.eventually_lt continuousAt_const h₂,
          eventually_ge_nhds h₃] with s a b c'
        exact ⟨⟨a, b.le⟩, c'⟩
      refine curveFigureOn_axisTime hc σ X (T := rayTilt f S F k j) ?_ (fun t ht => ?_)
        (fun t ht => ?_) (fun t _ => ⟨by simp [rayTilt], rfl⟩) (fun t ht => ?_)
      · exact ((contDiff_rayTime f hS.contDiff).comp
          (contDiff_axisPoint.comp contDiff_legDepth)).differentiable (by simp)
      · exact (hcollar t ht).mono fun s hs =>
          (spider_leg_eq_lane hc hS hF hcut hwindow hs.1.1 hs.1.2 hs.2).1
      · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (hcollar t ht).self_of_nhds
        exact (spider_leg_eq_lane hc hS hF hcut hwindow h₁ h₂ h₃).2
      · have hd := ((contDiff_rayTime (F := F) (k := k) (j := j) f hS.contDiff).differentiable
          (by simp) (axisPoint (legDepth t))).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_axisPoint (hasDerivAt_legDepth t))
        rw [show deriv (fun t => rayTime f S F k j (axisPoint (legDepth t))) t = _ from hd.deriv,
          map_smul, smul_eq_mul]
        have := sense_mul_fderiv_rayTime_pos f hS hF (j := j) (k := k) (legDepth_lt hS.pos ht).1
        rw [show ∀ a b : ℝ, a * (-(17 / 20) * b) = -(17 / 20) * (a * b) by intros; ring]
        exact mul_neg_of_neg_of_pos (by norm_num) this
    · obtain ⟨hφ₀, hφ₁⟩ := levelShare_mem (δ := δ) t
      show 0 < (1 - levelShare δ t) / 2 + levelShare δ t * e
      rcases hφ₀.lt_or_eq with h0 | h0
      · linarith [mul_pos h0 he]
      · rw [← h0]; norm_num

end Branch

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
