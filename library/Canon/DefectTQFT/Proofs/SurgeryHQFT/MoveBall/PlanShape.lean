/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ColumnBands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegPath

/-!
# The column of a plan

The five positions of a plan have their coupons at the heights of five bands.  The column of the
plan reads in each band by the form of its position and leans there so that near the coupon of
the cell it sees the horizontal part of the model only, with the coupon upright in the plane of
the centres.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.IsTurning`: the column exists and turns each coupon to run
  from left to right.
* `DefectTQFT.MoveBall.PatternPlan.bands`: the column of the plan.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.read_core`: the reading near a coupon.
* `DefectTQFT.MoveBall.PatternPlan.read_square`: the coupon is an upright rectangle.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace DefectTQFT.MoveBall

/-- The position whose coupon is in a band. -/
def bandPos : Equiv.Perm (Fin 5) where
  toFun := ![2, 4, 0, 1, 3]
  invFun := ![2, 3, 0, 4, 1]
  left_inv := by decide
  right_inv := by decide

theorem middleLevel_bandPos (k : Fin 5) : middleLevel (bandPos k) = bandHeight k := by
  fin_cases k <;> simp [bandPos, middleLevel, bandHeight]

theorem bandHeight_symm (l : Fin 5) : bandHeight (bandPos.symm l) = middleLevel l := by
  rw [← middleLevel_bandPos, Equiv.apply_symm_apply]

/-- The middles of the shadows of the six faces on the boundary of the ball, three below and
three above. -/
def freeSpot : Bool → Fin 3 → ℝ × ℝ
  | false => ![(4 / 3, -7 / 3), (4 / 3, 1 / 3), (-2 / 3, 4 / 3)]
  | true => ![(4 / 3, -1 / 3), (4 / 3, 7 / 3), (-2 / 3, -4 / 3)]

/-- The form at a right angle. -/
def planTurn (g v : ℝ × ℝ) : ℝ :=
  g.2 * v.1 - g.1 * v.2

theorem planTurn_smul (g v : ℝ × ℝ) (c : ℝ) : planTurn g (c • v) = c * planTurn g v := by
  simp [planTurn]
  ring

theorem planTurn_add (g v w : ℝ × ℝ) : planTurn g (v + w) = planTurn g v + planTurn g w := by
  simp [planTurn]
  ring

namespace PatternPlan

variable (plan : PatternPlan)

/-- The plane part of a direction along the coupon at a position. -/
def squareSpread (l : Fin 5) : ℝ × ℝ :=
  cellSpread plan.places (plan.places l) (1, 1, 0)

/-- The plane part of the vertical direction of the model at a position. -/
def upSpread (l : Fin 5) : ℝ × ℝ :=
  cellSpread plan.places (plan.places l) (0, 0, 1)

/-- **A plan turns**: neighbouring forms span no line through zero, each coupon runs from left to
right, and no rate vanishes. -/
structure IsTurning : Prop where
  dir_ne : ∀ k : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
    (1 - t) • plan.across (bandPos k.castSucc) + t • plan.across (bandPos k.succ) ≠ 0
  square_pos : ∀ l, 0 < planForm (plan.across l) (plan.squareSpread l)
  rate_ne : ∀ l, plan.couponRate l ≠ 0

variable {plan} (ht : plan.IsTurning)

/-- **The column of a plan.** -/
def bands : Bands where
  dir k := plan.across (bandPos k)
  dir_ne := ht.dir_ne
  centre k := place (bandPos k) 0
  leanSide k :=
    planForm (plan.across (bandPos k)) (plan.upSpread (bandPos k)) / plan.couponRate (bandPos k)
  leanDepth k :=
    planTurn (plan.across (bandPos k)) (plan.upSpread (bandPos k)) /
      (256 * plan.couponRate (bandPos k))
  slant k :=
    planTurn (plan.across (bandPos k)) (plan.squareSpread (bandPos k)) /
      (8 * planForm (plan.across (bandPos k)) (plan.squareSpread (bandPos k)))
  spot := freeSpot

/-- The direction of the column at the middle level of a position. -/
theorem dirAt_bands (l : Fin 5) : (bands ht).dirAt (middleLevel l) = plan.across l := by
  rw [(bands ht).dirAt_band (k := bandPos.symm l) (by rw [bandHeight_symm, sub_self]; norm_num)]
  simp [bands]

/-- The place from left to right of the middle of a position. -/
def couponPort (l : Fin 5) : ℝ :=
  1 / 2 + planForm (plan.across l) (place l 0 - (4 / 5, 0)) / 32

/-- **Near a coupon the column sees the horizontal part of the model only.** -/
theorem read_core (hc : plan.IsCoreTilt) (hs : plan.IsSlow) (k : Fin 5) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ solid) (hr : radiusSq w ≤ innerRadiusSq) (hz : |w.2.2| ≤ 2 / 5) :
    (bands ht).shape.read (plan.cellSpace k w) =
      (1 / 2 + (planTurn (plan.across (plan.places.symm k))
            (cellSpread plan.places k (w.1, w.2.1, 0)) / 256 -
          planTurn (plan.across (plan.places.symm k)) (plan.squareSpread (plan.places.symm k)) /
              (8 * planForm (plan.across (plan.places.symm k))
                (plan.squareSpread (plan.places.symm k))) *
            (planForm (plan.across (plan.places.symm k))
              (cellSpread plan.places k (w.1, w.2.1, 0)) / 32)) / 50,
        couponPort (plan := plan) (plan.places.symm k) +
          planForm (plan.across (plan.places.symm k))
            (cellSpread plan.places k (w.1, w.2.1, 0)) / 1600,
        2 / 7 * (middleLevel (plan.places.symm k) +
          plan.couponRate (plan.places.symm k) * w.2.2 / 50 - 1 / 4)) := by
  set l := plan.places.symm k with hl
  have hr₀ := ht.rate_ne l
  have hne := (ht.square_pos l).ne'
  have hdz : |plan.couponRate l * w.2.2 / 50| ≤ leanWidth := by
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 50 by norm_num), leanWidth,
      div_le_iff₀ (by norm_num)]
    exact (mul_le_mul (hs l) hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [plan.cellSpace_core k hc hs hw hr, ← hl]
  rw [(bands ht).read_band (k := bandPos.symm l) (by
    rw [bandHeight_symm]; simpa [add_sub_cancel_left] using hdz)]
  simp only [bandHeight_symm, add_sub_cancel_left]
  have hsplit : cellSpread plan.places k w =
      cellSpread plan.places k (w.1, w.2.1, 0) + w.2.2 • plan.upSpread l := by
    rw [upSpread, hl, Equiv.apply_symm_apply, ← cellSpread_smul, ← cellSpread_add]
    congr 1
    ext <;> simp
  have hd := dirAt_bands ht l
  simp only [Bands.aside, Bands.along, Bands.port, hd]
  simp only [bands, Equiv.apply_symm_apply, hsplit, couponPort]
  simp only [planForm, planTurn, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> field_simp <;> ring

/-- The square of the model is in the core. -/
theorem square_core {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    DualModel.square q ∈ solid ∧ radiusSq (DualModel.square q) ≤ innerRadiusSq ∧
      |(DualModel.square q).2.2| ≤ 2 / 5 := by
  obtain ⟨⟨a₀, a₁⟩, b₀, b₁⟩ := hq
  have h0 : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
  have h1 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 / 2 ≤ 1 := by nlinarith
  have hx : |3 / 5 * (q.1 - 1 / 2) * (Real.sqrt 2 / 2)| ≤ 3 / 10 := by
    rw [abs_mul, abs_of_nonneg h0]
    have : |3 / 5 * (q.1 - 1 / 2)| ≤ 3 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
    exact (mul_le_mul this h2 h0 (by norm_num)).trans (by norm_num)
  obtain ⟨x₀, x₁⟩ := abs_le.1 hx
  refine ⟨fun i => ?_, ?_, abs_le.2 ?_⟩
  · fin_cases i <;> simp [DualModel.square, DualModel.bary] <;> linarith
  · simp only [radiusSq, innerRadiusSq, DualModel.square]
    nlinarith [sq_nonneg (q.1 - 1 / 2), sq_nonneg (q.2 - 1 / 2)]
  · simp only [DualModel.square]
    constructor <;> linarith

/-- **A coupon is an upright rectangle in the plane of the centres**, with its place growing
from left to right and its height growing with the rate. -/
theorem read_square (hc : plan.IsCoreTilt) (hs : plan.IsSlow) (k : Fin 5) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    (bands ht).shape.read (plan.cellSpace k (DualModel.square q)) =
      (1 / 2,
        couponPort (plan := plan) (plan.places.symm k) + 3 / 5 * (Real.sqrt 2 / 2) *
          planForm (plan.across (plan.places.symm k)) (plan.squareSpread (plan.places.symm k)) /
            1600 * (q.1 - 1 / 2),
        2 / 7 * (middleLevel (plan.places.symm k) - 1 / 4) +
          plan.couponRate (plan.places.symm k) / 1750 * (q.2 - 1 / 2)) := by
  obtain ⟨h₁, h₂, h₃⟩ := square_core hq
  rw [read_core ht hc hs k h₁ h₂ h₃]
  set l := plan.places.symm k with hl
  have hh : cellSpread plan.places k ((DualModel.square q).1, (DualModel.square q).2.1, 0) =
      (3 / 5 * (q.1 - 1 / 2) * (Real.sqrt 2 / 2)) • plan.squareSpread l := by
    rw [squareSpread, hl, Equiv.apply_symm_apply, ← cellSpread_smul]
    simp [DualModel.square]
  have hne := (ht.square_pos l).ne'
  rw [hh, planForm_smul, planTurn_smul]
  simp only [DualModel.square]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> field_simp <;> ring

end PatternPlan

end DefectTQFT.MoveBall

end
