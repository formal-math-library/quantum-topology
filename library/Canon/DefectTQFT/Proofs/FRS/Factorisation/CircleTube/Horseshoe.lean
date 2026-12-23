/-
The chart of the resolution of a handle: a slab bent along the upper arc of the core of the tube.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.CubeModel
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.RibbonGraph.AxisGerm
import Canon.Lemmas.Skein.RibbonFlatten
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The horseshoe in the tube

Points of the slab are `(η, x, z)`; points of the tube are `(u, a, b)`, an angle along the core
and a point of the disc, positive as `(u, a, -b)`.  The chart is a composite of four maps of space,
each with an inverse in closed form: a bend that takes the lower verticals into the bottom, turns
about the verticals of the two poles `x = 0`, `x = π` and of the middle, turns of the planes across
the verticals at the two poles, and the passage to the tube with a half turn of its disc.  So near
the poles and in the middle of the arc it is affine over the slice, and below the slice at the two
poles the verticals of the core are straight and framed by the depth.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.loopChart ε`, `DefectTQFT.FRS.Horseshoe.loopUndo ε`: the chart and
  its inverse.
* `DefectTQFT.FRS.Horseshoe.loopDomain ε`: the slab on which it is used.
* `DefectTQFT.FRS.Horseshoe.columnCoord ε`: the slab in the coordinates of a column.

## Main results

* `DefectTQFT.FRS.Horseshoe.det_loopChart_pos`, `DefectTQFT.FRS.Horseshoe.loopChart_fst_mem`: it
  is a positive chart over less than one turn.
* `DefectTQFT.FRS.Horseshoe.loopChart_upperPole`, `DefectTQFT.FRS.Horseshoe.loopChart_lowerPole`,
  `DefectTQFT.FRS.Horseshoe.loopChart_lowerBottom`,
  `DefectTQFT.FRS.Horseshoe.loopChart_upperBottom`: the chart at the poles and at the bottom.
* `DefectTQFT.FRS.Horseshoe.loopUndo_mem`: it covers the upper arc.
-/

open Set Real RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

/-- `1` near the places of the poles, `0` along the middle of the arc. -/
def bendCutoff (x : ℝ) : ℝ :=
  smoothTransition (2 - 4 * x) + smoothTransition (4 * (x - π) + 2)

/-- The bend which takes the lower verticals into the bottom, at the scale `ε`. -/
def bendStep (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - ε * cubeDepth (p.2.2 / ε), p.2.1, p.2.2 - (p.1 - ε * cubeDepth (p.2.2 / ε)) *
    lowerWeight ((p.1 - ε * cubeDepth (p.2.2 / ε)) / ε) * bendCutoff p.2.1)

/-- The inverse of the bend. -/
def bendUndo (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + ε * cubeDepth ((p.2.2 + p.1 * lowerWeight (p.1 / ε) * bendCutoff p.2.1) / ε), p.2.1,
    p.2.2 + p.1 * lowerWeight (p.1 / ε) * bendCutoff p.2.1)

/-- A turn of the planes of constant first coordinate about `(c, 0)`, by the angle `φ` times the
weight `ρ` of the squared radius. -/
def discTurn (c : ℝ) (φ ρ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, (planeSpin (φ p.1 * ρ ((p.2.1 - c) ^ 2 + p.2.2 ^ 2)) (p.2.1 - c, p.2.2)).1 + c,
    (planeSpin (φ p.1 * ρ ((p.2.1 - c) ^ 2 + p.2.2 ^ 2)) (p.2.1 - c, p.2.2)).2)

/-- The quarter turn below the slice, used up near it. -/
def poleTurn (ε η : ℝ) : ℝ :=
  -(π / 2) * lowerWeight (η / ε)

/-- The weight of the turns at the poles: `1` up to the radius `ε`, `0` from `2 ε` on. -/
def poleRadius (ε q : ℝ) : ℝ :=
  smoothTransition (2 - q / ε ^ 2)

/-- The weight of the turn in the middle: `1` up to the radius `ε`, `0` from `4 ε` on. -/
def middleRadius (ε q : ℝ) : ℝ :=
  smoothTransition ((4 * ε - √q) / (3 * ε))

/-- Both lower verticals turned, and a quarter turn about the middle of the arc. -/
def turns (ε : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  discTurn 0 (poleTurn ε) (poleRadius ε) ∘ discTurn π (poleTurn ε) (poleRadius ε) ∘
    discTurn (π / 2) (fun _ => π / 2) (middleRadius ε)

/-- The inverse of the turns. -/
def turnsUndo (ε : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius ε) ∘
    discTurn π (fun η => -poleTurn ε η) (poleRadius ε) ∘
    discTurn 0 (fun η => -poleTurn ε η) (poleRadius ε)

/-- The angle of the turns across the verticals: a quarter up to the radius `7/20`, none from
`3/5` on. -/
def spiralTurn (q : ℝ) : ℝ :=
  π / 2 * smoothTransition ((9 / 25 - q) * (80 / 19))

/-- The turn across the vertical at the place `c`, in the sense of `σ`. -/
def spiral (c σ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((planeSpin (σ * spiralTurn ((p.2.1 - c) ^ 2 + p.1 ^ 2)) (p.2.1 - c, p.1)).2,
    (planeSpin (σ * spiralTurn ((p.2.1 - c) ^ 2 + p.1 ^ 2)) (p.2.1 - c, p.1)).1 + c, p.2.2)

/-- The turns across both verticals. -/
def spirals : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  spiral π 1 ∘ spiral 0 (-1)

/-- The inverse of the turns across. -/
def spiralsUndo : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  spiral 0 1 ∘ spiral π (-1)

/-- The half turn of the disc, used up before the middle of the arc. -/
def tubeTurn (x : ℝ) : ℝ :=
  π * smoothTransition ((6 / 5 - x) * (5 / 2))

/-- The passage to the tube. -/
def toTube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (π - p.2.1, planeSpin (tubeTurn p.2.1) (p.2.2, p.1))

/-- The inverse of the passage to the tube. -/
def tubeUndo (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((planeSpin (-tubeTurn (π - p.1)) p.2).2, π - p.1, (planeSpin (-tubeTurn (π - p.1)) p.2).1)

/-- The chart, in `(η, x, z)`. -/
def loopChart (ε : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  toTube ∘ spirals ∘ turns ε ∘ bendStep ε

/-- The inverse of the chart. -/
def loopUndo (ε : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  bendUndo ε ∘ turnsUndo ε ∘ spiralsUndo ∘ tubeUndo

/-- Where the chart is used. -/
def loopDomain (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < 5 / 4 ∧ p.2.1 ∈ Ioo (-(1 / 8)) (π + 1 / 8) ∧ |p.2.2| < ε * 80}

variable {ε : ℝ}

/-! ### The steps and their inverses -/

theorem bendUndo_bendStep (p : ℝ × ℝ × ℝ) : bendUndo ε (bendStep ε p) = p := by
  simp only [bendUndo, bendStep, sub_add_cancel, Prod.mk.eta]

theorem bendStep_bendUndo (p : ℝ × ℝ × ℝ) : bendStep ε (bendUndo ε p) = p := by
  simp only [bendUndo, bendStep, add_sub_cancel_right, Prod.mk.eta]

theorem sq_planeSpin (φ : ℝ) (q : ℝ × ℝ) :
    (planeSpin φ q).1 ^ 2 + (planeSpin φ q).2 ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
  simp only [planeSpin]
  linear_combination (q.1 ^ 2 + q.2 ^ 2) * cos_sq_add_sin_sq φ

theorem planeSpin_zero (q : ℝ × ℝ) : planeSpin 0 q = q := by
  simp [planeSpin]

theorem discTurn_neg (c : ℝ) (φ ρ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    discTurn c (fun η => -φ η) ρ (discTurn c φ ρ p) = p := by
  simp only [discTurn, add_sub_cancel_right, sq_planeSpin, Prod.mk.eta, neg_mul, planeSpin_neg,
    sub_add_cancel]

theorem discTurn_neg' (c : ℝ) (φ ρ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    discTurn c φ ρ (discTurn c (fun η => -φ η) ρ p) = p := by
  simpa using discTurn_neg c (fun η => -φ η) ρ p

theorem turnsUndo_turns (p : ℝ × ℝ × ℝ) : turnsUndo ε (turns ε p) = p := by
  simp only [turnsUndo, turns, Function.comp_apply, discTurn_neg]

theorem turns_turnsUndo (p : ℝ × ℝ × ℝ) : turns ε (turnsUndo ε p) = p := by
  simp only [turnsUndo, turns, Function.comp_apply, discTurn_neg']

theorem spiral_neg (c σ : ℝ) (p : ℝ × ℝ × ℝ) : spiral c (-σ) (spiral c σ p) = p := by
  simp only [spiral, add_sub_cancel_right, sq_planeSpin, Prod.mk.eta, neg_mul, planeSpin_neg,
    sub_add_cancel]

theorem spiralsUndo_spirals (p : ℝ × ℝ × ℝ) : spiralsUndo (spirals p) = p := by
  simp only [spirals, spiralsUndo, Function.comp_apply, spiral_neg]
  simpa using spiral_neg 0 (-1) p

theorem spirals_spiralsUndo (p : ℝ × ℝ × ℝ) : spirals (spiralsUndo p) = p := by
  simp only [spirals, spiralsUndo, Function.comp_apply, spiral_neg]
  simpa using spiral_neg π (-1) p

theorem tubeUndo_toTube (p : ℝ × ℝ × ℝ) : tubeUndo (toTube p) = p := by
  simp only [tubeUndo, toTube, sub_sub_cancel, planeSpin_neg, Prod.mk.eta]

theorem toTube_tubeUndo (p : ℝ × ℝ × ℝ) : toTube (tubeUndo p) = p := by
  simp only [tubeUndo, toTube, Prod.mk.eta, sub_sub_cancel, planeSpin_neg']

theorem loopUndo_loopChart (p : ℝ × ℝ × ℝ) : loopUndo ε (loopChart ε p) = p := by
  simp only [loopUndo, loopChart, Function.comp_apply, tubeUndo_toTube, spiralsUndo_spirals,
    turnsUndo_turns, bendUndo_bendStep]

theorem loopChart_loopUndo (p : ℝ × ℝ × ℝ) : loopChart ε (loopUndo ε p) = p := by
  simp only [loopUndo, loopChart, Function.comp_apply, bendStep_bendUndo, turns_turnsUndo,
    spirals_spiralsUndo, toTube_tubeUndo]

theorem injective_loopChart : Function.Injective (loopChart ε) :=
  Function.LeftInverse.injective loopUndo_loopChart

/-! ### Smoothness -/

theorem contDiff_bendCutoff : ContDiff ℝ ∞ bendCutoff :=
  (smoothTransition.contDiff.comp (by fun_prop)).add (smoothTransition.contDiff.comp (by fun_prop))

theorem contDiff_bendStep : ContDiff ℝ ∞ (bendStep ε) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 - ε * cubeDepth (p.2.2 / ε) :=
    contDiff_fst.sub (contDiff_const.mul (contDiff_cubeDepth.comp (by fun_prop)))
  exact h1.prodMk ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1).prodMk
    ((contDiff_snd.comp contDiff_snd).sub ((h1.mul
      (contDiff_lowerWeight.comp (h1.div_const ε))).mul
        (contDiff_bendCutoff.comp (by fun_prop)))))

theorem contDiff_bendUndo : ContDiff ℝ ∞ (bendUndo ε) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      p.2.2 + p.1 * lowerWeight (p.1 / ε) * bendCutoff p.2.1 :=
    (contDiff_snd.comp contDiff_snd).add
      ((contDiff_fst.mul (contDiff_lowerWeight.comp (by fun_prop))).mul
        (contDiff_bendCutoff.comp (by fun_prop)))
  exact (contDiff_fst.add (contDiff_const.mul (contDiff_cubeDepth.comp (h1.div_const ε)))).prodMk
    ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1).prodMk h1)

theorem contDiff_poleTurn : ContDiff ℝ ∞ (poleTurn ε) :=
  contDiff_const.mul (contDiff_lowerWeight.comp (by fun_prop))

theorem contDiff_poleRadius : ContDiff ℝ ∞ (poleRadius ε) := by
  unfold poleRadius
  exact smoothTransition.contDiff.comp (by fun_prop)

theorem middleRadius_of_le (hε : 0 < ε) {q : ℝ} (hq : q ≤ ε ^ 2) : middleRadius ε q = 1 := by
  have h : √q ≤ ε := (sqrt_le_left hε.le).2 hq
  exact smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

theorem contDiff_middleRadius (hε : 0 < ε) : ContDiff ℝ ∞ (middleRadius ε) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases lt_or_ge q (ε ^ 2) with hq | hq
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hq] with w hw
    exact middleRadius_of_le hε (le_of_lt hw)
  · exact smoothTransition.contDiff.contDiffAt.comp q
      ((contDiffAt_const.sub (contDiffAt_sqrt (by nlinarith : q ≠ 0))).div_const _)

theorem contDiff_discTurn (c : ℝ) {φ ρ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (discTurn c φ ρ) := by
  have h := contDiff_planeSpin
    (φ := fun p : ℝ × ℝ × ℝ => φ p.1 * ρ ((p.2.1 - c) ^ 2 + p.2.2 ^ 2))
    (q := fun p => (p.2.1 - c, p.2.2))
    ((hφ.comp contDiff_fst).mul (hρ.comp (by fun_prop))) (by fun_prop)
  exact contDiff_fst.prodMk ((h.fst.add contDiff_const).prodMk h.snd)

theorem contDiff_turns (hε : 0 < ε) : ContDiff ℝ ∞ (turns ε) :=
  (contDiff_discTurn _ contDiff_poleTurn contDiff_poleRadius).comp
    ((contDiff_discTurn _ contDiff_poleTurn contDiff_poleRadius).comp
      (contDiff_discTurn _ contDiff_const (contDiff_middleRadius hε)))

theorem contDiff_turnsUndo (hε : 0 < ε) : ContDiff ℝ ∞ (turnsUndo ε) :=
  (contDiff_discTurn _ contDiff_const (contDiff_middleRadius hε)).comp
    ((contDiff_discTurn _ contDiff_poleTurn.neg contDiff_poleRadius).comp
      (contDiff_discTurn _ contDiff_poleTurn.neg contDiff_poleRadius))

theorem contDiff_spiral (c σ : ℝ) : ContDiff ℝ ∞ (spiral c σ) := by
  have h := contDiff_planeSpin
    (φ := fun p : ℝ × ℝ × ℝ => σ * spiralTurn ((p.2.1 - c) ^ 2 + p.1 ^ 2))
    (q := fun p => (p.2.1 - c, p.1))
    (contDiff_const.mul (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))))
    (by fun_prop)
  exact h.snd.prodMk ((h.fst.add contDiff_const).prodMk (contDiff_snd.comp contDiff_snd))

theorem contDiff_tubeTurn : ContDiff ℝ ∞ tubeTurn :=
  contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))

theorem contDiff_toTube : ContDiff ℝ ∞ toTube := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := by fun_prop
  exact (contDiff_const.sub hx).prodMk
    (contDiff_planeSpin (contDiff_tubeTurn.comp hx) (by fun_prop))

theorem contDiff_tubeUndo : ContDiff ℝ ∞ tubeUndo := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => π - p.1 := by fun_prop
  have h := contDiff_planeSpin (φ := fun p : ℝ × ℝ × ℝ => -tubeTurn (π - p.1)) (q := fun p => p.2)
    (contDiff_tubeTurn.comp hu).neg contDiff_snd
  exact h.snd.prodMk (hu.prodMk h.fst)

theorem contDiff_loopChart (hε : 0 < ε) : ContDiff ℝ ∞ (loopChart ε) :=
  contDiff_toTube.comp (((contDiff_spiral _ _).comp (contDiff_spiral _ _)).comp
    ((contDiff_turns hε).comp contDiff_bendStep))

theorem contDiff_loopUndo (hε : 0 < ε) : ContDiff ℝ ∞ (loopUndo ε) :=
  contDiff_bendUndo.comp ((contDiff_turnsUndo hε).comp
    (((contDiff_spiral _ _).comp (contDiff_spiral _ _)).comp contDiff_tubeUndo))

/-! ### Where the steps do nothing -/

theorem bendCutoff_of_near {x : ℝ} (h : |x| ≤ 1 / 4 ∨ |x - π| ≤ 1 / 4) : bendCutoff x = 1 := by
  have := pi_gt_three
  rw [bendCutoff]
  rcases h with h | h <;> obtain ⟨h1, h2⟩ := abs_le.1 h
  · rw [smoothTransition.one_of_one_le (x := 2 - 4 * x) (by linarith),
      smoothTransition.zero_of_nonpos (x := 4 * (x - π) + 2) (by linarith), add_zero]
  · rw [smoothTransition.one_of_one_le (x := 4 * (x - π) + 2) (by linarith),
      smoothTransition.zero_of_nonpos (x := 2 - 4 * x) (by linarith), zero_add]

theorem bendCutoff_of_mem {x : ℝ} (h : x ∈ Icc (1 / 2) (π - 1 / 2)) : bendCutoff x = 0 := by
  rw [bendCutoff, smoothTransition.zero_of_nonpos (by linarith [h.1]),
    smoothTransition.zero_of_nonpos (by linarith [h.2]), add_zero]

theorem bendCutoff_mem (x : ℝ) : bendCutoff x ∈ Icc 0 1 := by
  have h0 := smoothTransition.nonneg (2 - 4 * x)
  have h1 := smoothTransition.le_one (2 - 4 * x)
  have h2 := smoothTransition.nonneg (4 * (x - π) + 2)
  have h3 := smoothTransition.le_one (4 * (x - π) + 2)
  rw [bendCutoff]
  refine ⟨add_nonneg h0 h2, ?_⟩
  rcases le_total x (π / 2) with h | h
  · rw [smoothTransition.zero_of_nonpos (x := 4 * (x - π) + 2) (by linarith [pi_gt_three])]
    linarith
  · rw [smoothTransition.zero_of_nonpos (x := 2 - 4 * x) (by linarith [pi_gt_three])]
    linarith

theorem lowerWeight_div_of_ge (hε : 0 < ε) {η : ℝ} (h : -(ε / 16) ≤ η) :
    lowerWeight (η / ε) = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  have : -(1 / 16 : ℝ) ≤ η / ε := by rw [le_div_iff₀ hε]; linarith
  linarith

theorem poleTurn_of_ge (hε : 0 < ε) {η : ℝ} (h : -(ε / 16) ≤ η) : poleTurn ε η = 0 := by
  rw [poleTurn, lowerWeight_div_of_ge hε h, mul_zero]

theorem discTurn_of_zero {c : ℝ} {φ ρ : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (h : φ p.1 * ρ ((p.2.1 - c) ^ 2 + p.2.2 ^ 2) = 0) : discTurn c φ ρ p = p := by
  simp [discTurn, h, planeSpin_zero]

theorem poleRadius_of_ge (hε : 0 < ε) {q : ℝ} (h : 2 * ε ^ 2 ≤ q) : poleRadius ε q = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.2 (by rw [le_div_iff₀ (by positivity)]; exact h))

theorem middleRadius_of_ge (hε : 0 < ε) {q : ℝ} (h : (4 * ε) ^ 2 ≤ q) : middleRadius ε q = 0 := by
  have h4 : 4 * ε ≤ √q := le_sqrt_of_sq_le h
  exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem spiralTurn_of_le {q : ℝ} (h : q ≤ 49 / 400) : spiralTurn q = π / 2 := by
  rw [spiralTurn, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem spiralTurn_of_ge {q : ℝ} (h : 9 / 25 ≤ q) : spiralTurn q = 0 := by
  rw [spiralTurn, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem spiral_of_far (σ : ℝ) {c : ℝ} {p : ℝ × ℝ × ℝ}
    (h : 9 / 25 ≤ (p.2.1 - c) ^ 2 + p.1 ^ 2) : spiral c σ p = p := by
  simp [spiral, spiralTurn_of_ge h, planeSpin_zero]

theorem tubeTurn_of_ge {x : ℝ} (h : 6 / 5 ≤ x) : tubeTurn x = 0 := by
  rw [tubeTurn, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem tubeTurn_of_le {x : ℝ} (h : x ≤ 4 / 5) : tubeTurn x = π := by
  rw [tubeTurn, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem sq_far {d δ : ℝ} (hd : δ ≤ |d|) (hδ : 0 ≤ δ) (z : ℝ) : δ ^ 2 ≤ d ^ 2 + z ^ 2 := by
  nlinarith [sq_abs d, sq_nonneg z, mul_le_mul hd hd hδ (abs_nonneg d)]

theorem discTurn_pole_of_far (hε : 0 < ε) (φ : ℝ → ℝ) {c : ℝ} {p : ℝ × ℝ × ℝ}
    (h : 2 * ε ≤ |p.2.1 - c|) : discTurn c φ (poleRadius ε) p = p := by
  refine discTurn_of_zero ?_
  rw [poleRadius_of_ge hε (by nlinarith [sq_far h (by linarith) p.2.2]), mul_zero]

theorem discTurn_middle_of_far (hε : 0 < ε) (φ : ℝ → ℝ) {c : ℝ} {p : ℝ × ℝ × ℝ}
    (h : 4 * ε ≤ |p.2.1 - c|) : discTurn c φ (middleRadius ε) p = p :=
  discTurn_of_zero (by rw [middleRadius_of_ge hε (sq_far h (by linarith) _), mul_zero])

/-- Near a pole only the turn about it acts. -/
theorem turns_of_near (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {p : ℝ × ℝ × ℝ} :
    (|p.2.1 - π| ≤ 1 / 4 → turns ε p = discTurn π (poleTurn ε) (poleRadius ε) p) ∧
      (|p.2.1| ≤ 1 / 4 → turns ε p = discTurn 0 (poleTurn ε) (poleRadius ε) p) := by
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨h1, h2⟩ := abs_le.1 h <;>
    simp only [turns, Function.comp_apply]
  · rw [discTurn_middle_of_far hε _ (p := p) (c := π / 2) (by rw [abs_of_pos] <;> linarith),
      discTurn_pole_of_far hε _ (c := 0) (p := discTurn π _ _ p)]
    have hx : |(discTurn π (poleTurn ε) (poleRadius ε) p).2.1 - π| ≤ 1 / 4 + 2 * ε := by
      by_cases hr : 2 * ε ≤ |p.2.1 - π|
      · rw [discTurn_pole_of_far hε _ hr]
        linarith
      by_cases hz : 2 * ε ^ 2 ≤ (p.2.1 - π) ^ 2 + p.2.2 ^ 2
      · rw [discTurn_of_zero (by rw [poleRadius_of_ge hε hz, mul_zero])]
        linarith
      have hsq := sq_planeSpin (poleTurn ε p.1 * poleRadius ε ((p.2.1 - π) ^ 2 + p.2.2 ^ 2))
        (p.2.1 - π, p.2.2)
      simp only [discTurn, add_sub_cancel_right] at hsq ⊢
      exact (abs_le_of_sq_le_sq (b := 2 * ε) (by nlinarith) (by linarith)).trans (by linarith)
    obtain ⟨h3, h4⟩ := abs_le.1 hx
    rw [sub_zero, abs_of_pos] <;> linarith
  · rw [discTurn_middle_of_far hε _ (p := p) (c := π / 2) (by rw [abs_of_neg] <;> linarith),
      discTurn_pole_of_far hε _ (c := π) (p := p) (by rw [abs_of_neg] <;> linarith)]

/-! ### The chart at the poles, at the bottom and in the middle -/

/-- **At the lower pole the chart is affine**, in the height of the bend. -/
theorem loopChart_lowerPole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {η x z : ℝ}
    (hh : η - ε * cubeDepth (z / ε) ∈ Icc (-(ε / 16)) (1 / 5)) (hx : |x - π| ≤ 1 / 4) :
    loopChart ε (η, x, z) = (η - ε * cubeDepth (z / ε), z, x - π) := by
  obtain ⟨h1, h2⟩ := hh
  set h := η - ε * cubeDepth (z / ε) with hhdef
  have hπ := pi_gt_three
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have e1 : bendStep ε (η, x, z) = (h, x, z) := by
    simp only [bendStep, ← hhdef, lowerWeight_div_of_ge hε h1, mul_zero, zero_mul, sub_zero]
  have e2 : turns ε (h, x, z) = (h, x, z) := by
    rw [(turns_of_near hε hε1).1 hx, discTurn_of_zero (by rw [poleTurn_of_ge hε h1, zero_mul])]
  have hq : (x - π) ^ 2 + h ^ 2 ≤ 49 / 400 := by nlinarith
  have e3 : spirals (h, x, z) = (x - π, π - h, z) := by
    simp only [spirals, Function.comp_apply]
    rw [spiral_of_far _ (c := 0) (p := (h, x, z)) (by nlinarith)]
    simp only [spiral, spiralTurn_of_le hq, one_mul, planeSpin, cos_pi_div_two, sin_pi_div_two]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
  simp only [loopChart, Function.comp_apply, e1, e2, e3, toTube,
    tubeTurn_of_ge (show 6 / 5 ≤ π - h by linarith), planeSpin_zero, sub_sub_cancel]

/-- **At the upper pole the chart is affine**, in the height of the bend. -/
theorem loopChart_upperPole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {η x z : ℝ}
    (hh : η - ε * cubeDepth (z / ε) ∈ Icc (-(ε / 16)) (1 / 5)) (hx : |x| ≤ 1 / 4) :
    loopChart ε (η, x, z) = (π - (η - ε * cubeDepth (z / ε)), -z, x) := by
  obtain ⟨h1, h2⟩ := hh
  set h := η - ε * cubeDepth (z / ε) with hhdef
  have hπ := pi_gt_three
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have e1 : bendStep ε (η, x, z) = (h, x, z) := by
    simp only [bendStep, ← hhdef, lowerWeight_div_of_ge hε h1, mul_zero, zero_mul, sub_zero]
  have e2 : turns ε (h, x, z) = (h, x, z) := by
    rw [(turns_of_near hε hε1).2 hx, discTurn_of_zero (by rw [poleTurn_of_ge hε h1, zero_mul])]
  have hq : (x - 0) ^ 2 + h ^ 2 ≤ 49 / 400 := by nlinarith
  have e3 : spirals (h, x, z) = (-x, h, z) := by
    simp only [spirals, Function.comp_apply]
    have e : spiral 0 (-1) (h, x, z) = (-x, h, z) := by
      simp only [spiral, spiralTurn_of_le hq, neg_one_mul, planeSpin, cos_neg, sin_neg,
        cos_pi_div_two, sin_pi_div_two]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
    rw [e, spiral_of_far _ (c := π) (p := (-x, h, z)) (by nlinarith)]
  simp only [loopChart, Function.comp_apply, e1, e2, e3, toTube,
    tubeTurn_of_le (show h ≤ 4 / 5 by linarith), planeSpin, cos_pi, sin_pi]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- The bend at the bottom. -/
theorem bendStep_bottom (hε : 0 < ε) {η x z : ℝ} (hz : z ≤ -(ε / 4)) (hη : |η| ≤ ε / 16)
    (hx : |x| ≤ 1 / 4 ∨ |x - π| ≤ 1 / 4) : bendStep ε (η, x, z) = (η + z, x, -η) := by
  have h1 : z / ε ≤ -(1 / 8) := by rw [div_le_iff₀ hε]; linarith
  have e : η - ε * cubeDepth (z / ε) = η + z := by
    rw [cubeDepth_of_le h1, mul_neg, mul_div_cancel₀ _ hε.ne', sub_neg_eq_add]
  have h2 : (η + z) / ε ≤ -(1 / 8) := by
    rw [div_le_iff₀ hε]; linarith [(abs_le.1 hη).2]
  simp only [bendStep, e, (cubeWeights_of_low h2).2, bendCutoff_of_near hx, mul_one]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  ring

/-- The quarter turn at the bottom. -/
theorem discTurn_bottom (hε : 0 < ε) {h x η c : ℝ} (hh : h ≤ -(ε / 8))
    (hr : (x - c) ^ 2 + η ^ 2 ≤ ε ^ 2) :
    discTurn c (poleTurn ε) (poleRadius ε) (h, x, -η) = (h, c - η, c - x) := by
  have h1 : h / ε ≤ -(1 / 8) := by rw [div_le_iff₀ hε]; linarith
  have h2 : ((x - c) ^ 2 + η ^ 2) / ε ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hr
  simp only [discTurn, poleTurn, (cubeWeights_of_low h1).2, poleRadius, neg_sq,
    smoothTransition.one_of_one_le (show 1 ≤ 2 - ((x - c) ^ 2 + η ^ 2) / ε ^ 2 by linarith),
    mul_one, planeSpin, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- **At the bottom the lower vertical is straight**, framed by the depth. -/
theorem loopChart_lowerBottom (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {η x z : ℝ}
    (hz : z ∈ Icc (-(1 / 5)) (-(ε / 4))) (hη : |η| ≤ ε / 16)
    (hr : (x - π) ^ 2 + η ^ 2 ≤ ε ^ 2) : loopChart ε (η, x, z) = (η + z, π - x, -η) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hη
  obtain ⟨hz1, hz2⟩ := hz
  have hπ := pi_gt_three
  have hx : |x - π| ≤ 1 / 4 :=
    (abs_le_of_sq_le_sq (b := ε) (by nlinarith [sq_nonneg η]) hε.le).trans (by linarith)
  have e2 : turns ε (η + z, x, -η) = (η + z, π - η, π - x) := by
    rw [(turns_of_near hε hε1).1 hx, discTurn_bottom hε (by linarith) hr]
  have hq : (π - η - π) ^ 2 + (η + z) ^ 2 ≤ 49 / 400 := by nlinarith
  have e3 : spirals (η + z, π - η, π - x) = (-η, π - (η + z), π - x) := by
    simp only [spirals, Function.comp_apply]
    rw [spiral_of_far _ (c := 0) (p := (η + z, π - η, π - x)) (by nlinarith)]
    simp only [spiral, spiralTurn_of_le hq, one_mul, planeSpin, cos_pi_div_two, sin_pi_div_two]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
  simp only [loopChart, Function.comp_apply, bendStep_bottom hε hz2 hη (Or.inr hx), e2, e3,
    toTube, tubeTurn_of_ge (show 6 / 5 ≤ π - (η + z) by linarith), planeSpin_zero,
    sub_sub_cancel]

/-- **At the bottom the upper vertical is straight**, framed by the depth. -/
theorem loopChart_upperBottom (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {η x z : ℝ}
    (hz : z ∈ Icc (-(1 / 5)) (-(ε / 4))) (hη : |η| ≤ ε / 16)
    (hr : x ^ 2 + η ^ 2 ≤ ε ^ 2) : loopChart ε (η, x, z) = (π - (η + z), x, -η) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hη
  obtain ⟨hz1, hz2⟩ := hz
  have hπ := pi_gt_three
  have hx : |x| ≤ 1 / 4 :=
    (abs_le_of_sq_le_sq (b := ε) (by nlinarith [sq_nonneg η]) hε.le).trans (by linarith)
  have e2 : turns ε (η + z, x, -η) = (η + z, 0 - η, 0 - x) := by
    rw [(turns_of_near hε hε1).2 hx, discTurn_bottom hε (by linarith) (by simpa using hr)]
  have hq : (0 - η - 0) ^ 2 + (η + z) ^ 2 ≤ 49 / 400 := by nlinarith
  have e3 : spirals (η + z, 0 - η, 0 - x) = (η, η + z, -x) := by
    simp only [spirals, Function.comp_apply]
    have e : spiral 0 (-1) (η + z, 0 - η, 0 - x) = (η, η + z, -x) := by
      simp only [spiral, spiralTurn_of_le hq, neg_one_mul, planeSpin, cos_neg, sin_neg,
        cos_pi_div_two, sin_pi_div_two]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
    rw [e, spiral_of_far _ (c := π) (p := (η, η + z, -x)) (by nlinarith)]
  simp only [loopChart, Function.comp_apply, bendStep_bottom hε hz2 hη (Or.inl hx), e2, e3,
    toTube, tubeTurn_of_le (show η + z ≤ 4 / 5 by linarith), planeSpin, cos_pi, sin_pi]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-! ### A positive chart over less than one turn -/

/-- **The chart keeps the orientation.** -/
theorem det_loopChart_pos (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (p : ℝ × ℝ × ℝ) :
    0 < (fderiv ℝ (fun q => ((loopChart ε q).1, (loopChart ε q).2.1, -(loopChart ε q).2.2))
      p).det := by
  have hπ := pi_gt_three
  set F := fun q => ((loopChart ε q).1, (loopChart ε q).2.1, -(loopChart ε q).2.2)
  have hF : ContDiff ℝ ∞ F := (contDiff_loopChart hε).fst.prodMk
    ((contDiff_loopChart hε).snd.fst.prodMk (contDiff_loopChart hε).snd.snd.neg)
  refine lt_of_lt_of_eq ?_ (det3_eq_det _)
  refine Skein.det3_fderiv_pos_of_leftInverse (G := fun w => loopUndo ε (w.1, w.2.1, -w.2.2))
    (hF.of_le (by simp)) (((contDiff_loopUndo hε).comp
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_snd.comp contDiff_snd).neg))).differentiable (by simp))
    (fun q => by simp only [F, neg_neg, Prod.mk.eta, loopUndo_loopChart]) (p₀ := (0, π / 2, 1)) ?_ p
  have he : F =ᶠ[𝓝 ((0 : ℝ), π / 2, (1 : ℝ))] fun q => (π - q.2.1, q.2.2, -q.1) := by
    filter_upwards [((isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioi)).mem_nhds
      (show ((0 : ℝ), π / 2, (1 : ℝ)) ∈ univ ×ˢ Ioo (13 / 10 : ℝ) (π - 13 / 10) ×ˢ Ioi (1 / 2 : ℝ)
        from ⟨trivial, ⟨by linarith, by linarith⟩, by norm_num⟩))] with q hq
    obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hq
    rw [mem_Ioi] at h3
    have e1 : bendStep ε q = q := by
      simp [bendStep, cubeDepth_of_nonneg (div_nonneg (show 0 ≤ q.2.2 by linarith) hε.le),
        bendCutoff_of_mem (show q.2.1 ∈ Icc (1 / 2) (π - 1 / 2) from ⟨by linarith, by linarith⟩)]
    have e2 : turns ε q = q := by
      simp only [turns, Function.comp_apply]
      rw [discTurn_of_zero (c := π / 2) (p := q)
          (by rw [middleRadius_of_ge hε (by nlinarith [sq_nonneg (q.2.1 - π / 2)]), mul_zero]),
        discTurn_pole_of_far hε _ (c := π) (by rw [abs_of_neg] <;> linarith),
        discTurn_pole_of_far hε _ (c := 0) (by rw [abs_of_pos] <;> linarith)]
    have e3 : spirals q = q := by
      simp only [spirals, Function.comp_apply]
      rw [spiral_of_far _ (c := 0) (by nlinarith), spiral_of_far _ (c := π) (by nlinarith)]
    simp only [F, loopChart, Function.comp_apply, e1, e2, e3, toTube,
      tubeTurn_of_ge (show 6 / 5 ≤ q.2.1 by linarith), planeSpin_zero]
  have hL : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (π - q.2.1, q.2.2, -q.1))
      ((-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) ((0 : ℝ), π / 2, (1 : ℝ)) :=
    ((hasFDerivAt_fst.comp _ hasFDerivAt_snd).const_sub π).prodMk
      ((hasFDerivAt_snd.comp _ hasFDerivAt_snd).prodMk hasFDerivAt_fst.fun_neg)
  rw [he.fderiv_eq, hL.fderiv]
  simp [GaussLinking.det3]

/-- A turn within a radius keeps an interval around it. -/
theorem add_planeSpin_mem {A B c R φ : ℝ} (hA : A ≤ c - R) (hB : c + R ≤ B) {x y : ℝ}
    (hx : x ∈ Icc A B) (hφ : R ^ 2 ≤ (x - c) ^ 2 + y ^ 2 → φ = 0) (hR : 0 ≤ R) :
    (planeSpin φ (x - c, y)).1 + c ∈ Icc A B := by
  by_cases h : R ^ 2 ≤ (x - c) ^ 2 + y ^ 2
  · rw [hφ h, planeSpin_zero]
    simpa using hx
  have hsq := sq_planeSpin φ (x - c, y)
  dsimp only at hsq
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_le_of_sq_le_sq (a := (planeSpin φ (x - c, y)).1) (b := R)
    (by nlinarith [sq_nonneg (planeSpin φ (x - c, y)).2]) hR)
  exact ⟨by linarith, by linarith⟩

/-- Less than one turn of the circle. -/
theorem loopChart_fst_mem (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {p : ℝ × ℝ × ℝ}
    (hp : p.2.1 ∈ Icc (-(3 / 5)) (π + 3 / 5)) :
    (loopChart ε p).1 ∈ Icc (-(3 / 5)) (π + 3 / 5) := by
  have hπ := pi_gt_three
  have hd : ∀ {c : ℝ} {φ : ℝ → ℝ} {ρ : ℝ → ℝ} {q : ℝ × ℝ × ℝ}, c ∈ Icc 0 π →
      (∀ t, (4 * ε) ^ 2 ≤ t → ρ t = 0) → q.2.1 ∈ Icc (-(3 / 5)) (π + 3 / 5) →
      (discTurn c φ ρ q).2.1 ∈ Icc (-(3 / 5)) (π + 3 / 5) := fun hc hρ hq =>
    add_planeSpin_mem (R := 4 * ε) (by linarith [hc.1]) (by linarith [hc.2]) hq
      (fun h => by rw [hρ _ h, mul_zero]) (by linarith)
  have hs : ∀ {c σ : ℝ} {q : ℝ × ℝ × ℝ}, c ∈ Icc 0 π → q.2.1 ∈ Icc (-(3 / 5)) (π + 3 / 5) →
      (spiral c σ q).2.1 ∈ Icc (-(3 / 5)) (π + 3 / 5) := fun hc hq =>
    add_planeSpin_mem (R := 3 / 5) (by linarith [hc.1]) (by linarith [hc.2]) hq
      (fun h => by rw [spiralTurn_of_ge (le_trans (by norm_num) h), mul_zero]) (by norm_num)
  have hρ : ∀ t, (4 * ε) ^ 2 ≤ t → poleRadius ε t = 0 := fun t ht =>
    poleRadius_of_ge hε (by nlinarith)
  have h := hs (σ := 1) ⟨pi_pos.le, le_rfl⟩ (hs (σ := -1) ⟨le_rfl, pi_pos.le⟩
    (hd (φ := poleTurn ε) ⟨le_rfl, pi_pos.le⟩ hρ (hd (φ := poleTurn ε) ⟨pi_pos.le, le_rfl⟩ hρ
      (hd (c := π / 2) (q := bendStep ε p) (φ := fun _ => π / 2) ⟨by positivity, by linarith⟩
        (fun t ht => middleRadius_of_ge hε ht) hp))))
  show π - (spirals (turns ε (bendStep ε p))).2.1 ∈ _
  obtain ⟨h1, h2⟩ : (spirals (turns ε (bendStep ε p))).2.1 ∈ Icc (-(3 / 5)) (π + 3 / 5) := h
  exact ⟨by linarith, by linarith⟩

/-! ### The upper arc is covered -/

theorem discTurn_near {R : ℝ} (hR : 0 ≤ R) {c : ℝ} {φ ρ : ℝ → ℝ}
    (hρ : ∀ t, R ^ 2 ≤ t → ρ t = 0) (p : ℝ × ℝ × ℝ) :
    |(discTurn c φ ρ p).2.1 - p.2.1| ≤ 2 * R ∧ |(discTurn c φ ρ p).2.2| ≤ max |p.2.2| R := by
  by_cases h : R ^ 2 ≤ (p.2.1 - c) ^ 2 + p.2.2 ^ 2
  · rw [discTurn_of_zero (by rw [hρ _ h, mul_zero])]
    exact ⟨by simpa using hR, le_max_left _ _⟩
  have hs : ((discTurn c φ ρ p).2.1 - c) ^ 2 + (discTurn c φ ρ p).2.2 ^ 2 =
      (p.2.1 - c) ^ 2 + p.2.2 ^ 2 := by
    simp only [discTurn, add_sub_cancel_right, sq_planeSpin]
  have h1 : |(discTurn c φ ρ p).2.1 - c| ≤ R :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (discTurn c φ ρ p).2.2]) hR
  have h2 : |p.2.1 - c| ≤ R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2.2]) hR
  refine ⟨?_, (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((discTurn c φ ρ p).2.1 - c)])
    hR).trans (le_max_right _ _)⟩
  obtain ⟨a, b⟩ := abs_le.1 h1
  obtain ⟨a', b'⟩ := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_planeSpin_le (φ : ℝ) (q : ℝ × ℝ) :
    |(planeSpin φ q).1| ≤ |q.1| + |q.2| ∧ |(planeSpin φ q).2| ≤ |q.1| + |q.2| := by
  have hc : ∀ t : ℝ, |cos φ * t| ≤ |t| ∧ |sin φ * t| ≤ |t| := fun t =>
    ⟨by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg t) (abs_cos_le_one φ),
      by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg t) (abs_sin_le_one φ)⟩
  exact ⟨(abs_sub _ _).trans (add_le_add (hc _).1 (hc _).2),
    (abs_add_le _ _).trans (add_le_add (hc _).2 (hc _).1)⟩

/-- The angle of a turn across a vertical lies in the first quarter. -/
theorem spiralTurn_mem (q : ℝ) : 0 ≤ cos (spiralTurn q) ∧ 0 ≤ sin (spiralTurn q) := by
  have h0 : 0 ≤ spiralTurn q := mul_nonneg (by positivity) (smoothTransition.nonneg _)
  have h1 : spiralTurn q ≤ π / 2 :=
    mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)
  exact ⟨cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩,
    sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])⟩

/-- The turns across undone keep a strip about the arc. -/
theorem spiralsUndo_mem {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 20) {η x z : ℝ} (hη : |η| ≤ δ)
    (hx : x ∈ Icc (-δ) (π + δ)) :
    -(4 * δ) ≤ (spiralsUndo (η, x, z)).1 ∧ |(spiralsUndo (η, x, z)).1| ≤ 1 ∧
      (spiralsUndo (η, x, z)).2.1 ∈ Icc (-(4 * δ)) (π + 4 * δ) ∧
      (spiralsUndo (η, x, z)).2.2 = z := by
  obtain ⟨hη1, hη2⟩ := abs_le.1 hη
  have hπ := pi_gt_three
  by_cases hr : 9 / 25 ≤ (x - π) ^ 2 + η ^ 2
  · have e : spiralsUndo (η, x, z) = spiral 0 1 (η, x, z) := by
      simp only [spiralsUndo, Function.comp_apply, spiral_of_far _ (c := π) (p := (η, x, z)) hr]
    rw [e]
    by_cases hr0 : 9 / 25 ≤ (x - 0) ^ 2 + η ^ 2
    · rw [spiral_of_far _ (c := 0) (p := (η, x, z)) hr0]
      exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩,
        ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
    rw [sub_zero] at hr0
    have hx' : |x| ≤ 3 / 5 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg η]) (by norm_num)
    obtain ⟨x1, x2⟩ := abs_le.1 hx'
    simp only [spiral, sub_zero, one_mul, add_zero, planeSpin]
    set φ := spiralTurn (x ^ 2 + η ^ 2)
    obtain ⟨hc, hs⟩ := spiralTurn_mem (x ^ 2 + η ^ 2)
    have hc1 := cos_le_one φ
    have hs1 := sin_le_one φ
    refine ⟨?_, abs_le.2 ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩ <;>
      nlinarith [hx.1, hx.2, mul_le_mul_of_nonneg_left hx.1 hc,
        mul_le_mul_of_nonneg_left hx.1 hs]
  have hx' : |x - π| ≤ 3 / 5 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg η]) (by norm_num)
  obtain ⟨x1, x2⟩ := abs_le.1 hx'
  obtain ⟨q, hq⟩ : ∃ q, q = spiral π (-1) (η, x, z) := ⟨_, rfl⟩
  simp only [spiral, neg_one_mul, planeSpin, cos_neg, sin_neg] at hq
  set φ := spiralTurn ((x - π) ^ 2 + η ^ 2)
  obtain ⟨hc, hs⟩ := spiralTurn_mem ((x - π) ^ 2 + η ^ 2)
  have hc1 := cos_le_one φ
  have hs1 := sin_le_one φ
  have h1 : -(4 * δ) ≤ q.1 ∧ |q.1| ≤ 1 ∧ q.2.1 ∈ Icc (π - 4 / 5) (π + 4 * δ) ∧ q.2.2 = z := by
    rw [hq]
    refine ⟨?_, abs_le.2 ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩ <;>
      nlinarith [hx.2, mul_le_mul_of_nonneg_left hx.2 hc, mul_le_mul_of_nonneg_left hx.2 hs]
  obtain ⟨a, b, ⟨c1, c2⟩, d⟩ := h1
  have e : spiralsUndo (η, x, z) = q := by
    rw [spiralsUndo, Function.comp_apply]
    refine (congrArg (spiral 0 1) ?_).trans (spiral_of_far _ (by nlinarith))
    rw [hq]
    simp only [spiral, neg_one_mul, planeSpin, cos_neg, sin_neg]
    rfl
  rw [e]
  exact ⟨a, b, ⟨by linarith, c2⟩, d⟩

/-- A strip about the arc stays near the middle of the slab. -/
theorem loopUndo_bounds (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {δ : ℝ} (hδ : 2 * ε ≤ δ)
    (hδ' : δ ≤ 17 * ε) {u a b : ℝ} (hu : u ∈ Icc (-δ) (π + δ)) (hab : |a| + |b| ≤ 2 * ε) :
    |(loopUndo ε (u, a, b)).1| ≤ 1 + (4 * δ + 4 * ε) ∧
      (loopUndo ε (u, a, b)).2.1 ∈ Icc (-(4 * δ + 24 * ε)) (π + (4 * δ + 24 * ε)) ∧
      |(loopUndo ε (u, a, b)).2.2| ≤ 4 * δ + 4 * ε := by
  obtain ⟨hz, hη⟩ := abs_planeSpin_le (-tubeTurn (π - u)) (a, b)
  dsimp only at hz hη
  set s := planeSpin (-tubeTurn (π - u)) (a, b) with hsdef
  have e : tubeUndo (u, a, b) = (s.2, π - u, s.1) := rfl
  obtain ⟨w, hw⟩ : ∃ w, w = spiralsUndo (s.2, π - u, s.1) := ⟨_, rfl⟩
  obtain ⟨a1, a2, ⟨a3, a4⟩, a5⟩ := spiralsUndo_mem (δ := δ) (by linarith) (by linarith)
    (z := s.1) (hη.trans (hab.trans hδ))
    (show π - u ∈ Icc (-δ) (π + δ) from ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  rw [← hw] at a1 a2 a3 a4 a5
  have hρ : ∀ t, (4 * ε) ^ 2 ≤ t → poleRadius ε t = 0 := fun t ht =>
    poleRadius_of_ge hε (by nlinarith)
  obtain ⟨t1, ht1⟩ : ∃ t, t = discTurn 0 (fun η => -poleTurn ε η) (poleRadius ε) w := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t, t = discTurn π (fun η => -poleTurn ε η) (poleRadius ε) t1 := ⟨_, rfl⟩
  obtain ⟨t3, ht3⟩ : ∃ t, t = discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius ε) t2 := ⟨_, rfl⟩
  obtain ⟨b1, c1⟩ := discTurn_near (R := 4 * ε) (by linarith) hρ (c := 0)
    (φ := fun η => -poleTurn ε η) w
  obtain ⟨b2, c2⟩ := discTurn_near (R := 4 * ε) (by linarith) hρ (c := π)
    (φ := fun η => -poleTurn ε η) t1
  obtain ⟨b3, c3⟩ := discTurn_near (R := 4 * ε) (by linarith)
    (fun t ht => middleRadius_of_ge hε ht) (c := π / 2) (φ := fun _ => -(π / 2)) t2
  rw [← ht1] at b1 c1
  rw [← ht2] at b2 c2
  rw [← ht3] at b3 c3
  have hz1 : |w.2.2| ≤ 2 * ε := by rw [a5]; exact hz.trans hab
  have hz3 : |t3.2.2| ≤ 4 * ε := c3.trans (max_le (c2.trans (max_le
    (c1.trans (max_le (by linarith) le_rfl)) le_rfl)) le_rfl)
  have h3 : t3.1 = w.1 := by rw [ht3, ht2, ht1]; rfl
  have ev : loopUndo ε (u, a, b) = bendUndo ε t3 := by
    simp only [loopUndo, turnsUndo, Function.comp_apply, e, ← hw, ← ht1, ← ht2, ← ht3]
  obtain ⟨h5, h6⟩ := bendCutoff_mem t3.2.1
  have h7 : lowerWeight (t3.1 / ε) ∈ Icc 0 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hW : |t3.1 * lowerWeight (t3.1 / ε) * bendCutoff t3.2.1| ≤ 4 * δ := by
    rcases le_or_gt 0 t3.1 with h | h
    · rw [lowerWeight_div_of_ge hε (by linarith), mul_zero, zero_mul, abs_zero]
      linarith
    · rw [abs_mul, abs_mul, abs_of_nonneg h5, abs_of_nonneg h7.1, abs_of_neg h]
      have h1 : -t3.1 ≤ 4 * δ := by linarith
      nlinarith [mul_le_one₀ h7.2 h5 h6, mul_nonneg h7.1 h5]
  obtain ⟨q, hq⟩ : ∃ q, q = t3.2.2 + t3.1 * lowerWeight (t3.1 / ε) * bendCutoff t3.2.1 :=
    ⟨_, rfl⟩
  have hq1 : |q| ≤ 4 * δ + 4 * ε := hq ▸ (abs_add_le _ _).trans (by linarith)
  obtain ⟨d0, d1⟩ := cubeDepth_mem (q / ε)
  have d2 : |q / ε| * ε ≤ 4 * δ + 4 * ε := by
    rw [abs_div, abs_of_pos hε, div_mul_cancel₀ _ hε.ne']
    exact hq1
  have d3 : ε * cubeDepth (q / ε) ≤ 4 * δ + 4 * ε := by nlinarith
  have d4 : 0 ≤ ε * cubeDepth (q / ε) := mul_nonneg hε.le d0
  obtain ⟨a6, a7⟩ := abs_le.1 a2
  obtain ⟨b4, b5⟩ := abs_le.1 b1
  obtain ⟨b6, b7⟩ := abs_le.1 b2
  obtain ⟨b8, b9⟩ := abs_le.1 b3
  rw [ev, bendUndo, ← hq]
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ⟨?_, ?_⟩, hq1⟩ <;> dsimp only <;> linarith

/-- **The upper arc of the core is covered**, with the tube about it up to the radius `2 ε`. -/
theorem loopUndo_mem (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u a b : ℝ} (hu : u ∈ Icc 0 π)
    (hab : |a| + |b| ≤ 2 * ε) : loopUndo ε (u, a, b) ∈ loopDomain ε := by
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := loopUndo_bounds hε hε1 le_rfl (by linarith)
    (show u ∈ Icc (-(2 * ε)) (π + 2 * ε) from ⟨by linarith [hu.1], by linarith [hu.2]⟩) hab
  exact ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith⟩

/-! ### The slab in the coordinates of a column -/

/-- The places of the poles in the slab, at `1/4` and `3/4` of the column. -/
def columnPlace (Y : ℝ) : ℝ :=
  π / 2 + (π / 2 + 1 / 8) * tanh (4 * artanh (π / 2 / (π / 2 + 1 / 8)) * (Y - 1 / 2))

/-- The slab in the coordinates of a column. -/
def columnCoord (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (12 / 5 * (p.1 - 1 / 2), columnPlace p.2.1, 50 * ε * (p.2.2 - 1 / 2))

theorem columnRatio_mem : π / 2 / (π / 2 + 1 / 8) ∈ Ioo (0 : ℝ) 1 :=
  ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem columnPlace_mem (Y : ℝ) : columnPlace Y ∈ Ioo (-(1 / 8)) (π + 1 / 8) := by
  obtain ⟨h1, h2⟩ :=
    abs_lt.1 (abs_tanh_lt_one (4 * artanh (π / 2 / (π / 2 + 1 / 8)) * (Y - 1 / 2)))
  have := pi_pos
  exact ⟨by rw [columnPlace]; nlinarith, by rw [columnPlace]; nlinarith⟩

theorem strictMono_columnPlace : StrictMono columnPlace := by
  have h0 : 0 < 4 * artanh (π / 2 / (π / 2 + 1 / 8)) :=
    mul_pos (by norm_num) (artanh_pos columnRatio_mem)
  have ht : StrictMono tanh := fun a b hab => by
    by_contra h
    have h' := artanh_le_artanh (neg_one_lt_tanh b) (tanh_lt_one a) (not_lt.1 h)
    rw [artanh_tanh, artanh_tanh] at h'
    linarith
  exact fun a b hab => add_lt_add_of_le_of_lt le_rfl
    (mul_lt_mul_of_pos_left (ht (mul_lt_mul_of_pos_left (by linarith) h0)) (by positivity))

theorem contDiff_columnPlace : ContDiff ℝ ∞ columnPlace := by
  have h : ContDiff ℝ ∞ fun t : ℝ => tanh t := by
    rw [show (fun t : ℝ => tanh t) = fun t => sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
    exact contDiff_sinh.div contDiff_cosh fun t => (cosh_pos t).ne'
  exact contDiff_const.add (contDiff_const.mul (h.comp (by fun_prop)))

theorem contDiff_columnCoord : ContDiff ℝ ∞ (columnCoord ε) := by
  have h := contDiff_columnPlace.comp (show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 by fun_prop)
  exact (show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 12 / 5 * (p.1 - 1 / 2) by fun_prop).prodMk
    (h.prodMk (show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 50 * ε * (p.2.2 - 1 / 2) by fun_prop))

theorem injective_columnCoord (hε : 0 < ε) : Function.Injective (columnCoord ε) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [columnCoord, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain rfl := strictMono_columnPlace.injective h2
  have h3' := mul_left_cancel₀ (show (50 * ε : ℝ) ≠ 0 by positivity) h3
  exact Prod.ext (by linarith) (Prod.ext rfl (by linarith))

open DGGPR.Spanning (column) in
/-- The column lies in the slab. -/
theorem columnCoord_mem (hε : 0 < ε) {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    columnCoord ε p ∈ loopDomain ε := by
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩ := hp
  refine ⟨abs_lt.2 ⟨by simp only [columnCoord]; linarith, by simp only [columnCoord]; linarith⟩,
    columnPlace_mem _, abs_lt.2 ⟨?_, ?_⟩⟩ <;> simp only [columnCoord] <;> nlinarith

end DefectTQFT.FRS.Horseshoe

end
