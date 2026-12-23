/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.FlipForms
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Turning
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedGains

/-!
# The shears that stand the spiders of a crossing upright

For each of the nine flips of a crossing and its inverse, a table gives five rows with integer
coefficients on the model: the height at which the flip starts and the directions that four
shears give in turn to the place across and to the height.  The last height is the height of the
model, with the sign of the flip, and the last place across runs along the coupon.  At the
centres of every window the depth towards the viewer keeps the rows on the sides that the shears
need, for every number of slits and every place of the crossing; along the legs no value of a row
vanishes, legs turn and cross only where the table says, and at a crossing the leg in front is
the one tabled.

## Main definitions

* `Cell.windowCorner`: the corners of a flip of a crossing.
* `Cell.planFlip`, `Cell.planRow`, `Cell.planValue`: the table and its values along the legs.
* `Cell.turningLegs`, `Cell.crossings`, `Cell.sidePairs`: the events.

## Main results

* `Cell.letterFlips_plan`: the flips of a letter are those of the table.
* `Cell.exists_planGains`, `Cell.exists_flipGains`: the shears.
* `Cell.planValue_ne_zero`, `Cell.turningLegs_iff`, `Cell.crossings_iff`,
  `Cell.crossings_first`, `Cell.across_sidePair`: the events are those of the table.
* `Cell.depth_crossing_lt`: who is in front.
-/

open RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Local Flip Corners lowFlip embed crossingCentres
  crossingMid corners direction)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (position slitDir)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (vertex)

variable {n : ℕ}

/-! ### The table -/

/-- The flip `k` of a crossing, or its inverse. -/
def planFlip (k : Fin 9) (back : Bool) : Flip Local 10 :=
  bif back then (lowFlip k).back else lowFlip k

/-- The sign of a flip. -/
def flipSign (k : Fin 9) (back : Bool) : ℤ :=
  bif (planFlip k back).positive then 1 else -1

/-- The height at which the flip `k` starts. -/
def startHeight : Fin 9 → ℤ × ℤ × ℤ :=
  ![(1, -1, 0), (-1, 1, 0), (-1, -1, 0), (-1, -1, 0), (1, 1, 0), (0, 0, 1), (1, 1, 0),
    (0, 0, -1), (1, 1, 0)]

/-- The first direction of the place across. -/
def firstAcross (k : Fin 9) (u : ℤ) : ℤ × ℤ × ℤ :=
  ![(-2, 1, 0), (2, -1, 0), (3, 3, -2), (3, 3, -2), (3, 3, 2), (-2, -2, -u), (3, 3, -2),
    (1, 1, 0), (3, 3, -2)] k

/-- The first direction of the height. -/
def firstHeight (k : Fin 9) (u : ℤ) : ℤ × ℤ × ℤ :=
  ![(-2 * u, -2 * u, u), (u, 3 * u, 2 * u), (0, 0, u), (0, 0, u), (0, 0, u), (3, 3, u),
    (0, 0, u), (0, 0, u), (0, 0, u)] k

/-- **The rows of the table**: the height at the start, then the directions that the shears give,
alternately to the place across and to the height. -/
def planRow (k : Fin 9) (back : Bool) : ℕ → ℤ × ℤ × ℤ
  | 0 => bif back then -startHeight k else startHeight k
  | 1 => firstAcross k (flipSign k back)
  | 2 => firstHeight k (flipSign k back)
  | 3 => (1, 1, 0)
  | _ + 4 => (0, 0, flipSign k back)

/-- The directions of the legs, with integer coordinates. -/
def legDirection : Fin 4 → ℤ × ℤ × ℤ :=
  ![(0, 1, -1), (-1, 0, 1), (0, -1, -1), (1, 0, 1)]

/-- The value of a row of the table along a leg. -/
def planValue (k : Fin 9) (back : Bool) (t : ℕ) (j : Fin 4) : ℤ :=
  (planRow k back t).1 * (legDirection j).1 + (planRow k back t).2.1 * (legDirection j).2.1 +
    (planRow k back t).2.2 * (legDirection j).2.2

/-- The legs whose height turns at the first and at the second of its shears. -/
def turningLegs (k : Fin 9) (back : Bool) : Fin 2 → List (Fin 4) :=
  ![![[1, 3], [2, 3]], ![[3], [0]], ![[0, 1], []], ![[0, 1], []], ![[2, 3], []],
    bif back then ![[2, 3], [0, 1]] else ![[0, 1], [2, 3]], ![[0, 1], []], ![[], []],
    ![[0, 1], []]] k

/-- The crossings of legs: the stage, the leg behind and the leg in front. -/
def crossings : Fin 9 → List (ℕ × Fin 4 × Fin 4) :=
  ![[(0, 0, 1), (2, 0, 3)], [(0, 2, 3), (2, 0, 3)], [], [], [], [], [], [], []]

/-- Minus one at a crossing of two legs and one elsewhere. -/
def crossSign (k : Fin 9) (t : ℕ) (p q : Fin 4) : ℤ :=
  if (t, p, q) ∈ crossings k ∨ (t, q, p) ∈ crossings k then -1 else 1

/-- The order of two legs by the row `r` at equal values of the row `t`. -/
def slopeGap (k : Fin 9) (back : Bool) (t r : ℕ) (p q : Fin 4) : ℤ :=
  planValue k back r p * |planValue k back t q| - planValue k back r q * |planValue k back t p|

/-- The pairs of legs on one side at the start, the one further to the right first. -/
def sidePairs : Fin 9 → List (Fin 4 × Fin 4) :=
  ![[(0, 1), (2, 3)], [(0, 1), (2, 3)], [(0, 3), (2, 1)], [(0, 3), (2, 1)], [(3, 0), (1, 2)],
    [(2, 0), (1, 3)], [(0, 3), (2, 1)], [(0, 2), (3, 1)], [(0, 3), (2, 1)]]

/-- Four times the weight of the ordinate of a corner in the determinant of two consecutive rows
with the depth, with the sign of the flip. -/
def rowWeight : Fin 9 → Fin 4 → Fin 4 → ℤ :=
  let e : Fin 4 → ℤ := ![2, 2, -2, -2]
  let r : Fin 4 → Fin 4 → ℤ := ![![4, 4, -4, -4], ![6, 6, -6, -6], e, e]
  ![![![1, -1, 1, -1], ![2, -4, 10, -8], e, e],
    ![![1, -1, 1, -1], ![15, -11, -1, -3], ![6, 2, -2, -6], e],
    r, r, r, ![![4, 4, -4, -4], e, e, e], r, ![e, e, e, e], r]

/-- Four times the gradients of the barycentric coordinates. -/
def gradientRow : Fin 4 → ℤ × ℤ × ℤ :=
  ![(0, -2, 1), (2, 0, -1), (0, 2, 1), (-2, 0, -1)]

/-- The triple product of integer rows. -/
def tripleProduct (a b c : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
    a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

theorem rowWeight_eq : ∀ (k : Fin 9) (back : Bool) (t : Fin 4) (m : Fin 4),
    flipSign k back * (bif t.val % 2 == 1 then
      tripleProduct (gradientRow m) (planRow k back t) (planRow k back (t + 1))
    else tripleProduct (gradientRow m) (planRow k back (t + 1)) (planRow k back t)) =
      rowWeight k t m := by
  decide +kernel

/-- **No row vanishes along a leg.** -/
theorem planValue_ne_zero : ∀ (k : Fin 9) (back : Bool) (t : Fin 5) (j : Fin 4),
    planValue k back t j ≠ 0 := by
  decide +kernel

/-- The start is a height of size one along every leg. -/
theorem abs_planValue_zero : ∀ (k : Fin 9) (back : Bool) (j : Fin 4),
    |planValue k back 0 j| = 1 := by
  decide +kernel

/-- The last shears leave the height of the model and the place along the coupon. -/
theorem planRow_last (k : Fin 9) (back : Bool) :
    planRow k back 3 = (1, 1, 0) ∧ planRow k back 4 = (0, 0, flipSign k back) :=
  ⟨rfl, rfl⟩

/-- **Legs turn where the table says.** -/
theorem turningLegs_iff : ∀ (k : Fin 9) (back : Bool) (s : Fin 2) (j : Fin 4),
    planValue k back (2 * s) j * planValue k back (2 * s + 2) j < 0 ↔ j ∈ turningLegs k back s := by
  decide +kernel

/-- The legs on one side at the start are paired as tabled. -/
theorem mem_sidePairs : ∀ (k : Fin 9) (back : Bool) (p q : Fin 4), p ≠ q →
    0 < planValue k back 0 p * planValue k back 0 q →
      (p, q) ∈ sidePairs k ∨ (q, p) ∈ sidePairs k := by
  decide +kernel

/-- **At the first shear legs cross where the table says.** -/
theorem crossings_first : ∀ (k : Fin 9) (back : Bool) (p q : Fin 4), (p, q) ∈ sidePairs k →
    0 < crossSign k 0 p q * slopeGap k back 0 1 p q := by
  decide +kernel

/-- **After the first shear legs cross where the table says**: two legs on one side change their
order between the ends of a stage exactly at a crossing. -/
theorem crossings_iff : ∀ (k : Fin 9) (back : Bool) (t : Fin 3) (p q : Fin 4), p ≠ q →
    0 < planValue k back (t + 1) p * planValue k back (t + 1) q →
      0 < crossSign k (t + 1) p q *
        (slopeGap k back (t + 1) (t + 2) p q * slopeGap k back (t + 1) t p q) := by
  decide +kernel

/-! ### The corners -/

/-- The direction of the two slits at the flip `k` of a crossing. -/
def flipDirection (k : Fin 9) : ℂ :=
  direction (if k.val < 4 then 1 / 4 else 3 / 4)

/-- The corners of the flip `k` of the crossing at `i`, in the order of its vertices. -/
def windowCorner (i : Fin (n - 1)) (k : Fin 9) (m : Fin 4) : ℂ :=
  position (crossingCentres i (flipDirection k)) (embed i ((lowFlip k).vertex m))

theorem windowCorner_eq (i : Fin (n - 1)) (k : Fin 9) (m : Fin 4) :
    windowCorner i k m =
      crossingMid i + (corners i).place (flipDirection k) ((lowFlip k).vertex m) :=
  Stages.position_embed i _ _

theorem exists_flipDirection (k : Fin 9) : ∃ ρ : ℝ, 7 / 10 ≤ ρ ∧ ρ ≤ 71 / 100 ∧
    flipDirection k = ⟨if k.val < 4 then ρ else -ρ, ρ⟩ := by
  have h₁ : (14 / 10 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₂ : Real.sqrt 2 ≤ 142 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  refine ⟨Real.sqrt 2 / 2, by linarith, by linarith, ?_⟩
  rw [flipDirection, direction]
  have e₁ : Real.pi * (1 / 4) = Real.pi / 4 := by ring
  have e₃ : Real.pi * (3 / 4) = Real.pi - Real.pi / 4 := by ring
  apply Complex.ext <;> split_ifs <;>
    simp only [e₁, e₃, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
      Real.sin_pi_div_four]

/-- The left neighbour of a crossing is above the line of the slots and the right one below. -/
theorem corners_im (i : Fin (n - 1)) :
    10 / 10001 ≤ (corners i).left.im ∧ (corners i).right.im ≤ -(10 / 10001) := by
  constructor
  · simp only [corners, Stages.gapLeft]
    split_ifs <;> simp [position, crossingMid, Stages.slots, slitDir] <;> norm_num
  · simp only [corners, Stages.gapRight]
    split_ifs <;> simp [position, crossingMid, Stages.slots, slitDir] <;> norm_num

/-- A row of the table over the reals. -/
def realRow (k : Fin 9) (back : Bool) (t : ℕ) : ℝ × ℝ × ℝ :=
  (((planRow k back t).1 : ℝ), ((planRow k back t).2.1 : ℝ), ((planRow k back t).2.2 : ℝ))

theorem dot3_realRow (k : Fin 9) (back : Bool) (t : ℕ) (j : Fin 4) :
    dot3 (realRow k back t) (-vertex j) = planValue k back t j := by
  fin_cases j <;> simp [dot3, realRow, planValue, legDirection, vertex]

theorem dot3_vertexForm_neg (a : Fin 4 → ℝ) (j : Fin 4) :
    dot3 (vertexForm a) (-vertex j) = (∑ m, a m) / 4 - a j := by
  have h := dot3_vertexForm_vertex a j
  simp only [dot3, Prod.fst_neg, Prod.snd_neg] at h ⊢
  linarith

/-- The height of a flip is the first row of its table. -/
theorem heightForm_planFlip (k : Fin 9) (back : Bool) :
    heightForm (planFlip k back).order = realRow k back 0 := by
  have hs : ∀ m, (placeHeight ((planFlip k back).order.symm m) : ℝ) =
      ((if ((planFlip k back).order.symm m).val % 2 = 1 then 1 else -1 : ℤ) : ℝ) := fun m => by
    generalize (planFlip k back).order.symm m = a
    fin_cases a <;> simp [placeHeight]
  have hz : ∀ (k : Fin 9) (back : Bool),
      let s := fun m => if ((planFlip k back).order.symm m).val % 2 = 1 then (1 : ℤ) else -1
      2 * (planRow k back 0).1 = s 1 - s 3 ∧ 2 * (planRow k back 0).2.1 = s 2 - s 0 ∧
        4 * (planRow k back 0).2.2 = s 0 - s 1 + s 2 - s 3 := by
    decide +kernel
  obtain ⟨h₁, h₂, h₃⟩ := hz k back
  replace h₁ := congrArg (fun x : ℤ => (x : ℝ)) h₁
  replace h₂ := congrArg (fun x : ℤ => (x : ℝ)) h₂
  replace h₃ := congrArg (fun x : ℤ => (x : ℝ)) h₃
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_ofNat, ← hs] at h₁ h₂ h₃
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [heightForm, vertexForm, baryGradient, Fin.sum_univ_four, realRow] <;> linarith

/-! ### The letters -/

/-- The place in a letter of a flip of the table. -/
def letterPlace (back : Bool) (k : Fin 9) : Fin 9 :=
  bif back then k.rev else k

/-- **The flips of a letter are those of the table**, at their corners. -/
theorem letterFlips_plan (i : Fin (n - 1)) (back : Bool) (k : Fin 9)
    (hj : (letterPlace back k).val < (Stages.letterFlips (i, back)).length) :
    position (Stages.letterPath (i, back) (Stages.turnTime back ((letterPlace back k).val + 1))) ∘
        ((Stages.letterFlips (i, back))[(letterPlace back k).val]).vertex = windowCorner i k ∧
      ((Stages.letterFlips (i, back))[(letterPlace back k).val]).order =
        (planFlip k back).order ∧
      ((Stages.letterFlips (i, back))[(letterPlace back k).val]).positive =
        (planFlip k back).positive := by
  have hc := fun s => Stages.centres_letter i back s
  cases back
  · refine ⟨funext fun m => ?_, ?_, ?_⟩ <;>
      simp only [letterPlace, cond_false, planFlip, Stages.letterFlips, List.getElem_map,
        Stages.windowFlips, List.getElem_ofFn, Flip.map, Function.comp_apply, Fin.eta]
    rw [show Stages.letterPath (i, false) _ = _ from hc _, cond_false, windowCorner, flipDirection]
    congr 4
    rw [Stages.turnTime, if_neg (by omega)]
    by_cases h : k.val < 4
    · rw [if_pos (by simp only [cond_false]; omega), if_pos h, Stages.smoothTransition_quarter]
    · rw [if_neg (by simp only [cond_false]; omega), if_pos (by omega), if_neg h,
        Stages.smoothTransition_three_quarters]
  · refine ⟨funext fun m => ?_, ?_, ?_⟩ <;>
      simp only [letterPlace, cond_true, planFlip, Stages.letterFlips, List.getElem_map,
        Stages.windowFlips, List.getElem_ofFn, Flip.map, Function.comp_apply, Fin.eta, Fin.rev_rev]
    rw [show Stages.letterPath (i, true) _ = _ from hc _, cond_true, windowCorner, flipDirection,
      show embed i (Stages.exchange ((lowFlip k).back.vertex m)) =
        Model.rename (Braid.BraidGroup.adjSwap n i) (embed i ((lowFlip k).vertex m)) from
          (congrFun (Stages.rename_embed i) ((lowFlip k).vertex m)).symm,
      Model.position_rename, Stages.crossingCentres_swap, neg_neg]
    congr 4
    rw [Stages.turnTime, if_neg (by omega)]
    by_cases h : k.val < 4
    · rw [if_neg (by simp only [cond_true, Fin.val_rev]; omega),
        if_pos (by simp only [Fin.val_rev]; omega), if_pos h,
        Stages.smoothTransition_three_quarters]
      norm_num
    · rw [if_pos (by simp only [cond_true, Fin.val_rev]; omega), if_neg h,
        Stages.smoothTransition_quarter]
      norm_num

/-- The screen sees a flip of a crossing with its sign. -/
theorem outward_mul_det3_window (i : Fin (n - 1)) (k : Fin 9) (back : Bool) :
    0 < outward (planFlip k back).positive * det3 (depthForm (windowCorner i k))
      (acrossForm (windowCorner i k)) (heightForm (planFlip k back).order) := by
  have hj : (letterPlace back k).val < (Stages.letterFlips (i, back)).length := by
    rw [Stages.length_letterFlips]
    exact (letterPlace back k).isLt
  obtain ⟨h₁, h₂, h₃⟩ := letterFlips_plan i back k hj
  have h := outward_mul_det3_forms (Stages.valid_letterFlips (i, back) hj)
    (Stages.isStage_letterFlips (i, back) ⟨(letterPlace back k).val, by omega⟩
      ⟨Stages.turnTime_le_succ _ _, le_rfl⟩)
  rwa [h₁, h₂, h₃] at h

section Window

variable (i : Fin (n - 1)) (k : Fin 9) (back : Bool)

/-- The determinant of two consecutive rows of the table with the depth of any corners. -/
theorem rowDet_depthForm (q : Fin 4 → ℂ) {t : ℕ} (ht : t < 4) :
    outward (planFlip k back).positive *
      ScreenShear.rowDet (depthForm q) (realRow k back) t =
        ∑ m, -(q m).im * (rowWeight k ⟨t, ht⟩ m / 4 : ℝ) := by
  have e : outward (planFlip k back).positive = ((flipSign k back : ℤ) : ℝ) := by
    rw [flipSign]
    cases (planFlip k back).positive <;> simp [outward]
  rw [e]
  simp only [← rowWeight_eq k back ⟨t, ht⟩]
  rcases Bool.eq_false_or_eq_true (t % 2 == 1) with h | h <;>
    simp [ScreenShear.rowDet, h, det3, depthForm, vertexForm, baryGradient, realRow,
      Fin.sum_univ_four, tripleProduct, gradientRow] <;> ring

/-- **The depth keeps the rows of the table on their sides.** -/
theorem rowDet_plan {t : ℕ} (ht : t < 4) :
    0 < outward (planFlip k back).positive *
      ScreenShear.rowDet (depthForm (windowCorner i k)) (realRow k back) t := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection k
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  rw [rowDet_depthForm k back _ ht]
  simp only [windowCorner_eq, hζ]
  interval_cases t <;> fin_cases k <;>
    simp [rowWeight, Fin.sum_univ_four, Corners.place, lowFlip, slitDir, crossingMid] <;>
    linarith

/-- Corners whose depth keeps the rows of the table on their sides have shears that give the
screen rows the directions of the table, up to positive factors. -/
theorem exists_planGains (q : Fin 4 → ℂ)
    (hR : ∀ t < 4, 0 < outward (planFlip k back).positive *
      ScreenShear.rowDet (depthForm q) (realRow k back) t)
    (hD : 0 < outward (planFlip k back).positive *
      det3 (depthForm q) (acrossForm q) (realRow k back 0)) :
    ∃ g : ℕ → ℝ × ℝ, ∃ μ : ℕ → ℝ, μ 0 = 1 ∧ (∀ t ≤ 4, 0 < μ t) ∧ ∀ v, ∀ t < 4,
      ScreenShear.kept t (ScreenShear.state g (ScreenShear.read (depthForm q) (acrossForm q)
          (realRow k back 0) v) t) = μ t * dot3 (realRow k back t) v ∧
      ScreenShear.moved t (ScreenShear.state g (ScreenShear.read (depthForm q) (acrossForm q)
          (realRow k back 0) v) (t + 1)) = μ (t + 1) * dot3 (realRow k back (t + 1)) v ∧
      ScreenShear.moved (t + 1) (ScreenShear.state g (ScreenShear.read (depthForm q)
          (acrossForm q) (realRow k back 0) v) (t + 1)) = μ t * dot3 (realRow k back t) v :=
  ScreenShear.exists_gains _ _ _ fun t ht =>
    pos_of_mul_pos_left (lt_of_lt_of_eq (mul_pos (hR t ht) hD)
      (by ring : _ = ScreenShear.rowDet (depthForm q) (realRow k back) t *
        det3 (depthForm q) (acrossForm q) (realRow k back 0) *
        (outward (planFlip k back).positive * outward (planFlip k back).positive)))
      (mul_self_nonneg _)

/-- **The shears of a flip**: they give the screen rows the directions of the table, up to
positive factors. -/
theorem exists_flipGains :
    ∃ g : ℕ → ℝ × ℝ, ∃ μ : ℕ → ℝ, μ 0 = 1 ∧ (∀ t ≤ 4, 0 < μ t) ∧ ∀ v, ∀ t < 4,
      ScreenShear.kept t (ScreenShear.state g (ScreenShear.read (depthForm (windowCorner i k))
          (acrossForm (windowCorner i k)) (heightForm (planFlip k back).order) v) t) =
        μ t * dot3 (realRow k back t) v ∧
      ScreenShear.moved t (ScreenShear.state g (ScreenShear.read (depthForm (windowCorner i k))
          (acrossForm (windowCorner i k)) (heightForm (planFlip k back).order) v) (t + 1)) =
        μ (t + 1) * dot3 (realRow k back (t + 1)) v ∧
      ScreenShear.moved (t + 1) (ScreenShear.state g (ScreenShear.read
          (depthForm (windowCorner i k)) (acrossForm (windowCorner i k))
          (heightForm (planFlip k back).order) v) (t + 1)) =
        μ t * dot3 (realRow k back t) v := by
  have hD := outward_mul_det3_window i k back
  rw [heightForm_planFlip] at hD ⊢
  exact exists_planGains k back _ (fun t ht => rowDet_plan i k back ht) hD

/-- The sign of the place across along a leg at the start. -/
def startAcross : Fin 9 → Fin 4 → ℝ :=
  ![![1, -1, -1, -1], ![1, 1, 1, -1], ![1, 1, 1, -1], ![1, -1, -1, -1], ![-1, 1, -1, 1],
    ![1, 1, 1, -1], ![1, 1, 1, -1], ![1, -1, -1, -1], ![1, -1, -1, -1]]

/-- The sign of the depth along a leg. -/
def depthSign : Fin 9 → Fin 4 → ℝ :=
  ![![-1, 1, 1, 1], ![-1, -1, -1, 1], ![-1, -1, -1, 1], ![-1, 1, 1, 1], ![-1, 1, -1, 1],
    ![-1, -1, -1, 1], ![-1, -1, -1, 1], ![-1, 1, 1, 1], ![-1, 1, 1, 1]]

/-- **The depth does not vanish along a leg.** -/
theorem depth_leg_pos (j : Fin 4) :
    0 < depthSign k j * dot3 (depthForm (windowCorner i k)) (-vertex j) := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection k
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  simp only [depthForm, dot3_vertexForm_neg, windowCorner_eq, hζ]
  fin_cases k <;> fin_cases j <;>
    simp [depthSign, Fin.sum_univ_four, Corners.place, lowFlip, slitDir, crossingMid] <;>
    linarith

/-- **The place across does not vanish along a leg at the start.** -/
theorem across_leg_pos (j : Fin 4) :
    0 < startAcross k j * dot3 (acrossForm (windowCorner i k)) (-vertex j) := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection k
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  have hm := abs_le.1 (corners i).axisAt_le
  have hl := (corners i).left_re
  have hl' := (corners i).left_re_ge
  have hr := (corners i).right_re
  have hr' := (corners i).right_re_le
  simp only [acrossForm, dot3_vertexForm_neg, windowCorner_eq, hζ]
  fin_cases k <;> fin_cases j <;>
    simp [startAcross, Fin.sum_univ_four, Corners.place, lowFlip, slitDir, crossingMid] <;>
    linarith

/-- **The legs on one side at the start have the tabled order across.** -/
theorem across_sidePair {p q : Fin 4} (h : (p, q) ∈ sidePairs k) :
    dot3 (acrossForm (windowCorner i k)) (-vertex q) <
      dot3 (acrossForm (windowCorner i k)) (-vertex p) := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection k
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  have hm := abs_le.1 (corners i).axisAt_le
  have hl := (corners i).left_re
  have hl' := (corners i).left_re_ge
  have hr := (corners i).right_re
  have hr' := (corners i).right_re_le
  simp only [acrossForm, dot3_vertexForm_neg, windowCorner_eq, hζ]
  fin_cases k <;> simp [sidePairs] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Fin.sum_univ_four, Corners.place, lowFlip, slitDir, crossingMid] <;>
    linarith

/-- **At a crossing the tabled leg is in front.** -/
theorem depth_crossing_lt {t : ℕ} {b f : Fin 4} (h : (t, b, f) ∈ crossings k) :
    dot3 (depthForm (windowCorner i k)) (-vertex b) * |(planValue k back t f : ℝ)| <
      dot3 (depthForm (windowCorner i k)) (-vertex f) * |(planValue k back t b : ℝ)| := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection k
  have hH := (corners i).high_ge
  simp only [depthForm, dot3_vertexForm_neg, windowCorner_eq, hζ]
  fin_cases k <;> simp [crossings] at h <;> rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    cases back <;>
    simp [planValue, planRow, startHeight, firstHeight, legDirection, flipSign, planFlip,
      Flip.back, Fin.sum_univ_four, Corners.place, lowFlip, slitDir, crossingMid] <;>
    linarith

end Window

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
