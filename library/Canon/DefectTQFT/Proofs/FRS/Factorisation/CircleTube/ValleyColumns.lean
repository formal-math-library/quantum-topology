/-
The columns of the two fields in the drawing with a valley.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ValleyRise

/-!
# The columns in the drawing with a valley

A column runs along the core to its time `s₀` and from there, within `ε / 16` of the pole, to the
slot of its field.  Along the core its place and depth are those of the turn about the pole and
its height is the rise; near the pole it is drawn at the depth of its distance along the core from
the pole, and it rises up to the slot.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.columnWay`: the distance along the core from the pole.
* `DefectTQFT.FRS.Horseshoe.columnAside`, `DefectTQFT.FRS.Horseshoe.columnRise`: its place beside
  the pole and its height near it.

## Main results

* `DefectTQFT.FRS.Horseshoe.valleyPull_columnStrand`: a column near the pole.
* `DefectTQFT.FRS.Horseshoe.exists_hasDerivAt_columnRise`: it rises.
* `DefectTQFT.FRS.Horseshoe.contDiffAt_valleyPull`: the pull is smooth over the slab.
-/

open Set Real RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

/-- The distance along the core from the pole at the time `s` of a column. -/
def columnWay (s : ℝ) : ℝ :=
  π / 2 * (1 - s) ^ 2

/-- The factor of the slot of a column. -/
def columnFactor (above : Bool) : ℝ :=
  if above then 1 else 3

/-- How far aside of its pole a column stands. -/
def columnAside (above : Bool) (l s₀ s : ℝ) : ℝ :=
  l / 16 * CapPiece.fieldMap (columnFactor above * columnReach s₀ s, columnReach s₀ s) 0

/-- How far a column has left the core upwards. -/
def columnAbove (l s₀ s : ℝ) : ℝ :=
  l / 16 * (columnReach s₀ s + 2 * CapPiece.fieldShift (5 / 4) (columnReach s₀ s))

/-- The height of a column near its pole. -/
def columnRise (ε l s₀ s : ℝ) : ℝ :=
  columnAbove l s₀ s + valleyShift ε (columnWay s)

variable {ε l s₀ s : ℝ}

/-- The angle of a column, by its way. -/
theorem columnTurn_eq (b above : Bool) (s : ℝ) :
    columnTurn b above s = capAngle b - side b * (side above * columnWay s) := by
  rw [columnTurn, columnWay]
  ring

/-- A column beside its pole. -/
theorem columnStrand_eq (b above : Bool) :
    columnStrand b above l s₀ s = (capAngle b - side b * (side above * columnWay s),
      -side b * columnAbove l s₀ s, columnAside above l s₀ s) := by
  simp only [columnStrand, windowPlace, columnAbove, columnAside, columnFactor, columnWay,
    CapPiece.fieldMap, Prod.mk_add_mk, add_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ring
  · simp
  · rfl

/-- Up to the slot a column keeps within `3 / 16 l` of the core. -/
theorem columnAside_mem (hl : 0 < l) (h₀ : s₀ < 1) (hs : s ≤ 1) (above : Bool) :
    |columnAside above l s₀ s| ≤ 3 / 16 * l ∧ columnAbove l s₀ s ∈ Icc 0 (3 / 16 * l) := by
  set r := columnReach s₀ s
  obtain ⟨r0, r1⟩ : 0 ≤ r ∧ r ≤ 1 := ⟨columnReach_nonneg h₀ s, columnReach_le_one h₀ hs⟩
  have g0 := smoothTransition.nonneg (8 * r)
  have g1 := smoothTransition.le_one (8 * r)
  have e0 := smoothTransition.nonneg (5 / 4 * r)
  have e1 := smoothTransition.le_one (5 / 4 * r)
  refine ⟨?_, ?_⟩
  · rw [columnAside, abs_mul, abs_of_pos (by positivity : 0 < l / 16)]
    refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ (3 : ℝ)) (by positivity)).trans (le_of_eq (by ring))
    cases above <;> simp [CapPiece.fieldMap, CapPiece.fieldShift, columnFactor, abs_le] <;>
      constructor <;> linarith
  · simp only [columnAbove, CapPiece.fieldShift, mem_Icc]
    constructor <;> nlinarith

/-- The slice angle near a pole. -/
theorem sliceAngle_near_pole (b : Bool) {h v z : ℝ} (hh : |h| ≤ 1 / 5) (hv : |v| ≤ 1 / 5) :
    sliceAngle (h, (if b then 0 else π) + v, z) = capAngle b - side b * h := by
  have hq : v ^ 2 + h ^ 2 ≤ 49 / 400 := by
    nlinarith [sq_abs h, sq_abs v, abs_nonneg h, abs_nonneg v]
  cases b
  · have e := (spirals_near (h := h) (x := π + v) (z := 0)).1 (by rwa [add_sub_cancel_left])
    simp [sliceAngle, e, capAngle, side]
  · have e := (spirals_near (h := h) (x := v) (z := 0)).2 hq
    simp [sliceAngle, e, capAngle, side]

/-- The pull of a point within `ε / 16` of a pole along the core and at most `4 ε` above it. -/
theorem valleyPull_nearPole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {h a v : ℝ}
    (hh : |h| ≤ ε / 16) (ha : a ∈ Icc 0 (4 * ε)) (hv : |v| ≤ 1 / 20) :
    valleyPull ε (capAngle b - side b * h, -side b * a, v) =
      columnUndo ε (h, (if b then 0 else π) + v, a + valleyShift ε h) := by
  have hπ := pi_gt_three
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  rw [valleyPull_pole hε hε1 b ⟨h1, by linarith⟩ ha.1 (hv.trans (by norm_num)), valleyWeight,
    lowerWeight_div_of_ge hε (show -(ε / 16) ≤ h from h1),
    shearCutoff_eq_one hε (hh.trans (by linarith))
      (by cases b <;> simp <;> constructor <;> linarith) (by rw [abs_of_nonneg ha.1]; exact ha.2),
    sliceAngle_near_pole b (hh.trans (by linarith)) (hv.trans (by norm_num))]
  have : valleyShift ε (capAngle b - side b * h) = valleyShift ε h := by
    cases b
    · simp [capAngle, side]
    · simp [capAngle, side, valleyShift_pi_sub]
  rw [this, sub_zero, one_mul, one_mul]

/-- **A column near its pole**: at the depth of its distance from the pole. -/
theorem valleyPull_columnStrand (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (b above : Bool) (h₀ : s₀ < 1) (hs : s ≤ 1)
    (hway : (1 - s) ^ 2 ≤ ε / 32) :
    valleyPull ε (columnStrand b above l s₀ s) = columnUndo ε (side above * columnWay s,
      (if b then 0 else π) + columnAside above l s₀ s, columnRise ε l s₀ s) := by
  obtain ⟨hA, hB0, hB1⟩ := columnAside_mem hl h₀ hs above
  have hw : |side above * columnWay s| ≤ ε / 16 := by
    have h0 : 0 ≤ columnWay s := mul_nonneg (by positivity) (sq_nonneg _)
    have h1 : columnWay s ≤ ε / 16 := by
      rw [columnWay]
      nlinarith [pi_lt_d2, mul_le_mul_of_nonneg_left hway (show 0 ≤ π / 2 by positivity)]
    cases above <;> simp [side, abs_of_nonneg h0, h1]
  rw [columnStrand_eq, valleyPull_nearPole hε hε1 b hw ⟨hB0, by linarith⟩ (hA.trans (by linarith))]
  have : valleyShift ε (side above * columnWay s) = valleyShift ε (columnWay s) := by
    cases above <;> simp [side, valleyShift_neg]
  rw [this, columnRise]

theorem hasDerivAt_columnWay (s : ℝ) : HasDerivAt columnWay (-(π * (1 - s))) s :=
  (((hasDerivAt_id' s).const_sub 1).pow 2).const_mul (π / 2) |>.congr_deriv (by simp; ring)

/-- A column leaves the core upwards. -/
theorem exists_hasDerivAt_columnAbove (hl : 0 < l) (h₀ : s₀ < 1) (s : ℝ) :
    ∃ a, HasDerivAt (columnAbove l s₀) a s ∧ 0 ≤ a ∧ (s₀ < s → 0 < a) := by
  obtain ⟨r, hr, r0, r1⟩ := exists_hasDerivAt_columnReach h₀ s
  set y := columnReach s₀ s
  have hf : HasDerivAt (CapPiece.fieldShift (5 / 4))
      (deriv smoothTransition (5 / 4 * y) * (5 / 4)) y :=
    ((hasDerivAt_smoothTransition _).comp (h := fun y => (5 / 4 : ℝ) * y) y
      ((hasDerivAt_id' y).const_mul (5 / 4 : ℝ))).congr_deriv (by simp)
  have h := (hr.add ((hf.comp s hr).const_mul 2)).const_mul (l / 16)
  refine ⟨_, h, ?_, fun hs => ?_⟩
  · have := deriv_smoothTransition_nonneg (5 / 4 * y)
    positivity
  · have := deriv_smoothTransition_nonneg (5 / 4 * y)
    have := r1 hs
    positivity

/-- **A column rises near its pole.** -/
theorem exists_hasDerivAt_columnRise (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (h₀ : s₀ < 1) (hs : s ≤ 1) (hway : (1 - s) ^ 2 ≤ ε / 32) :
    ∃ a q p, HasDerivAt (columnAbove l s₀) a s ∧ 0 ≤ a ∧
      HasDerivAt (valleyShift ε) q (columnWay s) ∧ q ≤ 0 ∧
      HasDerivAt (columnRise ε l s₀) p s ∧ p = a + q * -(π * (1 - s)) ∧ 0 < p := by
  have hπ := pi_gt_three
  have hw0 : 0 ≤ columnWay s := mul_nonneg (by positivity) (sq_nonneg _)
  have hw1 : columnWay s ≤ ε / 16 := by
    rw [columnWay]
    nlinarith [pi_lt_d2, mul_le_mul_of_nonneg_left hway (show 0 ≤ π / 2 by positivity)]
  obtain ⟨a, ha, a0, a1⟩ := exists_hasDerivAt_columnAbove hl h₀ s
  obtain ⟨q, hq, -, q0, q1⟩ := exists_hasDerivAt_valleyRise_lower hε hε1 (u := columnWay s)
    ⟨by linarith, by linarith⟩
  have hq' : HasDerivAt (valleyShift ε) q (columnWay s) :=
    hq.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds (show -(ε / 16) < columnWay s by linarith)] with y hy
      exact (valleyRise_of_ge hε (le_of_lt hy) y).symm)
  refine ⟨a, q, _, ha, a0, hq', q0 hw0, ha.add (hq'.comp s (hasDerivAt_columnWay s)), rfl, ?_⟩
  have h1 : 0 ≤ q * -(π * (1 - s)) :=
    mul_nonneg_of_nonpos_of_nonpos (q0 hw0) (neg_nonpos.2 (mul_nonneg pi_pos.le (by linarith)))
  rcases eq_or_lt_of_le hs with rfl | h
  · linarith [a1 h₀]
  · have hc : ε / 960 < cos (columnWay s) := by
      nlinarith [one_sub_sq_div_two_le_cos (x := columnWay s)]
    have : 0 < q * -(π * (1 - s)) := mul_pos_of_neg_of_neg
      (q1 (mul_pos (by positivity) (pow_pos (by linarith) 2)) hc)
      (neg_neg_of_pos (mul_pos pi_pos (by linarith)))
    linarith

/-! ### Smoothness -/

/-- The pull is smooth over the slab. -/
theorem contDiffAt_valleyPull (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {q : ℝ × ℝ × ℝ}
    (hq : (polesUndo ε (spiralsUndo (tubeUndo q))).2.1 ∈ Ioo (-(1 / 16)) (π + 1 / 16)) :
    ContDiffAt ℝ ∞ (valleyPull ε) q := by
  have h1 : ContDiff ℝ ∞ spiralsUndo := (contDiff_spiral 0 1).comp (contDiff_spiral π (-1))
  have h2 : ContDiff ℝ ∞ (valleyShear ε) :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk
      (contDiff_snd.snd.add (contDiff_valleyWeight hε)))
  have h3 : ContDiff ℝ ∞ (discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius (ε / 80))) :=
    contDiff_discTurn _ contDiff_const (contDiff_middleRadius (by positivity))
  have hs : ContDiff ℝ ∞ (bendUndo ε ∘ valleyShear ε ∘
      discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius (ε / 80)) ∘ polesUndo ε ∘ spiralsUndo ∘
        tubeUndo) :=
    contDiff_bendUndo.comp (h2.comp (h3.comp
      (contDiff_polesUndo.comp (h1.comp contDiff_tubeUndo))))
  refine ContDiffAt.comp q (contDiffAt_columnUndo ?_) hs.contDiffAt
  obtain ⟨e, -⟩ := discTurn_near (R := ε / 20) (by positivity) (c := π / 2)
    (φ := fun _ => -(π / 2)) (ρ := middleRadius (ε / 80))
    (fun t ht => middleRadius_of_ge (by positivity) (le_of_eq_of_le (by ring) ht))
    (polesUndo ε (spiralsUndo (tubeUndo q)))
  obtain ⟨e1, e2⟩ := abs_le.1 e
  show (discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius (ε / 80))
    (polesUndo ε (spiralsUndo (tubeUndo q)))).2.1 ∈ _
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

end DefectTQFT.FRS.Horseshoe

end
