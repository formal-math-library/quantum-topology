/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Model
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The height of the model tetrahedron along a slanted direction

Seen along a direction `(a, b, 1)` with `|a|` and `|b|` below `1 / 2` the model tetrahedron is a
quadrilateral, and every line of this direction goes from the two faces through the edge `13` to
the two through the edge `02`.  For every positive width `ε` the lens height of that width
increases strictly along all these lines from `0` to `1`; it is affine in the vertical coordinate
from the depth `ε` on and smooth away from the edges.

## Main definitions

* `DefectTQFT.MoveBall.solid`: the closed model tetrahedron.
* `DefectTQFT.MoveBall.lowerDepth`, `DefectTQFT.MoveBall.upperDepth`: the depths.
* `DefectTQFT.MoveBall.lensHeight`: the height.
* `DefectTQFT.MoveBall.IsSlope`, `DefectTQFT.MoveBall.along`: the directions and their lines.

## Main results

* `DefectTQFT.MoveBall.lensHeight_lt`, `DefectTQFT.MoveBall.lensHeight_add_le`: the height
  increases along a line, at a positive rate inside.
* `DefectTQFT.MoveBall.exists_lower`, `DefectTQFT.MoveBall.exists_upper`: the ends of a line.
* `DefectTQFT.MoveBall.contDiffAt_lensHeight`: smoothness.
* `DefectTQFT.MoveBall.lensHeight_middle`: the height away from the faces.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary)

/-- The closed model tetrahedron. -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {w | ∀ i, 0 ≤ bary w i}

/-- The depth below the faces through the edge `13`. -/
def lowerDepth (w : ℝ × ℝ × ℝ) : ℝ :=
  1 + w.2.2 - 2 * |w.2.1|

/-- The depth below the faces through the edge `02`. -/
def upperDepth (w : ℝ × ℝ × ℝ) : ℝ :=
  1 - w.2.2 - 2 * |w.1|

theorem lowerDepth_eq (w : ℝ × ℝ × ℝ) : lowerDepth w = 4 * min (bary w 0) (bary w 2) := by
  rcases le_total w.2.1 0 with h | h
  · rw [lowerDepth, abs_of_nonpos h, min_eq_right] <;> simp [bary] <;> linarith
  · rw [lowerDepth, abs_of_nonneg h, min_eq_left] <;> simp [bary] <;> linarith

theorem upperDepth_eq (w : ℝ × ℝ × ℝ) : upperDepth w = 4 * min (bary w 1) (bary w 3) := by
  rcases le_total w.1 0 with h | h
  · rw [upperDepth, abs_of_nonpos h, min_eq_left] <;> simp [bary] <;> linarith
  · rw [upperDepth, abs_of_nonneg h, min_eq_right] <;> simp [bary] <;> linarith

theorem mem_solid_iff {w : ℝ × ℝ × ℝ} :
    w ∈ solid ↔ 0 ≤ lowerDepth w ∧ 0 ≤ upperDepth w := by
  rw [lowerDepth_eq, upperDepth_eq]
  simp only [solid, mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 4 by norm_num), le_min_iff]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨⟨h0, h2⟩, h1, h3⟩, fun ⟨⟨h0, h2⟩, h1, h3⟩ => ⟨h0, h1, h2, h3⟩⟩

theorem isClosed_solid : IsClosed solid := by
  simp only [solid, ofPred_forall]
  refine isClosed_iInter fun i => isClosed_le continuous_const ?_
  fin_cases i <;> simp [bary] <;> fun_prop

/-- In the tetrahedron the vertical coordinate is between `-1` and `1`. -/
theorem abs_vertical_le {w : ℝ × ℝ × ℝ} (h : w ∈ solid) : |w.2.2| ≤ 1 := by
  obtain ⟨hA, hB⟩ := mem_solid_iff.1 h
  simp only [lowerDepth, upperDepth] at hA hB
  have := abs_nonneg w.1
  have := abs_nonneg w.2.1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Saturation and the height -/

/-- The depth at which the height becomes affine in the vertical coordinate. -/
def band : ℝ :=
  1 / 10000000

theorem band_pos : 0 < band := by
  norm_num [band]

/-- A depth, saturated at `ε`. -/
def saturate (ε d : ℝ) : ℝ :=
  d + (ε - d) * Real.smoothTransition (2 * d / ε - 1)

/-- The lens height of width `ε`: `0` on the faces through `13`, `1` on those through `02`. -/
def lensHeight (ε : ℝ) (w : ℝ × ℝ × ℝ) : ℝ :=
  saturate ε (lowerDepth w) * (1 + w.2.2 / 4) /
    (saturate ε (lowerDepth w) * (1 + w.2.2 / 4) + saturate ε (upperDepth w) * (1 - w.2.2 / 4))

theorem contDiff_saturate (ε : ℝ) : ContDiff ℝ ∞ (saturate ε) :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const ε).sub
      contDiff_const)))

variable {ε : ℝ} (hε : 0 < ε)

include hε in
theorem saturate_of_le {d : ℝ} (h : d ≤ ε / 2) : saturate ε d = d := by
  rw [saturate, Real.smoothTransition.zero_of_nonpos]
  · ring
  · rw [sub_nonpos, div_le_one hε]
    linarith

include hε in
theorem saturate_of_ge {d : ℝ} (h : ε ≤ d) : saturate ε d = ε := by
  rw [saturate, Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_sub_iff_add_le, le_div_iff₀ hε]
    linarith

include hε in
theorem saturate_mono : Monotone (saturate ε) := by
  intro a b h
  rcases le_or_gt ε b with hb | hb
  · rw [saturate_of_ge hε hb]
    rcases le_or_gt ε a with ha | ha
    · rw [saturate_of_ge hε ha]
    · have := Real.smoothTransition.le_one (2 * a / ε - 1)
      simp only [saturate]
      nlinarith
  · have hm : Real.smoothTransition (2 * a / ε - 1) ≤ Real.smoothTransition (2 * b / ε - 1) :=
      Real.smoothTransition.monotone (by gcongr)
    have := Real.smoothTransition.le_one (2 * a / ε - 1)
    simp only [saturate]
    nlinarith

include hε in
theorem saturate_zero : saturate ε 0 = 0 :=
  saturate_of_le hε (by linarith)

include hε in
theorem saturate_nonneg {d : ℝ} (h : 0 ≤ d) : 0 ≤ saturate ε d := by
  simpa [saturate_zero hε] using saturate_mono hε h

include hε in
theorem saturate_pos {d : ℝ} (h : 0 < d) : 0 < saturate ε d := by
  rcases le_or_gt d (ε / 2) with h' | h'
  · rwa [saturate_of_le hε h']
  · calc (0 : ℝ) < ε / 2 := half_pos hε
      _ = saturate ε (ε / 2) := (saturate_of_le hε le_rfl).symm
      _ ≤ saturate ε d := saturate_mono hε h'.le

include hε in
theorem saturate_le (d : ℝ) : saturate ε d ≤ ε := by
  rcases le_or_gt ε d with h | h
  · exact (saturate_of_ge hε h).le
  · exact (saturate_mono hε h.le).trans (saturate_of_ge hε le_rfl).le

theorem continuous_lowerDepth : Continuous lowerDepth := by
  unfold lowerDepth
  fun_prop

theorem continuous_upperDepth : Continuous upperDepth := by
  unfold upperDepth
  fun_prop

include hε in
theorem weights_nonneg {w : ℝ × ℝ × ℝ} (h : w ∈ solid) :
    0 ≤ saturate ε (lowerDepth w) * (1 + w.2.2 / 4) ∧
      0 ≤ saturate ε (upperDepth w) * (1 - w.2.2 / 4) := by
  obtain ⟨hA, hB⟩ := mem_solid_iff.1 h
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_vertical_le h)
  exact ⟨mul_nonneg (saturate_nonneg hε hA) (by linarith),
    mul_nonneg (saturate_nonneg hε hB) (by linarith)⟩

include hε in
theorem lensHeight_mem {w : ℝ × ℝ × ℝ} (h : w ∈ solid) : lensHeight ε w ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hN, hM⟩ := weights_nonneg hε h
  exact ⟨div_nonneg hN (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

include hε in
theorem lensHeight_lower {w : ℝ × ℝ × ℝ} (h : lowerDepth w = 0) : lensHeight ε w = 0 := by
  simp [lensHeight, h, saturate_zero hε]

include hε in
theorem lensHeight_upper {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) (hA : 0 < lowerDepth w)
    (h : upperDepth w = 0) : lensHeight ε w = 1 := by
  obtain ⟨h₁, -⟩ := abs_le.1 (abs_vertical_le hw)
  have := mul_pos (saturate_pos hε hA) (show 0 < 1 + w.2.2 / 4 by linarith)
  simp [lensHeight, h, saturate_zero hε, this.ne']

include hε in
/-- Off the edges the denominator of the height is positive. -/
theorem denom_pos {w : ℝ × ℝ × ℝ} (hw : w ∈ solid)
    (h : 0 < lowerDepth w ∨ 0 < upperDepth w) :
    0 < saturate ε (lowerDepth w) * (1 + w.2.2 / 4) +
      saturate ε (upperDepth w) * (1 - w.2.2 / 4) := by
  obtain ⟨hN, hM⟩ := weights_nonneg hε hw
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_vertical_le hw)
  rcases h with h | h
  · linarith [mul_pos (saturate_pos hε h) (show 0 < 1 + w.2.2 / 4 by linarith)]
  · linarith [mul_pos (saturate_pos hε h) (show 0 < 1 - w.2.2 / 4 by linarith)]

include hε in
theorem continuousAt_lensHeight {w : ℝ × ℝ × ℝ} (hw : w ∈ solid)
    (h : 0 < lowerDepth w ∨ 0 < upperDepth w) : ContinuousAt (lensHeight ε) w := by
  have hl : Continuous fun v => saturate ε (lowerDepth v) * (1 + v.2.2 / 4) :=
    ((contDiff_saturate ε).continuous.comp continuous_lowerDepth).mul (by fun_prop)
  have hu : Continuous fun v => saturate ε (upperDepth v) * (1 - v.2.2 / 4) :=
    ((contDiff_saturate ε).continuous.comp continuous_upperDepth).mul (by fun_prop)
  exact hl.continuousAt.div (hl.add hu).continuousAt (denom_pos hε hw h).ne'

include hε in
/-- Away from the faces the height is affine in the vertical coordinate. -/
theorem lensHeight_middle {w : ℝ × ℝ × ℝ} (hA : ε ≤ lowerDepth w)
    (hB : ε ≤ upperDepth w) : lensHeight ε w = (1 + w.2.2 / 4) / 2 := by
  rw [lensHeight, saturate_of_ge hε hA, saturate_of_ge hε hB, ← mul_add,
    mul_div_mul_left _ _ hε.ne']
  ring

include hε in
/-- **The height is smooth** where every depth is smooth or saturated. -/
theorem contDiffAt_lensHeight {w : ℝ × ℝ × ℝ} (hw : w ∈ solid)
    (h : 0 < lowerDepth w ∨ 0 < upperDepth w) (hA : w.2.1 ≠ 0 ∨ ε < lowerDepth w)
    (hB : w.1 ≠ 0 ∨ ε < upperDepth w) : ContDiffAt ℝ ∞ (lensHeight ε) w := by
  have key : ∀ (f : ℝ × ℝ × ℝ → ℝ), Continuous f → (ContDiffAt ℝ ∞ f w ∨ ε < f w) →
      ContDiffAt ℝ ∞ (fun v => saturate ε (f v)) w := by
    rintro f hc (hf | hf)
    · exact (contDiff_saturate ε).contDiffAt.comp w hf
    · exact (contDiffAt_const (c := ε)).congr_of_eventuallyEq
        ((hc.continuousAt.eventually (lt_mem_nhds hf)).mono fun v hv => saturate_of_ge hε hv.le)
  have hz : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ × ℝ => v.2.2 / 4) w :=
    ((contDiff_snd.comp contDiff_snd).div_const 4).contDiffAt
  have hl := key lowerDepth continuous_lowerDepth (hA.imp_left fun hy => by
    exact (contDiffAt_const.add (contDiff_snd.comp contDiff_snd).contDiffAt).sub
      (contDiffAt_const.mul ((contDiffAt_abs hy).comp w (contDiff_fst.comp contDiff_snd).contDiffAt)))
  have hu := key upperDepth continuous_upperDepth (hB.imp_left fun hx => by
    exact (contDiffAt_const.sub (contDiff_snd.comp contDiff_snd).contDiffAt).sub
      (contDiffAt_const.mul ((contDiffAt_abs hx).comp w contDiffAt_fst)))
  have hN := hl.mul ((contDiffAt_const (c := (1 : ℝ))).add hz)
  exact hN.div (hN.add (hu.mul ((contDiffAt_const (c := (1 : ℝ))).sub hz)))
    (denom_pos hε hw h).ne'

/-! ### The lines of a direction -/

/-- A direction `(a, b, 1)` by which the tetrahedron is seen as a quadrilateral. -/
def IsSlope (e : ℝ × ℝ) : Prop :=
  |e.1| ≤ 1 / 6 ∧ |e.2| ≤ 1 / 6

/-- The point at the vertical distance `t` from `w` on its line. -/
def along (e : ℝ × ℝ) (w : ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  w + t • (e.1, e.2, 1)

@[simp] theorem along_zero (e : ℝ × ℝ) (w : ℝ × ℝ × ℝ) : along e w 0 = w := by
  simp [along]

theorem along_along (e : ℝ × ℝ) (w : ℝ × ℝ × ℝ) (s t : ℝ) :
    along e (along e w s) t = along e w (s + t) := by
  simp [along, add_smul, add_assoc]

theorem along_vertical (e : ℝ × ℝ) (w : ℝ × ℝ × ℝ) (t : ℝ) :
    (along e w t).2.2 = w.2.2 + t := by
  simp [along]

theorem IsSlope.abs_lt {e : ℝ × ℝ} (he : IsSlope e) : |e.1| < 1 / 2 ∧ |e.2| < 1 / 2 :=
  ⟨he.1.trans_lt (by norm_num), he.2.trans_lt (by norm_num)⟩

/-- The depth below the lower faces grows along a line at the rate `1 - 2 |b|` at least. -/
theorem lowerDepth_add_le (e : ℝ × ℝ) (w : ℝ × ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lowerDepth w + (1 - 2 * |e.2|) * t ≤ lowerDepth (along e w t) := by
  have h := abs_add_le w.2.1 (t * e.2)
  rw [abs_mul, abs_of_nonneg ht] at h
  simp [lowerDepth, along]
  linarith

/-- The depth below the upper faces falls along a line at the rate `1 - 2 |a|` at least. -/
theorem upperDepth_add_le (e : ℝ × ℝ) (w : ℝ × ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    upperDepth (along e w t) + (1 - 2 * |e.1|) * t ≤ upperDepth w := by
  have h := abs_add_le (w.1 + t * e.1) (-(t * e.1))
  rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg ht] at h
  simp [upperDepth, along]
  linarith

variable {e : ℝ × ℝ} {w : ℝ × ℝ × ℝ}

include hε in
/-- **The height increases strictly along a line.** -/
theorem lensHeight_lt (he : |e.1| < 1 / 2 ∧ |e.2| < 1 / 2) {t : ℝ} (ht : 0 < t) (hw : w ∈ solid)
    (hw' : along e w t ∈ solid) : lensHeight ε w < lensHeight ε (along e w t) := by
  obtain ⟨hA, hB⟩ := mem_solid_iff.1 hw
  obtain ⟨hA', hB'⟩ := mem_solid_iff.1 hw'
  have hlow := lowerDepth_add_le e w ht.le
  have hupp := upperDepth_add_le e w ht.le
  have hra := mul_pos (show 0 < 1 - 2 * |e.1| by linarith [he.1]) ht
  have hrb := mul_pos (show 0 < 1 - 2 * |e.2| by linarith [he.2]) ht
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_vertical_le hw)
  obtain ⟨h₁', h₂'⟩ := abs_le.1 (abs_vertical_le hw')
  have hz := along_vertical e w t
  set w' := along e w t
  set N := saturate ε (lowerDepth w) * (1 + w.2.2 / 4)
  set M := saturate ε (upperDepth w) * (1 - w.2.2 / 4)
  set N' := saturate ε (lowerDepth w') * (1 + w'.2.2 / 4)
  set M' := saturate ε (upperDepth w') * (1 - w'.2.2 / 4)
  have hN' : 0 < N' := mul_pos (saturate_pos hε (by linarith)) (by linarith)
  have hM : 0 < M := mul_pos (saturate_pos hε (by linarith)) (by linarith)
  have hN : N < N' := by
    have h := saturate_mono hε (show lowerDepth w ≤ lowerDepth w' by linarith)
    have := saturate_pos hε (show 0 < lowerDepth w' by linarith)
    have := saturate_nonneg hε hA
    simp only [N, N']
    nlinarith
  have hM' : M' ≤ M := by
    have h := saturate_mono hε (show upperDepth w' ≤ upperDepth w by linarith)
    have := saturate_nonneg hε hB'
    simp only [M, M']
    nlinarith
  obtain ⟨hN0, -⟩ := weights_nonneg hε hw
  obtain ⟨-, hM0⟩ := weights_nonneg hε hw'
  change 0 ≤ N at hN0
  change 0 ≤ M' at hM0
  show N / (N + M) < N' / (N' + M')
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

include hε in
/-- **The height grows along a line at a positive rate inside**, which does not depend on the
direction. -/
theorem lensHeight_add_le (he : |e.1| ≤ 1 / 2 ∧ |e.2| ≤ 1 / 2) {t : ℝ} (ht : 0 ≤ t)
    (hw : w ∈ solid) (hw' : along e w t ∈ solid)
    (h : 0 < lowerDepth w ∧ 0 < upperDepth w) :
    lensHeight ε w + saturate ε (lowerDepth w) *
        (saturate ε (upperDepth w) * (1 - w.2.2 / 4)) / (16 * ε ^ 2) * t ≤
      lensHeight ε (along e w t) := by
  obtain ⟨-, hB'⟩ := mem_solid_iff.1 hw'
  obtain ⟨z₀, z₁⟩ := abs_le.1 (abs_vertical_le hw)
  obtain ⟨z₀', z₁'⟩ := abs_le.1 (abs_vertical_le hw')
  have hz := along_vertical e w t
  have hlow := lowerDepth_add_le e w ht
  have hupp := upperDepth_add_le e w ht
  have hra := mul_nonneg (show 0 ≤ 1 - 2 * |e.1| by linarith [he.1]) ht
  have hrb := mul_nonneg (show 0 ≤ 1 - 2 * |e.2| by linarith [he.2]) ht
  set w' := along e w t
  have sA := saturate_pos hε h.1
  have sB := saturate_pos hε h.2
  have sA' := saturate_mono hε (show lowerDepth w ≤ lowerDepth w' by linarith)
  have sB' := saturate_mono hε (show upperDepth w' ≤ upperDepth w by linarith)
  have hB0 := saturate_nonneg hε hB'
  set N := saturate ε (lowerDepth w) * (1 + w.2.2 / 4)
  set M := saturate ε (upperDepth w) * (1 - w.2.2 / 4)
  set N' := saturate ε (lowerDepth w') * (1 + w'.2.2 / 4)
  set M' := saturate ε (upperDepth w') * (1 - w'.2.2 / 4)
  have hN : 0 < N := mul_pos sA (by linarith)
  have hM : 0 < M := mul_pos sB (by linarith)
  have hN' : N + saturate ε (lowerDepth w) * (t / 4) ≤ N' :=
    calc N + saturate ε (lowerDepth w) * (t / 4)
        = saturate ε (lowerDepth w) * (1 + w'.2.2 / 4) := by simp only [N, hz]; ring
      _ ≤ N' := mul_le_mul_of_nonneg_right sA' (by linarith)
  have hM' : M' ≤ M := mul_le_mul sB' (by linarith) (by linarith) sB.le
  have hM0 : 0 ≤ M' := mul_nonneg hB0 (by linarith)
  have hstep : 0 ≤ saturate ε (lowerDepth w) * (t / 4) := mul_nonneg sA.le (by linarith)
  have hden : N + M ≤ 2 * ε :=
    calc N + M ≤ ε * (1 + w.2.2 / 4) + ε * (1 - w.2.2 / 4) :=
          add_le_add (mul_le_mul_of_nonneg_right (saturate_le hε _) (by linarith))
            (mul_le_mul_of_nonneg_right (saturate_le hε _) (by linarith))
      _ = 2 * ε := by ring
  have hden' : N' + M' ≤ 2 * ε :=
    calc N' + M' ≤ ε * (1 + w'.2.2 / 4) + ε * (1 - w'.2.2 / 4) :=
          add_le_add (mul_le_mul_of_nonneg_right (saturate_le hε _) (by linarith))
            (mul_le_mul_of_nonneg_right (saturate_le hε _) (by linarith))
      _ = 2 * ε := by ring
  show N / (N + M) + saturate ε (lowerDepth w) * M / (16 * ε ^ 2) * t ≤ N' / (N' + M')
  have hd : (N + M) * (N' + M') ≤ 4 * ε ^ 2 :=
    (mul_le_mul hden hden' (by linarith) (by linarith)).trans_eq (by ring)
  have hgain : saturate ε (lowerDepth w) * (t / 4) * M ≤ N' * M - N * M' := by
    linarith [mul_le_mul_of_nonneg_right hN' hM.le, mul_le_mul_of_nonneg_left hM' hN.le]
  have hpos : 0 < (N + M) * (N' + M') := mul_pos (by linarith) (by linarith)
  have e₁ : N' / (N' + M') - N / (N + M) = (N' * M - N * M') / ((N + M) * (N' + M')) := by
    rw [div_sub_div _ _ (by linarith) (by linarith)]
    ring
  have e₂ : saturate ε (lowerDepth w) * M / (16 * ε ^ 2) * t ≤
      (N' * M - N * M') / ((N + M) * (N' + M')) := by
    rw [le_div_iff₀ hpos]
    refine (mul_le_mul_of_nonneg_left hd (mul_nonneg (div_nonneg
      (mul_pos sA hM).le (by positivity)) ht)).trans ?_
    rw [show saturate ε (lowerDepth w) * M / (16 * ε ^ 2) * t * (4 * ε ^ 2) =
      saturate ε (lowerDepth w) * (t / 4) * M by field_simp; ring]
    exact hgain
  linarith

variable (he : IsSlope e)

include he in
/-- The depth below the lower faces grows along a line at the rate `2 / 3` at least. -/
theorem lowerDepth_along_add (w : ℝ × ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lowerDepth w + 2 / 3 * t ≤ lowerDepth (along e w t) := by
  refine le_trans ?_ (lowerDepth_add_le e w ht)
  gcongr
  linarith [he.2]

include he in
/-- The depth below the upper faces falls along a line at the rate `2 / 3` at least. -/
theorem upperDepth_along_add (w : ℝ × ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    upperDepth (along e w t) + 2 / 3 * t ≤ upperDepth w := by
  refine le_trans ?_ (upperDepth_add_le e w ht)
  gcongr
  linarith [he.1]

include he in
/-- A line meets the lower faces going down. -/
theorem exists_lower (hw : w ∈ solid) :
    ∃ t ≤ 0, along e w t ∈ solid ∧ lowerDepth (along e w t) = 0 := by
  obtain ⟨hA, hB⟩ := mem_solid_iff.1 hw
  set d := lowerDepth w with hd
  have hlow := lowerDepth_along_add he (along e w (-(3 / 2 * d))) (t := 3 / 2 * d) (by linarith)
  rw [along_along, neg_add_cancel, along_zero, ← hd] at hlow
  have hc : Continuous fun t => lowerDepth (along e w t) :=
    continuous_lowerDepth.comp (by unfold along; fun_prop)
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc (show -(3 / 2 * d) ≤ 0 by linarith) hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by simpa [← hd] using hA⟩)
  refine ⟨t, ht.2, mem_solid_iff.2 ⟨h0.ge, ?_⟩, h0⟩
  have hupp := upperDepth_along_add he (along e w t) (t := -t) (by linarith [ht.2])
  rw [along_along, add_neg_cancel, along_zero] at hupp
  linarith [ht.2]

include he in
/-- A line meets the upper faces going up. -/
theorem exists_upper (hw : w ∈ solid) :
    ∃ t ≥ 0, along e w t ∈ solid ∧ upperDepth (along e w t) = 0 := by
  obtain ⟨hA, hB⟩ := mem_solid_iff.1 hw
  set d := upperDepth w with hd
  have hupp := upperDepth_along_add he w (t := 3 / 2 * d) (by linarith)
  rw [← hd] at hupp
  have hc : Continuous fun t => upperDepth (along e w t) :=
    continuous_upperDepth.comp (by unfold along; fun_prop)
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' (show 0 ≤ 3 / 2 * d by linarith) hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by simpa [← hd] using hB⟩)
  refine ⟨t, ht.1, mem_solid_iff.2 ⟨?_, h0.ge⟩, h0⟩
  have := ht.1
  linarith [lowerDepth_along_add he w ht.1]

end DefectTQFT.MoveBall

end
