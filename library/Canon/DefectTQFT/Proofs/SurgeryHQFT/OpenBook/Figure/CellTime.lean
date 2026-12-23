/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Fibres
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Straight
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.FaceLevels

/-!
# The time in the cell of a flip

A point of the reordered model of a flip is over the point of the page given by its fibre, at the
time that the height of a layer gives between the heights of the two stages.  It increases along
the fibres from the one height to the other, in the middle it is affine in the vertical
coordinate, and next to the middle of a face it is given by the height at that face.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.cellPoint`: the point of the page.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.cellTime`: the time.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.faceTime`: the time next to a face.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.cellTime_lt`: the time increases along the fibres.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.cellTime_eq_windowTime`: the time in the middle.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.cellTime_eq_faceTime`: the time next to a face.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open DualModel (bary vertex)
open TetraSystem (inward faceWeights)
open MoveBall (solid lowerDepth upperDepth along rate cuff cuffWeight layerHeight gapRate)

namespace Cell

/-- The middle of a window moved by a lens height, in the unit of a flip. -/
def midTime (k : ℕ) (h : ℝ) : ℝ :=
  k + 1 / 2 + rate * (2 * h - 1)

/-- The weight of the collar at a side, the upper one for `up`. -/
def sideWeight (up : Bool) (h : ℝ) : ℝ :=
  cuffWeight (bif up then 1 - h else h)

/-- The time at the lens height `h` and the depth `s` next to a face at the level `c` of the
window `k` of `F`, an upper one for `up`. -/
def faceTime (F k : ℕ) (up : Bool) (c h s : ℝ) : ℝ :=
  (midTime k h + sideWeight up h * (F * c + outward (!up) * (rate * s) - midTime k h)) / F

theorem contDiff_faceTime (F k : ℕ) (up : Bool) (c : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => faceTime F k up c q.1 q.2 := by
  have := MoveBall.contDiff_cuffWeight
  unfold faceTime sideWeight midTime
  cases up <;> simp only [cond_false, cond_true] <;> fun_prop

/-- At the face the time is linear in the depth. -/
theorem faceTime_collar {F k : ℕ} {up : Bool} {c h s : ℝ} (hF : 0 < F)
    (hh : (bif up then 1 - h else h) ≤ cuff) :
    faceTime F k up c h s = c + outward (!up) * (rate / F) * s := by
  have : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hF.ne'
  rw [faceTime, sideWeight, MoveBall.cuffWeight_of_le hh]
  field_simp
  ring

/-- Away from the face it is the middle of the window moved by the lens height. -/
theorem faceTime_middle {F k : ℕ} {up : Bool} {c h s : ℝ}
    (hh : 2 * cuff ≤ bif up then 1 - h else h) :
    faceTime F k up c h s = midTime k h / F := by
  rw [faceTime, sideWeight, MoveBall.cuffWeight_of_ge hh]
  ring

end Cell

open Cell (fibrePoint slope slot midTime sideWeight faceTime windowTime IsLens)

namespace Layering

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} (L : Layering Y U μ)

/-- The point of the page under a point of the reordered model of a flip. -/
def cellPoint (k : Fin L.flips) (u : ℝ × ℝ × ℝ) : Y :=
  L.quad k (proj (L.order k) (L.ratios k) (fibrePoint (L.order k) u))

/-- The time at a point of the reordered model of a flip, for the lens height `H`. -/
def cellTime (H : ℝ × ℝ × ℝ → ℝ) (k : Fin L.flips) (u : ℝ × ℝ × ℝ) : ℝ :=
  layerHeight (L.flips * L.height k (L.cellPoint k u))
    (L.flips * L.height (k + 1) (L.cellPoint k u)) (k + 1 / 2) (H u) (lowerDepth u)
    (upperDepth u) / L.flips

theorem continuousOn_cellPoint (k : Fin L.flips) : ContinuousOn (L.cellPoint k) solid :=
  ((L.quad k).continuous.comp (continuous_proj _ _)).comp_continuousOn
    (Cell.continuousOn_fibrePoint _)

theorem cellPoint_along (k : Fin L.flips) {u : ℝ × ℝ × ℝ} (hu : u ∈ solid) {t : ℝ}
    (hu' : along (slope (L.ratios k)) u t ∈ solid) :
    L.cellPoint k (along (slope (L.ratios k)) u t) = L.cellPoint k u :=
  congrArg (L.quad k) (Cell.proj_fibrePoint_along _ _ hu hu')

/-- The point under a point of a face is that of the triangle of the stage. -/
theorem cellPoint_inward (a : Fin L.flips × Fin 4) {u v : ℝ} {q : stdSimplex ℝ (Fin 3)}
    (hq : (q : Fin 3 → ℝ) = faceWeights u v) :
    L.cellPoint a.1 (slot (L.order a.1) (inward a.2 u v 0)) =
      L.tri (L.stageOf a).1 (L.stageOf a).2 q := by
  obtain ⟨k, j⟩ := a
  have hmem : ∀ i, 0 ≤ bary (inward j u v 0) i := fun i => by
    rw [TetraSystem.bary_inward_face, ← hq]
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩ <;>
      simp [stdSimplex.zero_le q]
  have e : Cell.simplexPoint (inward j u v 0) = stdSimplex.map j.succAbove q := by
    refine stdSimplex.ext (funext fun i => ?_)
    rw [Cell.simplexPoint_apply hmem, TetraSystem.bary_inward_face, ← hq]
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
    · rw [Fin.insertNth_apply_same]
      exact (stdSimplex.map_succAbove_apply_self _ q).symm
    · rw [Fin.insertNth_apply_succAbove]
      exact (stdSimplex.map_succAbove_apply _ q m).symm
  rw [cellPoint, Cell.fibrePoint_slot, e]
  rcases eq_lowerFace_or_eq_upperFace (L.order k) j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [stageOf_lowerFace, L.tri_lower]
  · rw [stageOf_upperFace, L.tri_upper]

variable {H : ℝ × ℝ × ℝ → ℝ} {ε : ℝ} {k : Fin L.flips} {u : ℝ × ℝ × ℝ}
  (hH : IsLens (slope (L.ratios k)) ε H)

theorem flips_pos (k : Fin L.flips) : (0 : ℝ) < L.flips :=
  Nat.cast_pos.2 (Fin.pos k)

theorem scaled_height_le (k : Fin L.flips) (p : Y) :
    (L.flips : ℝ) * L.height k p ≤ L.flips * L.height (k + 1) p :=
  mul_le_mul_of_nonneg_left (L.height_le_succ k p) (Nat.cast_nonneg _)

include hH in
theorem cellTime_mem (hu : u ∈ solid) : L.cellTime H k u ∈
    Icc (L.height k (L.cellPoint k u)) (L.height (k + 1) (L.cellPoint k u)) := by
  obtain ⟨h₁, h₂⟩ := MoveBall.layerHeight_mem (m := (k : ℝ) + 1 / 2)
    (L.scaled_height_le k (L.cellPoint k u)) (hH.mem u hu)
    (MoveBall.lowerDepth_le_two hu).1 (MoveBall.lowerDepth_le_two hu).2
  constructor
  · rw [cellTime, le_div_iff₀ (L.flips_pos k), mul_comm]
    exact h₁
  · rw [cellTime, div_le_iff₀ (L.flips_pos k), mul_comm (L.height _ _)]
    exact h₂

include hH in
theorem cellTime_mem_unit (hu : u ∈ solid) : L.cellTime H k u ∈ Icc (0 : ℝ) 1 :=
  ⟨(L.height_mem k.isLt.le _).1.trans (L.cellTime_mem hH hu).1,
    (L.cellTime_mem hH hu).2.trans (L.height_mem (show k.1 + 1 ≤ L.flips from k.isLt) _).2⟩

include hH in
theorem cellTime_lower (hu : u ∈ solid) (h : lowerDepth u = 0) :
    L.cellTime H k u = L.height k (L.cellPoint k u) := by
  rw [cellTime, hH.lower u hu h, h, MoveBall.layerHeight_zero,
    mul_div_cancel_left₀ _ (L.flips_pos k).ne']

include hH in
theorem cellTime_upper (hu : u ∈ solid) (hA : 0 < lowerDepth u) (h : upperDepth u = 0) :
    L.cellTime H k u = L.height (k + 1) (L.cellPoint k u) := by
  rw [cellTime, hH.upper u hu hA h, h, MoveBall.layerHeight_one,
    mul_div_cancel_left₀ _ (L.flips_pos k).ne']

include hH in
/-- The time increases along the fibres at the least rate of the lens height and the depths. -/
theorem cellTime_add_le (hu : u ∈ solid) {t : ℝ} (ht : 0 ≤ t)
    (hu' : along (slope (L.ratios k)) u t ∈ solid)
    (hh : H u ≤ H (along (slope (L.ratios k)) u t)) :
    L.cellTime H k u + gapRate (L.flips * L.height k (L.cellPoint k u))
        (L.flips * L.height (k + 1) (L.cellPoint k u)) *
      min (2 * (H (along (slope (L.ratios k)) u t) - H u))
        (min ((1 - 2 * |(slope (L.ratios k)).2|) * t) ((1 - 2 * |(slope (L.ratios k)).1|) * t)) /
          L.flips ≤ L.cellTime H k (along (slope (L.ratios k)) u t) := by
  have hA := MoveBall.lowerDepth_add_le (slope (L.ratios k)) u ht
  have hB := MoveBall.upperDepth_add_le (slope (L.ratios k)) u ht
  rw [cellTime, cellTime, L.cellPoint_along k hu hu', ← add_div]
  refine div_le_div_of_nonneg_right (MoveBall.layerHeight_add_le (L.scaled_height_le k _)
    (hH.mem u hu) hh (MoveBall.lowerDepth_le_two hu).1.2 (MoveBall.lowerDepth_le_two hu).2.2
    (min_le_left _ _) ?_ ?_) (Nat.cast_nonneg _)
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)

include hH in
/-- **The time increases along the fibres.** -/
theorem cellTime_lt (hu : u ∈ solid) {t : ℝ} (ht : 0 < t)
    (hu' : along (slope (L.ratios k)) u t ∈ solid)
    (hp : L.height k (L.cellPoint k u) < L.height (k + 1) (L.cellPoint k u)) :
    L.cellTime H k u < L.cellTime H k (along (slope (L.ratios k)) u t) := by
  have hh := hH.lt u hu t ht hu'
  obtain ⟨h₁, h₂⟩ := Cell.abs_slope_lt (L.ratios k)
  refine lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos (mul_pos (MoveBall.gapRate_pos ?_)
    (lt_min (by linarith) (lt_min (mul_pos (by linarith) ht) (mul_pos (by linarith) ht))))
      (L.flips_pos k))) (L.cellTime_add_le hH hu ht.le hu' hh.le)
  exact mul_lt_mul_of_pos_left hp (L.flips_pos k)

variable {C : Fin L.flips → Set Y}
  (hh : IsHeights (fun k => L.quad k '' innerSquare) C L.height) (hp : L.cellPoint k u ∈ C k)

include hh hp in
/-- Over a core the height of the layer is that around the middle of the window. -/
theorem cellTime_of_core : L.cellTime H k u =
    (midTime k (H u) + cuffWeight (H u) *
        (L.flips * L.height k (L.cellPoint k u) + rate * lowerDepth u - midTime k (H u)) +
      cuffWeight (1 - H u) *
        (L.flips * L.height (k + 1) (L.cellPoint k u) - rate * upperDepth u - midTime k (H u))) /
      L.flips := by
  have h₀ := mul_le_mul_of_nonneg_left (hh.le_of_mem k _ hp) (L.flips_pos k).le
  have h₁ := mul_le_mul_of_nonneg_left (hh.ge_of_mem k _ hp) (L.flips_pos k).le
  rw [mul_div_cancel₀ _ (L.flips_pos k).ne'] at h₀ h₁
  rw [cellTime, layerHeight, MoveBall.middlePart, MoveBall.gapRate_eq
    (by simp only [rate]; linarith), min_eq_right (by simp only [rate]; linarith),
    max_eq_right (by simp only [rate]; linarith)]
  rfl

include hH hh hp in
/-- **In the middle the time is that of the window.** -/
theorem cellTime_eq_windowTime (hu : u ∈ solid) (hA : ε ≤ lowerDepth u) (hB : ε ≤ upperDepth u) :
    L.cellTime H k u = windowTime L.flips k u := by
  obtain ⟨z₀, z₁⟩ := abs_le.1 (MoveBall.abs_vertical_le hu)
  rw [L.cellTime_of_core hh hp, hH.middle u hA hB,
    MoveBall.cuffWeight_of_ge (by simp only [cuff]; linarith),
    MoveBall.cuffWeight_of_ge (by simp only [cuff]; linarith), windowTime, midTime]
  ring

include hH hh hp in
/-- **Next to a face the time is given by the height at the face.** -/
theorem cellTime_eq_faceTime (hu : u ∈ solid) {up : Bool} {c s : ℝ}
    (hs : (bif up then upperDepth u else lowerDepth u) = s)
    (ho : ε ≤ bif up then lowerDepth u else upperDepth u)
    (hc : L.height (bif up then (k : ℕ) + 1 else k) (L.cellPoint k u) = c) :
    L.cellTime H k u = faceTime L.flips k up c (H u) s := by
  rw [L.cellTime_of_core hh hp, faceTime, sideWeight]
  cases up <;> simp only [cond_false, cond_true] at hs ho hc ⊢ <;> subst hs hc
  · rw [MoveBall.cuffWeight_of_ge (h := 1 - H u)
      (by simp only [cuff]; linarith [hH.le_of_upper u hu ho])]
    simp [outward]
  · rw [MoveBall.cuffWeight_of_ge (h := H u)
      (by simp only [cuff]; linarith [hH.ge_of_lower u hu ho])]
    simp [outward]
    ring

end Layering

end DefectTQFT.SurgeryHQFT.OpenBook

end
