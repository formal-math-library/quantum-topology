/-
The falling side of a bowl as a sheet over the disc that it passes.
-/
import Canon.Lemmas.CircleCore.Geometry.Bowl.Parts
import Canon.Lemmas.CircleCore.Geometry.SingleColours

/-!
# The falling side as a sheet with a pit

From the fourth level on, between the inner lines, the falling side of the bowl is a sheet over the
surface round the disc.

## Main definitions

* `AdditionalLemmas.CircleCore.Bowl.stack`, `AdditionalLemmas.CircleCore.Bowl.colouring`: the surface in the
  pit.
* `AdditionalLemmas.CircleCore.Bowl.sideSheet`: the falling side as a sheet over it.
-/

open CategoryTheory Simplicial HigherBord HigherCat HigherFusion Set

open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore.Bowl

/-- The surface in the pit, at the fourth level. -/
@[simps]
def stack : Stack 0 where
  M := cap
  c _ := -189
  contDiff := contDiff_cap
  mono := monotone_const
  regular _ _ hq := exists_fderiv_cap_ne_zero hq.1

/-- The part of the plane where the pit may lie. -/
def hollow : Set (ℝ × ℝ) := {q | discHeight disc q ≤ 5 / 2}

theorem hollow_subset : hollow ⊆ plate := fun q (hq : discHeight disc q ≤ 5 / 2) =>
  interior_subset (mem_interior_plate ((circleHeight_lt_of_le hq).trans_le (by norm_num)))

theorem mem_interior_hollow {q : ℝ × ℝ} (h : discHeight disc q < 5 / 2) : q ∈ interior hollow :=
  interior_maximal (s := hollow) (t := {q | discHeight disc q < 5 / 2})
    (fun q (h : discHeight disc q < 5 / 2) => h.le)
    (isOpen_lt (continuous_discHeight disc) continuous_const) h

theorem isInside_stack : stack.IsInside hollow := fun q hq => mem_interior_hollow (by
  have h : discHeight disc q - 189 ≤ -189 + 1 := hq
  linarith)

/-- **The surface in the pit.** -/
def colouring : Colouring stack 1 :=
  stack.colouring isInside_stack (isCompact_plate.of_isClosed_subset
    (isClosed_le (continuous_discHeight disc) continuous_const) hollow_subset) hollow_subset

/-- On its way the falling side passes only the pit. -/
def ground : colouring.Ground := ⟨hollow, iUnion_subset fun _ => subset_rfl, hollow_subset⟩

/-- The inner lines and the last two levels. -/
def sideGrid : CutGrid 1 1 := grid.select (pick ![1, 2]) (pick ![3, 4])

theorem agree_side : Agree hollow cap (-189) (-189 + 1) side where
  eq q _ h := by
    refine isBase_fall.add_pit_of_le ?_
    have h₁ : discHeight disc q - 189 ≤ -189 + 1 := h.2
    linarith
  hasFDerivAt q _ h := by
    have h₁ : discHeight disc q - 189 ≤ -189 + 1 := h.2
    refine ((contDiff_cap.differentiable (by simp)) q).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_discHeight disc).continuousAt.eventually
      (gt_mem_nhds (show discHeight disc q < 3 / 2 by linarith))] with p hp
    exact isBase_fall.add_pit_of_le hp.le
  lt q _ h := by
    have h₁ : discHeight disc q - 189 < -189 := h
    exact (isBase_fall.add_pit_of_le (by linarith)).trans_lt h
  gt q hq h := by
    rcases le_or_gt (discHeight disc q) (3 / 2) with h₁ | h₁
    · exact h.trans_eq (isBase_fall.add_pit_of_le h₁).symm
    · exact (show (-189 : ℝ) + 1 = -188 by norm_num).trans_lt (isBase_fall.add_pit_mem h₁.le hq).1

theorem sub_eq_fall (q : ℝ × ℝ) : -200 - 1024 * q.1 = fall q := by
  rw [fall, across]
  ring

theorem side_mem {q : ℝ × ℝ} (h : discHeight disc q ≤ 5 / 2) : side q ∈ Ioo (-190) (-172) := by
  rcases le_or_gt (discHeight disc q) (3 / 2) with h₁ | h₁
  · rw [side, isBase_fall.add_pit_of_le h₁]
    exact ⟨by linarith [le_discHeight q], by linarith⟩
  · exact Ioo_subset_Ioo_left (by norm_num) (isBase_fall.add_pit_mem h₁.le h)

/-- The falling side is a sheet over the surface in the pit. -/
theorem isSurface_side : (stack.over (colouring.site (fun _ => 𝟙 ⦋1⦌) ground)).IsSurface
    (cuts sideGrid.line sideGrid.level, side) where
  contDiff := isPlanar_side.contDiff
  lt := sideGrid.lt
  mono := sideGrid.mono
  two := rfl
  one _ := rfl
  mono_one i j h := ⟨sideGrid.mono_level h, add_le_add_left (sideGrid.mono_level h) 1⟩
  left j q hq := by
    obtain ⟨_, hj, hq'⟩ := mem_iUnion₂.1 hq
    obtain rfl : j = 1 := hj
    have h := (mem_of_discHeight_le hq').2.2
    rw [along] at h
    exact show q.2 < 130 / 256 by linarith
  right j q hq := by
    obtain ⟨_, hj, hq'⟩ := mem_iUnion₂.1 hq
    obtain rfl : j = 0 := hj
    have h := (mem_of_discHeight_le hq').2.1
    rw [along] at h
    exact show 126 / 256 < q.2 by linarith
  sheet := by
    refine ⟨-200, 1024, by norm_num, show (-200 : ℝ) - -189 ≤ 1 * 1024 by norm_num,
      show (-172 : ℝ) + 1 - -200 ≤ 1 * 1024 by norm_num, fun q hq => ?_, fun j => ?_⟩
    · have h₁ : 5 / 2 < discHeight disc q := not_le.1 fun h => hq (mem_iUnion.2 ⟨0, h⟩)
      change side q = _
      rw [sub_eq_fall, side, pit_of_ge h₁.le, add_zero]
    · simp only [sub_eq_fall]
      change Fin 2 at j
      fin_cases j
      · refine ⟨fun q hq => hq.elim, fun q hq => ?_⟩
        exact (show (-189 : ℝ) + 1 = -188 by norm_num).trans_lt (fall_mem hq).1
      · exact ⟨fun q hq => (fall_mem hq).2, fun q hq => hq.elim⟩
  level j := by
    have h : (colouring.site (fun _ => 𝟙 ⦋1⦌) ground).pit = hollow := iUnion_const _
    change Fin 2 at j
    fin_cases j
    · exact ⟨rfl, h ▸ agree_side⟩
    · intro q hq
      have hq : q ∈ hollow := h ▸ hq
      exact (side_mem hq).2

/-- **The falling side as a sheet** over the surface in the pit. -/
def sideSheet : (stack.over (colouring.site (fun _ => 𝟙 ⦋1⦌) ground)).space.carrier :=
  ⟨_, isSurface_side⟩

end AdditionalLemmas.CircleCore.Bowl

end
