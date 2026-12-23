/-
A sheet with a dent as a sheet over the bounding circle.
-/
import Canon.Lemmas.CircleCore.Geometry.Dent.Parts
import Canon.Lemmas.CircleCore.Geometry.SingleColours

/-!
# A sheet with a dent over the bounding circle

From the level of the bounding circle on, between the outer lines, the sheet with the dent is a
sheet over this circle.

## Main definitions

* `AdditionalLemmas.CircleCore.Dent.stack`, `AdditionalLemmas.CircleCore.Dent.colouring`: the circle in the
  pit.
* `AdditionalLemmas.CircleCore.Dent.dentSheet`: the sheet with the dent as a sheet over it.
-/

open CategoryTheory Simplicial HigherBord HigherCat HigherFusion Set

open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore.Dent

open Bowl (across)

/-- The circle in the pit. -/
@[simps]
def stack : Stack 0 where
  M := circleHeight
  c _ := 0
  contDiff := contDiff_circleHeight
  mono := monotone_const
  regular _ q hq := exists_fderiv_circleHeight_ne_zero (by linarith [hq.1])

/-- The part of the plane under the dent. -/
def hollow : Set (ℝ × ℝ) := {q | circleHeight q ≤ 19 / 16}

theorem hollow_subset : hollow ⊆ plate := fun q (hq : circleHeight q ≤ 19 / 16) =>
  interior_subset (mem_interior_plate (by linarith))

theorem isInside_stack : stack.IsInside hollow := fun q hq =>
  interior_maximal (s := hollow) (t := {q | circleHeight q < 19 / 16})
    (fun q (h : circleHeight q < 19 / 16) => h.le)
    (isOpen_lt contDiff_circleHeight.continuous continuous_const) (by
      have h : circleHeight q ≤ 0 + 1 := hq
      exact show circleHeight q < 19 / 16 by linarith)

/-- **The circle in the pit.** -/
def colouring : Colouring stack 1 :=
  stack.colouring isInside_stack (isCompact_plate.of_isClosed_subset
    (isClosed_le contDiff_circleHeight.continuous continuous_const) hollow_subset) hollow_subset

/-- On its way the sheet passes only the dent. -/
def ground : colouring.Ground := ⟨hollow, iUnion_subset fun _ => subset_rfl, hollow_subset⟩

/-- The outer lines, the level of the circle and the last level. -/
def sheetGrid : CutGrid 1 1 := grid.select (pick ![0, 3]) (pick ![1, 3])

theorem agree_dent : Agree hollow circleHeight 0 (0 + 1) dent where
  eq q _ h := dent_of_le (by linarith [h.2])
  hasFDerivAt q _ h := by
    refine ((contDiff_circleHeight.differentiable (by simp)) q).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [contDiff_circleHeight.continuous.continuousAt.eventually
      (gt_mem_nhds (show circleHeight q < 17 / 16 by linarith [h.2]))] with p hp
    exact dent_of_le hp.le
  lt q _ h := (dent_of_le (by linarith)).trans_lt h
  gt q hq h := h.trans_le (dent_mem hq).1

theorem sub_eq_plain (q : ℝ × ℝ) : 172 - 1024 * q.1 = plain q := by
  rw [plain, across]
  ring

/-- The sheet with the dent is a sheet over the circle. -/
theorem isSurface_dent : (stack.over (colouring.site (fun _ => 𝟙 ⦋1⦌) ground)).IsSurface
    (cuts sheetGrid.line sheetGrid.level, dent) where
  contDiff := contDiff_dent
  lt := sheetGrid.lt
  mono := sheetGrid.mono
  two := rfl
  one _ := rfl
  mono_one i j h := ⟨sheetGrid.mono_level h, add_le_add_left (sheetGrid.mono_level h) 1⟩
  left j q hq := by
    obtain ⟨_, hj, hq'⟩ := mem_iUnion₂.1 hq
    obtain rfl : j = 1 := hj
    exact (mem_Ioo_of_mem_plate (hollow_subset hq')).2
  right j q hq := by
    obtain ⟨_, hj, hq'⟩ := mem_iUnion₂.1 hq
    obtain rfl : j = 0 := hj
    exact (mem_Ioo_of_mem_plate (hollow_subset hq')).1
  sheet := by
    refine ⟨172, 1024, by norm_num, show (172 : ℝ) - 0 ≤ 1 * 1024 by norm_num,
      show (342 : ℝ) + 1 - 172 ≤ 1 * 1024 by norm_num, fun q hq => ?_, fun j => ?_⟩
    · have h₁ : 19 / 16 < circleHeight q := not_le.1 fun h => hq (mem_iUnion.2 ⟨0, h⟩)
      exact (dent_of_ge h₁.le).trans (sub_eq_plain q).symm
    · simp only [sub_eq_plain]
      change Fin 2 at j
      fin_cases j
      · refine ⟨fun q hq => hq.elim, fun q hq => ?_⟩
        exact (show (0 : ℝ) + 1 < 4 by norm_num).trans (plain_mem hq).1
      · refine ⟨fun q hq => ?_, fun q hq => hq.elim⟩
        exact (plain_mem hq).2.trans (show (340 : ℝ) < 342 by norm_num)
  level j := by
    have h : (colouring.site (fun _ => 𝟙 ⦋1⦌) ground).pit = hollow := iUnion_const _
    change Fin 2 at j
    fin_cases j
    · exact ⟨rfl, h ▸ agree_dent⟩
    · intro q hq
      have hq : q ∈ hollow := h ▸ hq
      exact (dent_mem hq).2.trans_lt ((plain_mem hq).2.trans (show (340 : ℝ) < 342 by norm_num))

/-- **The sheet with the dent as a sheet** over the circle. -/
def dentSheet : (stack.over (colouring.site (fun _ => 𝟙 ⦋1⦌) ground)).space.carrier :=
  ⟨_, isSurface_dent⟩

end AdditionalLemmas.CircleCore.Dent

end
