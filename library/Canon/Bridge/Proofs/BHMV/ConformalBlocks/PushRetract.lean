import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks
import Canon.Topology.DeformationRetract
import Mathlib.Topology.Homotopy.Basic

/-!
# Retracting onto a pushed copy

A space that can be moved into an embedded compact space, fixing it at the end, deformation
retracts onto the image of any deformation retract of that space.

## Main results

* `Canon.isDeformationRetract_image_of_push`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

/-- A homotopy from the identity to a map into an embedded compact space that fixes it, followed
by a deformation retraction of that space onto a subset. -/
theorem isDeformationRetract_image_of_push {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {j : C(X, Y)} (hj : Injective j) {A : Set X}
    (hA : _root_.Topology.IsDeformationRetract A) (M : C(I × Y, Y)) (h0 : ∀ y, M (0, y) = y)
    (h1 : ∀ y, M (1, y) ∈ range j) (hfix : ∀ x, M (1, j x) = j x) :
    IsDeformationRetract (j '' A) := by
  obtain ⟨r, hr, ⟨R⟩⟩ := hA
  let ê := (j.continuous.isClosedEmbedding hj).isEmbedding.toHomeomorph
  have hê : ∀ z, j (ê.symm z) = z.1 := fun z => congrArg Subtype.val (ê.apply_symm_apply z)
  let back : C(Y, X) := ⟨fun y => ê.symm ⟨M (1, y), h1 y⟩, by fun_prop⟩
  let G : I × Y → Y := fun q =>
    if (q.1 : ℝ) ≤ 1 / 2 then M (projIcc 0 1 zero_le_one (2 * q.1), q.2)
    else j (R (projIcc 0 1 zero_le_one (2 * q.1 - 1), back q.2))
  have hG : Continuous G := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
      fun q hq => ?_
    rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right, sub_self, projIcc_left]
    show M (1, q.2) = j (R (0, back q.2))
    rw [R.apply_zero]
    exact (hê ⟨M (1, q.2), h1 q.2⟩).symm
  refine ⟨⟨G, hG⟩, fun y => ?_, fun y => ?_, ?_⟩
  · show G (0, y) = y
    simp only [G, Icc.coe_zero, mul_zero, projIcc_left, show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true]
    exact h0 y
  · show G (1, y) ∈ _
    simp only [G, Icc.coe_one, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false,
      show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
    refine mem_image_of_mem j ?_
    show R (1, back y) ∈ A
    rw [R.apply_one]
    exact hr _
  · rintro _ ⟨x, hx, rfl⟩
    show G (1, j x) = j x
    simp only [G, Icc.coe_one, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false,
      show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
    have hb : back (j x) = x := hj ((hê _).trans (hfix x))
    rw [hb]
    exact congrArg j (R.eq_fst 1 hx)

end Canon

end
