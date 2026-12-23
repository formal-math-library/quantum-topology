/-
The slid U-turn in the half-plane with no point removed.
-/
import Canon.Lemmas.Export.Skein.ShiftedUTurn

/-!
# The unmarked U-turn

The slid U-turn is also an arc of the whole half-plane, seen as its own open subset: the surface
from which no marked point is removed.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace Export.UnmarkedUTurn

open ShiftedUTurn (slid slid_eq)

attribute [local instance] ShiftedUTurn.fact_finrank

/-- The half-plane as its own open subset. -/
abbrev whole : TopologicalSpace.Opens (EuclideanHalfSpace 2) := ⊤

/-- The slid U-turn in the half-plane with no point removed. -/
def shift (t : ℝ) : whole :=
  ⟨slid t, trivial⟩

/-- It is smooth on the unit interval. -/
theorem contMDiffOn_shift : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ shift (Icc 0 1) := fun t ht =>
  HalfPlaneOpens.contMDiffWithinAt_opens_of_coe
    (((contMDiffOn_arch (by fun_prop)).congr fun _ hs => slid_eq hs) t ht)

/-- It is immersed. -/
theorem mfderivWithin_shift_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) shift (Icc 0 1) t ≠ 0 := by
  intro h0
  have hd := contMDiffOn_shift.mdifferentiableOn (by simp) t ht
  have hi : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : whole → EuclideanHalfSpace 2)
      (shift t) := (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hu := (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have hc := mfderiv_comp_mfderivWithin t hi hd hu
  rw [h0, ContinuousLinearMap.comp_zero] at hc
  have e : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) slid (Icc 0 1) t =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch fun u => u - 1 / 2) (Icc 0 1) t :=
    mfderivWithin_congr (fun s hs => slid_eq hs) (slid_eq ht)
  exact mfderivWithin_arch_ne_zero (g := fun u => u - 1 / 2) (by fun_prop) ht
    (Or.inr (by simp)) (e.symm.trans hc)

/-- It meets the boundary exactly at its ends. -/
theorem shift_mem_boundary_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shift t ∈ (𝓡∂ 2).boundary whole ↔ t = 0 ∨ t = 1 := by
  rw [HalfPlaneOpens.mem_boundary_opens_iff, ← arch_mem_boundary_iff (fun u => u - 1 / 2) ht,
    Manifold.mem_boundary_euclideanHalfSpace_iff, ← slid_eq ht]
  rfl

/-- The band over it is a boundary tangle. -/
theorem isTangleParam_shift : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary whole)
    (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand shift (fun t => 2 * t) (1 / 2)) :=
  isTangleParam_verticalArc _ contMDiffOn_shift (fun _ h => mfderivWithin_shift_ne_zero h)
    (by fun_prop) (by norm_num)
    (fun s hs t ht e => by
      have h := congrArg (fun y : whole => (y : EuclideanHalfSpace 2).val 1) e
      simp only [shift, slid_eq hs, slid_eq ht, arch_val_one] at h
      linarith)
    (fun _ h => shift_mem_boundary_iff h)
    ((shift_mem_boundary_iff (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    ((shift_mem_boundary_iff (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl))
    (fun _ => by norm_num)

/-- The lift of the unmarked U-turn with both states `+`. -/
def lifted : StatedSurfaceTangle (𝓡∂ 2) whole :=
  arcTangle isTangleParam_shift 1 1

/-- It is plus stated. -/
theorem isPlusStated_lifted : IsPlusStated lifted := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨j, s, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := hp <;>
    fin_cases j <;> exact absurd h (by decide)

end Export.UnmarkedUTurn
