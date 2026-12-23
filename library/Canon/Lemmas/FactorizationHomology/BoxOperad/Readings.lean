/-
Boxes in Euclidean space are disks.
-/
import Canon.Lemmas.FactorizationHomology.BoxOperad.BoxTuple
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Real

/-!
# Boxes are disks

Every box in `ℝⁿ` is homeomorphic to `ℝⁿ`.

## Main results

* `FactorizationHomology.RnBox.nonempty_openSet_homeomorph`.
-/

universe u

open TopologicalSpace

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- A box is a disk: it is homeomorphic to `ℝⁿ`. -/
theorem RnBox.nonempty_openSet_homeomorph (a : RnBox n) :
    Nonempty (↥a.openSet.{u} ≃ₜ (Fin n → ℝ)) := by
  let h := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hmem : ∀ (x : ULift.{u} (Fin n → ℝ)), x ∈ a.openSet.{u} → ∀ i,
      (x.down i - a.center i) / a.radius i ∈ Set.Ioo (-1 : ℝ) 1 := fun x hx i => by
    obtain ⟨h₁, h₂⟩ := mem_set.1 (mem_openSet.1 hx) i
    unfold lo at h₁
    unfold hi at h₂
    constructor
    · rw [lt_div_iff₀ (a.radius_pos i)]
      linarith
    · rw [div_lt_iff₀ (a.radius_pos i)]
      linarith
  have hback : ∀ y : Fin n → ℝ, (ULift.up fun i => a.center i + a.radius i * (h (y i)).1) ∈
      a.openSet.{u} := fun y => mem_openSet.2 (mem_set.2 fun i => by
    have hp := a.radius_pos i
    obtain ⟨h₁, h₂⟩ := (h (y i)).2
    constructor <;> simp only [lo, hi] <;> nlinarith)
  exact ⟨{
    toFun := fun x i => h.symm ⟨_, hmem x.1 x.2 i⟩
    invFun := fun y => ⟨_, hback y⟩
    left_inv := fun x => Subtype.ext (ULift.ext _ _ (funext fun i => by
      have hp := (a.radius_pos i).ne'
      simp only [Homeomorph.apply_symm_apply]
      field_simp
      ring))
    right_inv := fun y => funext fun i => by
      have hp := (a.radius_pos i).ne'
      simp [hp]
    continuous_toFun := continuous_pi fun i => h.symm.continuous.comp
      (((((continuous_apply i).comp (continuous_uliftDown.comp continuous_subtype_val)).sub
        continuous_const).div_const _).subtype_mk _)
    continuous_invFun := (continuous_uliftUp.comp (continuous_pi fun i =>
      continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
        (h.continuous.comp (continuous_apply i)))))).subtype_mk _ }⟩

end FactorizationHomology

end
