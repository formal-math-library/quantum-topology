/-
Hölder continuous functions with support in the unit disc.
-/
import Canon.Lemmas.Analysis.Schauder
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Balls of Hölder continuous functions

The functions with support in the unit disc that are Hölder continuous of order one half, with a
given constant, are a compact convex set of continuous functions.

## Main definitions

* `HolderDbar.holderBall`: this set.
* `HolderDbar.extend`: its functions on the plane.

## Main results

* `HolderDbar.isCompact_holderBall`
* `HolderDbar.exists_eq_of_mapsTo_holderBall`
-/

open BoundedContinuousFunction Filter Metric Set Topology

noncomputable section

namespace HolderDbar

variable {F : Type*} [NormedAddCommGroup F]

variable (F) in
/-- The Hölder continuous functions of order one half with the constant `κ` and with support in the
unit disc. -/
def holderBall (κ : ℝ) : Set (closedBall (0 : ℂ) 2 →ᵇ F) :=
  {σ | (∀ x, ‖σ x‖ ≤ κ) ∧ (∀ x y, ‖σ x - σ y‖ ≤ κ * √‖(x : ℂ) - y‖) ∧
    ∀ x : closedBall (0 : ℂ) 2, 1 ≤ ‖(x : ℂ)‖ → σ x = 0}

theorem convex_holderBall [NormedSpace ℝ F] (κ : ℝ) : Convex ℝ (holderBall F κ) := by
  rintro σ ⟨h1, h2, h3⟩ τ ⟨k1, k2, k3⟩ a b ha hb hab
  refine ⟨fun x => ?_, fun x y => ?_, fun x hx => ?_⟩
  · calc ‖a • σ x + b • τ x‖ ≤ a * κ + b * κ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          gcongr
          exacts [h1 x, k1 x]
      _ = κ := by rw [← add_mul, hab, one_mul]
  · calc ‖a • σ x + b • τ x - (a • σ y + b • τ y)‖
          = ‖a • (σ x - σ y) + b • (τ x - τ y)‖ := by congr 1; module
      _ ≤ a * (κ * √‖(x : ℂ) - y‖) + b * (κ * √‖(x : ℂ) - y‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          gcongr
          exacts [h2 x y, k2 x y]
      _ = κ * √‖(x : ℂ) - y‖ := by rw [← add_mul, hab, one_mul]
  · show a • σ x + b • τ x = 0
    rw [h3 x hx, k3 x hx, smul_zero, smul_zero, add_zero]

/-- **Hölder balls are compact.** -/
theorem isCompact_holderBall [ProperSpace F] (κ : ℝ) : IsCompact (holderBall F κ) := by
  have : CompactSpace (closedBall (0 : ℂ) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 2)
  have hc (x : closedBall (0 : ℂ) 2) : Continuous fun σ : closedBall (0 : ℂ) 2 →ᵇ F => σ x :=
    continuous_eval_const x
  refine arzela_ascoli₂ (closedBall 0 κ) (isCompact_closedBall 0 κ) _ ?_
    (fun σ x hσ => mem_closedBall_zero_iff.2 (hσ.1 x)) ?_
  · simp only [holderBall, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun x => isClosed_le (hc x).norm continuous_const).inter
      ((isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((hc x).sub (hc y)).norm continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (hc x) continuous_const))
  · refine equicontinuous_of_continuity_modulus (fun r => κ * √r)
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)) _ fun x y σ => ?_
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact σ.2.2.1 x y

/-- **A continuous map of a Hölder ball to itself has a fixed point.** -/
theorem exists_eq_of_mapsTo_holderBall [NormedSpace ℝ F] [ProperSpace F] {κ : ℝ} (hκ : 0 ≤ κ)
    {f : (closedBall (0 : ℂ) 2 →ᵇ F) → closedBall (0 : ℂ) 2 →ᵇ F}
    (hf : ContinuousOn f (holderBall F κ)) (hm : MapsTo f (holderBall F κ) (holderBall F κ)) :
    ∃ σ ∈ holderBall F κ, f σ = σ := by
  refine exists_isFixedPt_of_isCompact_convex (isCompact_holderBall κ) (convex_holderBall κ)
    ⟨0, fun x => ?_, fun x y => ?_, fun x _ => rfl⟩ hf hm
  · simpa using hκ
  · simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, sub_zero, norm_zero]
    positivity

open Classical in
/-- The function on the plane. -/
def extend (σ : closedBall (0 : ℂ) 2 →ᵇ F) (ζ : ℂ) : F :=
  if h : ζ ∈ closedBall 0 2 then σ ⟨ζ, h⟩ else 0

theorem extend_of_mem (σ : closedBall (0 : ℂ) 2 →ᵇ F) {ζ : ℂ} (h : ζ ∈ closedBall 0 2) :
    extend σ ζ = σ ⟨ζ, h⟩ :=
  dif_pos h

theorem extend_of_notMem (σ : closedBall (0 : ℂ) 2 →ᵇ F) {ζ : ℂ} (h : ζ ∉ closedBall 0 2) :
    extend σ ζ = 0 :=
  dif_neg h

theorem extend_eq_zero {σ : closedBall (0 : ℂ) 2 →ᵇ F} {κ : ℝ} (hσ : σ ∈ holderBall F κ) {ζ : ℂ}
    (hζ : 1 ≤ ‖ζ‖) : extend σ ζ = 0 := by
  by_cases h : ζ ∈ closedBall 0 2
  · rw [extend_of_mem σ h, hσ.2.2 _ hζ]
  · exact extend_of_notMem σ h

theorem norm_extend_sub_le {σ : closedBall (0 : ℂ) 2 →ᵇ F} {κ : ℝ} (hσ : σ ∈ holderBall F κ)
    (ζ ζ' : ℂ) : ‖extend σ ζ - extend σ ζ'‖ ≤ κ * √‖ζ - ζ'‖ := by
  have h0 : 0 ≤ κ := (norm_nonneg _).trans (hσ.1 ⟨0, by simp⟩)
  have key {ζ ζ' : ℂ} (h : ζ ∈ closedBall 0 2) (h' : ζ' ∉ closedBall 0 2) :
      ‖extend σ ζ‖ ≤ κ * √‖ζ - ζ'‖ := by
    by_cases h1 : 1 ≤ ‖ζ‖
    · rw [extend_eq_zero hσ h1, norm_zero]
      positivity
    · rw [extend_of_mem σ h]
      refine (hσ.1 _).trans (le_mul_of_one_le_right h0 (Real.one_le_sqrt.2 ?_))
      rw [mem_closedBall_zero_iff, not_le] at h'
      have h2 := norm_sub_norm_le ζ' ζ
      rw [norm_sub_rev] at h2
      linarith
  by_cases h : ζ ∈ closedBall 0 2 <;> by_cases h' : ζ' ∈ closedBall 0 2
  · rw [extend_of_mem σ h, extend_of_mem σ h']
    exact hσ.2.1 _ _
  · rw [extend_of_notMem σ h', sub_zero]
    exact key h h'
  · rw [extend_of_notMem σ h, zero_sub, norm_neg, norm_sub_rev]
    exact key h' h
  · rw [extend_of_notMem σ h, extend_of_notMem σ h', sub_zero, norm_zero]
    positivity

end HolderDbar
