/-
Framings on the side of the viewer.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.PlanarProjection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Framings on the side of the viewer

A framing along a curve over `[0, 1]` whose part towards the viewer is positive is replaced by the
framing in the same class that has depth component `1` and whose projection is orthogonal to the
projected velocity.

## Main results

* `RibbonGraphB.Diagram.frontFraming`: the framing.
* `RibbonGraphB.Diagram.exists_frontFraming_eq`: it is in the class of the given one.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB.Diagram

/-- The framing with depth component `1` over `[0, 1]` in the class of `ν` along a curve of
velocity `τ`, continued smoothly beyond. -/
def frontFraming (τ ν : ℝ → ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (viewerPart (τ s) (ν s) /
      (viewerPart (τ s) (ν s) ^ 2 + expNegInvGlue (-s) + expNegInvGlue (s - 1))) •
    (((τ s).2.1 ^ 2 + (τ s).2.2 ^ 2) • ν s -
      ((ν s).2.1 * (τ s).2.1 + (ν s).2.2 * (τ s).2.2) • τ s)

variable {τ ν : ℝ → ℝ × ℝ × ℝ}

theorem frontFraming_den_pos (h : ∀ s ∈ Icc (0 : ℝ) 1, 0 < viewerPart (τ s) (ν s)) (s : ℝ) :
    0 < viewerPart (τ s) (ν s) ^ 2 + expNegInvGlue (-s) + expNegInvGlue (s - 1) := by
  have h₁ := expNegInvGlue.nonneg (-s)
  have h₂ := expNegInvGlue.nonneg (s - 1)
  have h₃ := sq_nonneg (viewerPart (τ s) (ν s))
  rcases lt_or_ge s 0 with hs | hs
  · linarith [expNegInvGlue.pos_of_pos (neg_pos.2 hs)]
  · rcases lt_or_ge 1 s with hs' | hs'
    · linarith [expNegInvGlue.pos_of_pos (sub_pos.2 hs')]
    · linarith [pow_pos (h s ⟨hs, hs'⟩) 2]

theorem contDiff_frontFraming (hτ : ContDiff ℝ ∞ τ) (hν : ContDiff ℝ ∞ ν)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, 0 < viewerPart (τ s) (ν s)) :
    ContDiff ℝ ∞ (frontFraming τ ν) := by
  have hv : ContDiff ℝ ∞ fun s => viewerPart (τ s) (ν s) :=
    (hν.fst.mul ((hτ.snd.fst.pow 2).add (hτ.snd.snd.pow 2))).sub
      (hτ.fst.mul ((hν.snd.fst.mul hτ.snd.fst).add (hν.snd.snd.mul hτ.snd.snd)))
  unfold frontFraming
  exact (hv.div (((hv.pow 2).add (expNegInvGlue.contDiff.comp contDiff_neg)).add
    (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)))
      fun s => (frontFraming_den_pos h s).ne').smul
    ((((hτ.snd.fst.pow 2).add (hτ.snd.snd.pow 2)).smul hν).sub
      (((hν.snd.fst.mul hτ.snd.fst).add (hν.snd.snd.mul hτ.snd.snd)).smul hτ))

theorem frontFraming_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    frontFraming τ ν s = (viewerPart (τ s) (ν s))⁻¹ •
      (((τ s).2.1 ^ 2 + (τ s).2.2 ^ 2) • ν s -
        ((ν s).2.1 * (τ s).2.1 + (ν s).2.2 * (τ s).2.2) • τ s) := by
  rw [frontFraming, expNegInvGlue.zero_of_nonpos (by linarith [hs.1]),
    expNegInvGlue.zero_of_nonpos (by linarith [hs.2]), add_zero, add_zero, pow_two,
    div_self_mul_self']

theorem frontFraming_fst {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : 0 < viewerPart (τ s) (ν s)) : (frontFraming τ ν s).1 = 1 := by
  rw [frontFraming_of_mem hs]
  simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
  rw [inv_mul_eq_one₀ h.ne']
  simp only [viewerPart]
  ring

theorem viewerPart_frontFraming {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : 0 < viewerPart (τ s) (ν s)) (hτ : (τ s).2 ≠ 0) :
    0 < viewerPart (τ s) (frontFraming τ ν s) := by
  have hsq : 0 < (τ s).2.1 ^ 2 + (τ s).2.2 ^ 2 := by
    rcases ne_or_eq (τ s).2.1 0 with h₁ | h₁
    · positivity
    · have h₂ : (τ s).2.2 ≠ 0 := fun h₂ => hτ (Prod.ext h₁ h₂)
      positivity
  rw [frontFraming_of_mem hs, sub_eq_add_neg, ← neg_smul, smul_add, smul_smul, smul_smul,
    viewerPart_add_smul, viewerPart_self, mul_zero, add_zero]
  exact mul_pos (mul_pos (inv_pos.2 h) hsq) h

/-- **The framing is in the class of the given one.** -/
theorem exists_frontFraming_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : 0 < viewerPart (τ s) (ν s)) (hτ : (τ s).2 ≠ 0) :
    ∃ a > (0 : ℝ), ∃ c : ℝ, frontFraming τ ν s = a • ν s + c • τ s := by
  have hsq : 0 < (τ s).2.1 ^ 2 + (τ s).2.2 ^ 2 := by
    rcases ne_or_eq (τ s).2.1 0 with h₁ | h₁
    · positivity
    · have h₂ : (τ s).2.2 ≠ 0 := fun h₂ => hτ (Prod.ext h₁ h₂)
      positivity
  refine ⟨_, mul_pos (inv_pos.2 h) hsq, (viewerPart (τ s) (ν s))⁻¹ *
    -((ν s).2.1 * (τ s).2.1 + (ν s).2.2 * (τ s).2.2), ?_⟩
  rw [frontFraming_of_mem hs, sub_eq_add_neg, ← neg_smul, smul_add, smul_smul, smul_smul]

/-- Along a vertical curve it is the direction of the viewer. -/
theorem frontFraming_of_vertical {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h₁ : (τ s).1 = 0)
    (h₂ : (τ s).2.1 = 0) (h₃ : (ν s).2.1 = 0) (h : 0 < viewerPart (τ s) (ν s)) :
    frontFraming τ ν s = (1, 0, 0) := by
  refine Prod.ext (frontFraming_fst hs h) ?_
  rw [frontFraming_of_mem hs]
  refine Prod.ext ?_ ?_ <;> simp [h₁, h₂, h₃]
  right
  ring

end RibbonGraphB.Diagram

end
