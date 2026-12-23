/-
The ribbons of a window over the height.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pictures
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Branch
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Segments

/-!
# The ribbons of a window over the height

The loop of a window rises along each of its branches, so its figure consists of the branches
over the height, directed upwards.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.mem_windowLoop_iff`: the figure of the loop of a window.
-/

open Set Filter Real RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open Net (Plane)
open CapPiece (branchPoint branchHeights)

variable {C : Type u} [CategoryTheory.Category.{v} C]

/-- **The loop of a window is its branches, directed upwards.** -/
theorem mem_windowLoop_iff (b : Bool) (c o : ℝ) {S : Set Plane}
    (X : C) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (windowLoop b c o S X).1 ↔ ∃ right up, ∃ y ∈ branchHeights up,
      branchPoint right up y ∉ S ∧ ∃ a > (0 : ℝ), ∃ β > (0 : ℝ), ∃ e : ℝ,
        z = (windowPlace b c o (branchPoint right up y),
          a • deriv (fun y => windowPlace b c o (branchPoint right up y)) y,
          β • windowFraming b + e • deriv (fun y => windowPlace b c o (branchPoint right up y)) y,
          X) := by
  have hvel : ∀ right up, ∀ y ∈ branchHeights up, ∀ t,
      CapPiece.loop t = branchPoint right up y →
      CapPiece.loopVel t = CapPiece.loopVel t 1 • deriv (branchPoint right up) y →
      deriv (fun t => windowPlace b c o (CapPiece.loop t)) t = CapPiece.loopVel t 1 •
        deriv (fun y => windowPlace b c o (branchPoint right up y)) y := by
    intro right up y hy t _ hv
    have hd := ((CapPiece.contDiffAt_branchPoint right up hy).differentiableAt (by simp)).hasDerivAt
    rw [(hasDerivAt_windowPlace b c o (CapPiece.hasDerivAt_loop t)).deriv,
      (hasDerivAt_windowPlace b c o hd).deriv]
    have h0 := congrArg (fun p : Plane => p 0) hv
    have h1 := congrArg (fun p : Plane => p 1) hv
    simp only [PiLp.smul_apply, smul_eq_mul] at h0 h1
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]
    exact ⟨by linear_combination (-side b * c) * h1, by linear_combination c * h0⟩
  constructor
  · intro hz
    obtain ⟨σ, t, ⟨hS, hσ⟩, a, ha, β, hβ, e, rfl⟩ : ∃ σ : ℝ, ∃ t : ℝ,
        (CapPiece.loop t ∉ S ∧ 0 < σ * CapPiece.loopVel t 1) ∧ ∃ a > 0, ∃ β > (0 : ℝ), ∃ e : ℝ,
          z = (windowPlace b c o (CapPiece.loop t),
            (a * σ) • deriv (fun t => windowPlace b c o (CapPiece.loop t)) t,
            β • windowFraming b + e • deriv (fun t => windowPlace b c o (CapPiece.loop t)) t,
            X) := by
      rcases hz with ⟨t, ⟨hS, ht⟩, h⟩ | ⟨t, ⟨hS, ht⟩, h⟩
      exacts [⟨1, t, ⟨hS, by rwa [one_mul]⟩, h⟩, ⟨-1, t, ⟨hS, by linarith⟩, h⟩]
    have hne : CapPiece.loopVel t 1 ≠ 0 := (mul_ne_zero_iff.1 hσ.ne').2
    obtain ⟨right, up, hy, he⟩ := CapPiece.exists_branch hne
    obtain ⟨t', ht', -, hv'⟩ := CapPiece.exists_loop_eq_branchPoint right up hy
    obtain ⟨k, hk⟩ := CapPiece.loop_eq_loop_iff.1 (ht'.trans he)
    have hv : CapPiece.loopVel t = CapPiece.loopVel t 1 •
        deriv (branchPoint right up) (CapPiece.loop t 1) := by
      have e : CapPiece.loopVel t = CapPiece.loopVel t' :=
        hk ▸ (CapPiece.loop_add_int_mul t' k).2
      rw [e]
      exact hv'
    refine ⟨right, up, _, hy, he.symm ▸ hS, a * (σ * CapPiece.loopVel t 1), mul_pos ha hσ, β, hβ,
      e * CapPiece.loopVel t 1, ?_⟩
    rw [hvel right up _ hy t he.symm hv, he, smul_smul, smul_smul, mul_assoc]
  · rintro ⟨right, up, y, hy, hS, a, ha, β, hβ, e, rfl⟩
    obtain ⟨t, ht, hne, hv⟩ := CapPiece.exists_loop_eq_branchPoint right up hy
    have hd := hvel right up y hy t ht hv
    have key : ∀ σ : ℝ, σ * σ = 1 → 0 < σ * CapPiece.loopVel t 1 →
        ∃ a' > 0, ∃ β' > (0 : ℝ), ∃ e' : ℝ, ((windowPlace b c o (branchPoint right up y),
          a • deriv (fun y => windowPlace b c o (branchPoint right up y)) y,
          β • windowFraming b + e • deriv (fun y => windowPlace b c o (branchPoint right up y)) y,
          X) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
          (windowPlace b c o (CapPiece.loop t),
            (a' * σ) • deriv (fun t => windowPlace b c o (CapPiece.loop t)) t,
            β' • windowFraming b + e' • deriv (fun t => windowPlace b c o (CapPiece.loop t)) t,
            X) := by
      intro σ _ hp
      refine ⟨a / (σ * CapPiece.loopVel t 1), div_pos ha hp, β, hβ, e / CapPiece.loopVel t 1, ?_⟩
      rw [hd, ht, smul_smul, smul_smul, div_mul_cancel₀ _ hne,
        mul_assoc, div_mul_cancel₀ _ hp.ne']
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr ⟨t, ⟨ht ▸ hS, h⟩, key (-1) (by norm_num) (by linarith)⟩
    · exact Or.inl ⟨t, ⟨ht ▸ hS, h⟩, key 1 (by norm_num) (by linarith)⟩

end DefectTQFT.FRS

end
