/-
Tubes of a sheet measured in turns.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Tubes of a sheet

The tube of width `a` turns about a sheet of a side is where the argument of its map is less
than `2 π a`; in the open side, for `a < 1/4`, it is where the real part is positive and the
imaginary part less than `sin (2 π a)`.  The good part of the tube of width `e` consists of the
components with rim points in both parts of the edge.

## Main definitions

* `FarFloer.FibredDetection.sheetTube`, `FarFloer.FibredDetection.goodTube`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Real Canon Canon.Sutured
open scoped Manifold

namespace FarFloer.FibredDetection

variable {N : Type} {h : N → ℝ} {ψ : N → ℂ} {a b : ℝ} {x : N}

/-- The tube of width `a` turns about the sheet in the side. -/
def sheetTube (h : N → ℝ) (ψ : N → ℂ) (a : ℝ) : Set N :=
  {x | 0 ≤ h x ∧ |(ψ x).arg| < 2 * π * a}

/-- The components of the tube of width `e` with rim points in both parts of the edge. -/
def goodTube [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (P : Piece N)
    (ψ : N → ℂ) (e : ℝ) : Set N :=
  {x ∈ sheetTube P.height ψ e |
    (∃ y ∈ P.rim ψ, 0 ≤ P.sign y ∧ y ∈ connectedComponentIn (sheetTube P.height ψ e) x) ∧
    ∃ y ∈ P.rim ψ, P.sign y ≤ 0 ∧ y ∈ connectedComponentIn (sheetTube P.height ψ e) x}

/-- The tubes grow with the width. -/
theorem sheetTube_mono (hab : a ≤ b) : sheetTube h ψ a ⊆ sheetTube h ψ b :=
  fun _ hx => ⟨hx.1, hx.2.trans_le (by nlinarith [Real.pi_pos])⟩

/-- A tube by real and imaginary parts. -/
theorem mem_sheetTube_iff (hn : ‖ψ x‖ = 1) (ha : 0 < a) (ha' : a < 1 / 4) :
    x ∈ sheetTube h ψ a ↔ 0 ≤ h x ∧ 0 < (ψ x).re ∧ |(ψ x).im| < sin (2 * π * a) := by
  have hπ := Real.pi_pos
  refine and_congr_right fun _ => ?_
  have hbound : 2 * π * a ∈ Icc (-(π / 2)) (π / 2) := ⟨by nlinarith, by nlinarith⟩
  have hsin : (ψ x).im = sin (ψ x).arg := by rw [Complex.sin_arg, hn, div_one]
  constructor
  · intro hlt
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    have hre : 0 < (ψ x).re := by
      have := Complex.abs_arg_lt_pi_div_two_iff.1 (hlt.trans_le hbound.2)
      exact this.resolve_right fun h0 => by simp [h0] at hn
    refine ⟨hre, abs_lt.2 ⟨?_, ?_⟩⟩ <;> rw [hsin]
    · rw [← Real.sin_neg]
      exact Real.strictMonoOn_sin ⟨by linarith [hbound.2], by linarith [hbound.2]⟩
        ⟨by linarith [hbound.2], by linarith [hbound.2]⟩ h1
    · exact Real.strictMonoOn_sin ⟨by linarith [hbound.2], by linarith [hbound.2]⟩ hbound h2
  · rintro ⟨hre, him⟩
    have harg := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
    obtain ⟨h1, h2⟩ := abs_lt.1 him
    rw [hsin] at h1 h2
    rw [← Real.sin_neg] at h1
    exact abs_lt.2 ⟨(Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith [hbound.2], by nlinarith⟩
      ⟨harg.1.le, harg.2.le⟩).1 h1,
      (Real.strictMonoOn_sin.lt_iff_lt ⟨harg.1.le, harg.2.le⟩ hbound).1 h2⟩

end FarFloer.FibredDetection
