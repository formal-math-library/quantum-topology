/-
The moving curves at a node in the coordinates of all three slots.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodeFamily
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodePoint

/-!
# The moving curves short of the legs

Short of the legs the curves that move at a node keep where the map of the node is linear: their
abscissas in all three slots are at most `5/2`.

## Main results

* `Clasper.GraphLink.slotX_nodeCurve_le`
-/

open Set Function Real
open scoped ContDiff Topology

noncomputable section

namespace Clasper.GraphLink

open Manifold3.GraphLink (slotX)

/-- Short of the legs the radius of a moving curve is at most `297/100`. -/
theorem nodeRadius_le (v : ℝ) {φ : ℝ} (h : cos φ ≤ 21 / 25) : nodeRadius v φ ≤ 297 / 100 := by
  obtain ⟨h0, h1⟩ := stage_mem 1 v
  obtain ⟨w0, w1⟩ := legWeight_mem φ
  obtain ⟨g0, g1⟩ := frontWeight_mem φ
  have hline : -1 / 10 ≤ cos φ → sin φ ≠ 0 ∧ 8 / 5 / |sin φ| ≤ 296 / 100 := fun hl => by
    have hs : 542 / 1000 ≤ |sin φ| := by
      nlinarith [Real.sin_sq_add_cos_sq φ, sq_abs (sin φ), abs_nonneg (sin φ)]
    refine ⟨abs_pos.1 (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]; linarith
  have ht : turnRadius φ ≤ 297 / 100 := by
    have hc : Polar.coreRadius φ ≤ 29 / 10 := by
      rw [Polar.coreRadius]
      nlinarith [Polar.sqrt_sq_eq φ, Real.sqrt_nonneg (cos φ ^ 2 + 3), neg_one_le_cos φ]
    rcases le_or_gt (cos φ) (81 / 100) with hl | hl
    · rw [turnRadius, legWeight_eq_zero hl]; linarith
    rw [turnRadius]
    nlinarith [(hline (by linarith)).2]
  have ho : ovalRadius φ ≤ 297 / 100 := by
    rcases le_or_gt (cos φ) (-1 / 10) with hl | hl
    · rw [ovalRadius, frontWeight_eq_zero hl]; linarith [(backRadius_mem φ).2]
    rw [ovalRadius]
    nlinarith [(backRadius_mem φ).2,
      (sideRadius_mem (hline hl.le).1).2.trans (hline hl.le).2]
  rw [nodeRadius]
  nlinarith

/-- **Short of the legs the abscissas in all slots are at most `5/2`.** -/
theorem slotX_nodeCurve_le (b : Bool) (v : ℝ) (k j : Fin 3) {φ : ℝ} (h : cos φ ≤ 21 / 25) :
    slotX j (nodeCurve b v k φ).2 ≤ 5 / 2 := by
  set ψ := φ + 2 * π * (((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / 3 with hψ
  have e : slotX j (nodeCurve b v k φ).2 = nodeRadius v φ * cos ψ := by
    have : (starRingEnd ℂ) (slotDir j) * (slotDir k * Complex.exp (φ * Complex.I)) =
        Complex.exp (ψ * Complex.I) := by
      simp only [slotDir, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_add, hψ]
      congr 1
      push_cast
      ring
    simp only [slotX, nodeCurve, slotRot, Polar.polarPoint]
    rw [mul_left_comm (slotDir k), mul_left_comm, this, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  rw [e]
  have hR := nodeRadius_le v h
  have hR0 := one_le_nodeRadius v (show cos φ < 1 by linarith)
  have hsum : cos ψ = cos φ ∨ cos φ + cos ψ ≤ 1 := by
    obtain ⟨h1, h2, -⟩ := Polar.cos_add_cos_le_one φ
    have a : cos (φ + 2 * π / 3 + 2 * π * (-1 : ℤ)) = cos (φ + 2 * π / 3) := by
      rw [mul_comm (2 * π), cos_add_int_mul_two_pi]
    have c : cos (φ - 2 * π / 3 + 2 * π * (1 : ℤ)) = cos (φ - 2 * π / 3) := by
      rw [mul_comm (2 * π), cos_add_int_mul_two_pi]
    push_cast at a c
    fin_cases k <;> fin_cases j <;> simp [hψ] <;>
      first
      | (right; convert h1 using 2 <;> (congr 1; ring1))
      | (right; convert h2 using 2 <;> (congr 1; ring1))
      | (right; rw [← a] at h1; convert h1 using 2 <;> (congr 1; ring1))
      | (right; rw [← c] at h2; convert h2 using 2 <;> (congr 1; ring1))
  rcases le_or_gt (cos ψ) (21 / 25) with hψ' | hψ'
  · nlinarith
  · rcases hsum with he | hs
    · nlinarith
    · nlinarith [nodeRadius_le_two v (φ := φ) (by linarith), cos_le_one ψ]

end Clasper.GraphLink
