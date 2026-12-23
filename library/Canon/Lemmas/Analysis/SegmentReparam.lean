/-
A smooth increasing function of the line which is the identity near the ends of the segment and
not the identity.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A reparametrisation of the segment other than the identity

A small multiple of a bump function, added to the identity, is a smooth function of the line with
positive derivative which is the identity outside the support of the bump and moves its centre.
On the segment `[0, 1]` it gives an increasing diffeomorphism which is the identity near both
ends and is not the identity.

## Main results

* `Real.exists_contDiff_deriv_pos_eq_id_ne`: the function of the line.
* `Real.exists_segment_reparam_ne_id`: the map of the segment `[0, 1]` it gives.
-/

open scoped ContDiff
open Set

/-- There is a smooth function of the line with positive derivative which is the identity on
`(-∞, 1/4]` and on `[3/4, ∞)` and moves the point `1/2`. -/
theorem Real.exists_contDiff_deriv_pos_eq_id_ne :
    ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ (∀ u, 0 < deriv L u) ∧ (∀ u, u ≤ 1 / 4 → L u = u) ∧
      (∀ u, 1 - 1 / 4 ≤ u → L u = u) ∧ L (1 / 2) ≠ 1 / 2 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hbd : Differentiable ℝ b := hb.differentiable (by simp)
  obtain ⟨C, hC⟩ := (hb.continuous_deriv (by simp)).bounded_above_of_compact_support
    b.hasCompactSupport.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set c : ℝ := 1 / (2 * (C + 1)) with hc
  have hcpos : 0 < c := by positivity
  have hcC : c * C < 1 := by
    rw [hc, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have hzero : ∀ u : ℝ, 1 / 4 ≤ |u - 1 / 2| → b u = 0 := fun u hu => by
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq]
    exact hu
  refine ⟨fun u => u + c * b u, contDiff_id.add (contDiff_const.mul hb), fun u => ?_,
    fun u hu => ?_, fun u hu => ?_, ?_⟩
  · have hd : deriv (fun u => u + c * b u) u = 1 + c * deriv b u :=
      ((hasDerivAt_id u).add ((hbd u).hasDerivAt.const_mul c)).deriv
    rw [hd]
    have h1 : |deriv b u| ≤ C := hC u
    have h2 : -C ≤ deriv b u := by linarith [neg_abs_le (deriv b u)]
    nlinarith
  · have : b u = 0 := hzero u (by rw [abs_of_nonpos (by linarith)]; linarith)
    simp [this]
  · have : b u = 0 := hzero u (by rw [abs_of_nonneg (by linarith)]; linarith)
    simp [this]
  · have h1 : b (1 / 2) = 1 := b.one_of_mem_closedBall (by simp [b])
    simp only [h1, mul_one]
    intro h
    linarith

/-- There is a map `ℓ` of the segment `[0, 1]`, other than the identity, which is given by a
smooth function `L` of the line with positive derivative, the identity on `(-∞, 1/4]` and on
`[3/4, ∞)`. -/
theorem Real.exists_segment_reparam_ne_id :
    ∃ (L : ℝ → ℝ) (ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1), ContDiff ℝ ∞ L ∧
      (∀ u, 0 < deriv L u) ∧ (∀ u, u ≤ 1 / 4 → L u = u) ∧ (∀ u, 1 - 1 / 4 ≤ u → L u = u) ∧
      (∀ u, (ℓ u : ℝ) = L u) ∧ ℓ ≠ id := by
  obtain ⟨L, hL, hL', h0, h1, hne⟩ := Real.exists_contDiff_deriv_pos_eq_id_ne
  have hmono : StrictMono L := strictMono_of_deriv_pos hL'
  have hL0 : L 0 = 0 := h0 0 (by norm_num)
  have hL1 : L 1 = 1 := h1 1 (by norm_num)
  refine ⟨L, fun u => ⟨L u, ?_, ?_⟩, hL, hL', h0, h1, fun _ => rfl, fun h => hne ?_⟩
  · exact hL0.symm.le.trans (hmono.monotone u.2.1)
  · exact (hmono.monotone u.2.2).trans hL1.le
  · have h2 := congrArg Subtype.val (congrFun h ⟨1 / 2, by norm_num, by norm_num⟩)
    exact h2
