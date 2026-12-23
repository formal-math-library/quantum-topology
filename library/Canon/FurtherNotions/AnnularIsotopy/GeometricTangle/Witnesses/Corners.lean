/-
Two diagrams in the annulus, one a tangle, the other not because of the regions at the corners.
-/
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Circles
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Radial

/-!
# The regions at the corners

In the annulus `A_{1,1}` an arc joins the two marked points of the inner rectangle round one end of
the hole, and a vertical segment on the right of the hole joins those of the outer rectangle.
With the arc round the right end this is a tangle.  With the arc round the left end it is not: the
regions at the lower left corners of the two rectangles are shaded differently.

## Main results

* `ComparisonTheorems.AnnularIsotopy.Examples.cornerEq`: an equation of these diagrams.
* `ComparisonTheorems.AnnularIsotopy.Examples.isShading_cornerEq`: its sign is a shading.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set Metric AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology

/-- The arc through the marked points of the inner rectangle of `A_{1,1}`, with centre on the right
of the middle of the hole for `e = 1` and on its left for `e = -1`, and the line through the marked
points of the outer rectangle. -/
noncomputable def cornerEq (e : ℝ) (z : ℂ) : ℝ :=
  (5 / 2 - z.re) * ((29 / 40) ^ 2 - ((z.re - (1 + e * (21 / 40))) ^ 2 + (z.im - 1 / 2) ^ 2))

/-- The equation of the diagrams is smooth. -/
theorem contDiff_cornerEq (e : ℝ) : ContDiff ℝ ∞ (cornerEq e) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  exact (contDiff_const.sub h1).mul (contDiff_const.sub
    (((h1.sub contDiff_const).pow 2).add ((h2.sub contDiff_const).pow 2)))

/-- The diagrams meet the boundary in the marked points. -/
theorem cornerEq_frontier {e : ℝ} (he : e = 1 ∨ e = -1) {p : ℂ} (hp : p ∈ frontier (annulus 1 1)) :
    cornerEq e p = 0 ↔ p ∈ annulusMarks 1 1 := by
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  rw [mem_frontier_annulus' (a := 11 / 2) (b := 5 / 2) (d := 2) (by norm_num) (by norm_num)
    (by norm_num)] at hp
  rw [mem_annulusMarks, cornerEq, mul_eq_zero]
  constructor
  · rintro (h | h)
    · have hre : p.re = 5 / 2 := by linarith
      rcases hp with ⟨-, -, h2 | h2 | h2 | h2⟩ | ⟨h2, -⟩
      · linarith
      · linarith
      · exact Or.inr ⟨⟨1, le_rfl, le_rfl, by push_cast; linarith⟩, Or.inl h2⟩
      · exact Or.inr ⟨⟨1, le_rfl, le_rfl, by push_cast; linarith⟩, Or.inr (by rw [h2]; norm_num)⟩
      · linarith [h2.2]
    · have h1 : (p.re - (1 + e * (21 / 40))) ^ 2 ≤ (29 / 40) ^ 2 := by
        nlinarith [sq_nonneg (p.im - 1 / 2)]
      have h2 : (p.im - 1 / 2) ^ 2 ≤ (29 / 40) ^ 2 := by
        nlinarith [sq_nonneg (p.re - (1 + e * (21 / 40)))]
      have h3 := abs_le_of_sq_le_sq' h1 (by norm_num)
      have h4 := abs_le_of_sq_le_sq' h2 (by norm_num)
      have h0 : p.im = 0 ∨ p.im = 1 → p.re ∈ Icc (0 : ℝ) 2 → p.re = 1 := fun h5 h6 => by
        have h7 : (p.im - 1 / 2) ^ 2 = 1 / 4 := by rcases h5 with h5 | h5 <;> rw [h5] <;> norm_num
        have h8 : (p.re - 1) * (p.re - 1 - e * (21 / 20)) = 0 := by
          linear_combination -h - h7 - (21 / 40) ^ 2 * he2
        rcases mul_eq_zero.1 h8 with h9 | h9
        · linarith
        · rcases he with rfl | rfl
          · linarith [h6.2]
          · linarith [h6.1]
      rcases hp with ⟨-, -, h5 | h5 | h5 | h5⟩ | ⟨h5, h6, h7 | h7 | h7 | h7⟩
      · rcases he with rfl | rfl <;> linarith [h3.1]
      · rcases he with rfl | rfl <;> linarith [h3.2]
      · linarith [h4.1]
      · linarith [h4.2]
      · exfalso
        have h8 : (p.im - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [h6.1, h6.2]
        rw [h7] at h
        rcases he with rfl | rfl <;> nlinarith [sq_nonneg (p.im - 1 / 2)]
      · exfalso
        have h8 : (p.im - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [h6.1, h6.2]
        rw [h7] at h
        rcases he with rfl | rfl <;> nlinarith [sq_nonneg (p.im - 1 / 2)]
      · exact Or.inl ⟨⟨1, le_rfl, le_rfl, by rw [h0 (Or.inl h7) h5, Nat.cast_one]⟩, Or.inl h7⟩
      · exact Or.inl ⟨⟨1, le_rfl, le_rfl, by rw [h0 (Or.inr h7) h5, Nat.cast_one]⟩, Or.inr h7⟩
  · rintro (⟨⟨i, h1, h2, h3⟩, h4⟩ | ⟨⟨i, h1, h2, h3⟩, h4⟩)
    · obtain rfl : i = 1 := le_antisymm h2 h1
      refine Or.inr ?_
      rw [Nat.cast_one] at h3
      rw [h3]
      rcases h4 with h4 | h4 <;> rw [h4] <;> linear_combination (-(21 / 40) ^ 2) * he2
    · obtain rfl : i = 1 := le_antisymm h2 h1
      refine Or.inl ?_
      rw [h3]
      norm_num

/-- The equation is regular at its zeros, also along the boundary at the marked points. -/
theorem fderiv_cornerEq_ne_zero {e : ℝ} (he : e = 1 ∨ e = -1) {p : ℂ} (h0 : cornerEq e p = 0) :
    fderiv ℝ (cornerEq e) p ≠ 0 ∧ (p ∈ annulusMarks 1 1 → fderiv ℝ (cornerEq e) p 1 ≠ 0) := by
  let u : ℂ → ℝ := fun z => 5 / 2 - z.re
  let c : ℂ := ⟨1 + e * (21 / 40), 1 / 2⟩
  let h : ℂ → ℝ := fun z => (29 / 40) ^ 2 - Complex.normSq (z - c)
  have hu' : HasFDerivAt u (-Complex.reCLM) p := Complex.reCLM.hasFDerivAt.const_sub _
  have hh := hasFDerivAt_comp_normSq_sub (c := c) (p := p) (P := fun ρ => (29 / 40) ^ 2 - ρ)
    (contDiff_const.sub contDiff_id)
  have hhv : ∀ v : ℂ, fderiv ℝ h p v =
      -(2 * (p.re - c.re) * v.re + 2 * (p.im - c.im) * v.im) := fun v => by
    rw [hh.fderiv, deriv_const_sub, deriv_id'']
    exact neg_one_mul _
  have huh : cornerEq e = fun z => u z * h z := funext fun z => by
    simp only [cornerEq, u, h, c, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq]
  rw [huh] at h0 ⊢
  by_cases h1 : u p = 0
  · have h2 : fderiv ℝ (fun z => u z * h z) p 1 ≠ 0 := by
      rw [fderiv_mul_of_eq_zero hu'.differentiableAt hh.differentiableAt h1, hu'.fderiv]
      refine mul_ne_zero (fun h3 => ?_) (by simp)
      have h4 : p.re = 5 / 2 := by linarith [show 5 / 2 - p.re = 0 from h1]
      simp only [c, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, h4] at h3
      rcases he with rfl | rfl <;> nlinarith [sq_nonneg (p.im - 1 / 2)]
    exact ⟨fun h3 => h2 (by rw [h3]; rfl), fun _ => h2⟩
  · have h2 : h p = 0 := (mul_eq_zero.1 h0).resolve_left h1
    have h3 : ∀ v, fderiv ℝ (fun z => u z * h z) p v =
        u p * -(2 * (p.re - c.re) * v.re + 2 * (p.im - c.im) * v.im) := fun v => by
      rw [← hhv, ← fderiv_mul_of_eq_zero hh.differentiableAt hu'.differentiableAt h2]
      simp only [h, mul_comm]
    refine ⟨fun h4 => ?_, fun hp => ?_⟩
    · have h5 := h3 (p - c)
      rw [h4, zero_apply, eq_comm, mul_eq_zero, or_iff_right h1] at h5
      simp only [h, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h2 h5
      have h6 : ((29 : ℝ) / 40) ^ 2 = 0 := by linear_combination h2 - h5 / 2
      norm_num at h6
    · rw [h3, Complex.one_re, Complex.one_im]
      refine mul_ne_zero h1 fun h4 => ?_
      have h5 : p.re = 1 + e * (21 / 40) := by linarith [show c.re = 1 + e * (21 / 40) from rfl]
      rcases mem_annulusMarks.1 hp with ⟨⟨i, h6, h7, h8⟩, -⟩ | ⟨⟨i, h6, h7, h8⟩, -⟩
      · obtain rfl : i = 1 := le_antisymm h7 h6
        rw [h8] at h5
        rcases he with rfl | rfl <;> norm_num at h5
      · obtain rfl : i = 1 := le_antisymm h7 h6
        rw [h8] at h5
        rcases he with rfl | rfl <;> norm_num at h5

/-- The sign of the equation is a shading of what the diagram leaves of the annulus. -/
theorem isShading_cornerEq {e : ℝ} (he : e = 1 ∨ e = -1) :
    IsShading (annulus 1 1) {z ∈ annulus 1 1 | cornerEq e z = 0}
      fun z => decide (0 < cornerEq e z) :=
  isShading_sign (contDiff_cornerEq e).continuous.continuousOn
    (fun _ hp h0 => (cornerEq_frontier he hp).1 h0)
    fun _ _ h0 => ⟨_, contDiff_cornerEq e, (fderiv_cornerEq_ne_zero he h0).1,
      (fderiv_cornerEq_ne_zero he h0).2, Filter.Eventually.of_forall fun _ _ => rfl⟩

/-- The diagrams consist of the points of a line and of a circle. -/
theorem setOf_cornerEq (e : ℝ) : {z ∈ annulus 1 1 | cornerEq e z = 0} =
    annulus 1 1 ∩ ({z | z.re = 5 / 2} ∪ sphere ⟨1 + e * (21 / 40), 1 / 2⟩ (29 / 40)) := by
  ext z
  refine and_congr_right fun _ => ?_
  rw [cornerEq, mul_eq_zero, sub_eq_zero, sub_eq_zero, mem_union, mem_sphere, Complex.dist_eq,
    ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, ← sq, ← sq, eq_comm, eq_comm (a := ((29 : ℝ) / 40) ^ 2)]
  rfl

end ComparisonTheorems.AnnularIsotopy.Examples
