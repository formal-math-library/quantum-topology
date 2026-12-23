/-
Fields on the punctured strip that are tangent to the sides of a triangle.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleKernel
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# Rigidity on the punctured strip

A function holomorphic on the open strip, continuous up to the edges away from the puncture, with
limit zero at the two ends and at the puncture, whose values on the three edges lie on lines that
turn as the sides of a triangle do, is zero.  This is the kernel of the linearised equation at one
factor of a product of small triangles, read on the strip.

## Main results

* `FloerAnalysis.eqOn_zero_of_tangent_strip`: the rigidity.
-/

noncomputable section

open Set Filter Topology Metric Complex HeegaardFloer
open scoped Real

namespace FloerAnalysis

/-- **Rigidity on the punctured strip.**  The arcs of the circle are `La`, `Lc`, `Lb` as in
`eqOn_zero_of_tangent_triangle`, read through the map of the disc onto the strip. -/
theorem eqOn_zero_of_tangent_strip {η : ℂ → ℂ}
    (hc : ContinuousOn η ({w | w.re ∈ Icc (0 : ℝ) 1} \ {0}))
    (hd : DifferentiableOn ℂ η {w | w.re ∈ Ioo (0 : ℝ) 1})
    (hbot : Tendsto η (comap im atBot ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 0))
    (htop : Tendsto η (comap im atTop ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 0))
    (hzero : Tendsto η (𝓝[{w | w.re ∈ Icc (0 : ℝ) 1} \ {0}] 0) (𝓝 0))
    {La Lb Lc : ℝ → ℝ} (hLa : ContinuousOn La (Icc (-(π / 2)) (π / 2)))
    (hLc : ContinuousOn Lc (Icc (π / 2) π)) (hLb : ContinuousOn Lb (Icc π (3 * π / 2)))
    (hsa : ∀ t ∈ Ioo (-(π / 2)) (π / 2),
      ∃ r : ℝ, η (stripInv (exp (t * I))) = r * exp (La t * I))
    (hsc : ∀ t ∈ Ioo (π / 2) π, ∃ r : ℝ, η (stripInv (exp (t * I))) = r * exp (Lc t * I))
    (hsb : ∀ t ∈ Ioo π (3 * π / 2), ∃ r : ℝ, η (stripInv (exp (t * I))) = r * exp (Lb t * I))
    {mx my mv : ℤ} (hx : Lb (3 * π / 2) - La (-(π / 2)) + mx * π ∈ Ioo 0 π)
    (hy : Lc π - Lb π + my * π ∈ Ioo 0 π) (hv : Lc (π / 2) - La (π / 2) + mv * π ∈ Ioo 0 π)
    (hm : mv = mx + my) : EqOn η 0 ({w | w.re ∈ Icc (0 : ℝ) 1} \ {0}) := by
  classical
  obtain ⟨U, hUx, hUy, hUv, hU⟩ := exists_continuousMap_of_ends hc hbot htop hzero
  set h : ℂ → ℂ := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then U ⟨z, hz⟩ else 0 with hh
  have hhU : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), h z = U ⟨z, hz⟩ := fun z hz => dif_pos hz
  have hoff : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ -I → z ≠ -1 → z ≠ I → h z = η (stripInv z) :=
    fun z hz h1 h2 h3 => (hhU z hz).trans (hU ⟨z, hz⟩ h1 h2 h3)
  have hcont : ContinuousOn h (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact U.continuous.congr fun z => (hhU z.1 z.2).symm
  have hball : ∀ z : ℂ, ‖z‖ < 1 → z ≠ -I ∧ z ≠ -1 ∧ z ≠ I := fun z hz => by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp at hz
  have hdiff : DifferentiableOn ℂ h (ball 0 1) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have him : 0 < (halfPlanePoint z).im := by
      rw [im_halfPlanePoint, normSq_eq_norm_sq]
      refine div_pos (by nlinarith [norm_nonneg z]) (normSq_pos.2 ?_)
      exact one_sub_I_mul_ne_zero (hball z hz1).1
    have hhp : DifferentiableAt ℂ halfPlanePoint z := by
      unfold halfPlanePoint
      exact DifferentiableAt.div (by fun_prop) (by fun_prop)
        (one_sub_I_mul_ne_zero (hball z hz1).1)
    have hinv : DifferentiableAt ℂ stripInv z := by
      unfold stripInv
      exact (hhp.clog (Or.inr him.ne')).div_const _
    have hs : (stripInv z).re ∈ Ioo (0 : ℝ) 1 := ⟨re_stripInv_pos hz1, re_stripInv_lt_one hz1⟩
    have hopen : IsOpen {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_re
    refine (((hd.differentiableAt (hopen.mem_nhds hs)).comp z hinv).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    obtain ⟨h1, h2, h3⟩ := hball w (mem_ball_zero_iff.1 hw)
    exact hoff w (ball_subset_closedBall hw) h1 h2 h3
  have hH : DiffContOnCl ℂ h (ball 0 1) :=
    ⟨hdiff, by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
  -- the vertices and the open arcs
  have hcirc : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  have hvert : ∀ (t : ℝ) (L : ℝ), (exp (t * I) = -I ∨ exp (t * I) = -1 ∨ exp (t * I) = I) →
      ∃ r : ℝ, h (exp (t * I)) = r * exp (L * I) := fun t L ht => ⟨0, by
    rcases ht with ht | ht | ht
    · rw [hhU _ (hcirc t), hUx _ ht, ofReal_zero, zero_mul]
    · rw [hhU _ (hcirc t), hUy _ ht, ofReal_zero, zero_mul]
    · rw [hhU _ (hcirc t), hUv _ ht, ofReal_zero, zero_mul]⟩
  have harc : ∀ (t L : ℝ), (∃ r : ℝ, η (stripInv (exp (t * I))) = r * exp (L * I)) →
      ∃ r : ℝ, h (exp (t * I)) = r * exp (L * I) := fun t L ⟨r, hr⟩ => by
    by_cases ht : exp (t * I) = -I ∨ exp (t * I) = -1 ∨ exp (t * I) = I
    · exact hvert t L ht
    · rw [not_or, not_or] at ht
      exact ⟨r, by rw [hoff _ (hcirc t) ht.1 ht.2.1 ht.2.2, hr]⟩
  have ex : exp ((-(π / 2) : ℝ) * I) = -I := by
    rw [ofReal_neg, neg_mul, exp_neg]; push_cast; rw [exp_pi_div_two_mul_I, inv_I]
  have ev : exp ((π / 2 : ℝ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  have ey : exp ((π : ℝ) * I) = -1 := exp_pi_mul_I
  have ex' : exp ((3 * π / 2 : ℝ) * I) = -I := by
    rw [show ((3 * π / 2 : ℝ) : ℂ) * I = ((-(π / 2) : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring,
      exp_add, exp_two_pi_mul_I, mul_one, ex]
  have hall : ∀ {a b : ℝ} {L : ℝ → ℝ},
      (∀ t ∈ Ioo a b, ∃ r : ℝ, η (stripInv (exp (t * I))) = r * exp (L t * I)) →
      (exp (a * I) = -I ∨ exp (a * I) = -1 ∨ exp (a * I) = I) →
      (exp (b * I) = -I ∨ exp (b * I) = -1 ∨ exp (b * I) = I) →
      ∀ t ∈ Icc a b, ∃ r : ℝ, h (exp (t * I)) = r * exp (L t * I) := by
    intro a b L hs hea heb t ht
    rcases ht.1.eq_or_lt with rfl | h1
    · exact hvert a _ hea
    rcases ht.2.eq_or_lt with rfl | h2
    · exact hvert t _ heb
    exact harc t _ (hs t ⟨h1, h2⟩)
  have hzero' := eqOn_zero_of_tangent_triangle hH hLa hLc hLb
    (hall hsa (Or.inl ex) (Or.inr (Or.inr ev))) (hall hsc (Or.inr (Or.inr ev)) (Or.inr (Or.inl ey)))
    (hall hsb (Or.inr (Or.inl ey)) (Or.inl ex')) hx hy hv hm
  intro w hw
  have hw1 : w.re ∈ Icc (0 : ℝ) 1 := hw.1
  have hne1 : stripMap w ≠ -1 := fun e => hw.2 ((stripMap_eq_neg_one_iff hw1).1 e)
  have hmem : stripMap w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (norm_stripMap_le hw1.1 hw1.2)
  have := hzero' hmem
  rwa [hoff _ hmem (stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hw1.1 hw1.2)) hne1 (stripMap_ne_I hw1),
    stripInv_stripMap hw1] at this

end FloerAnalysis
