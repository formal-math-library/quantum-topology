import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link

/-!
# A point is moved along a free segment

A segment in an open part of the open square carries a plane automorphism, fixed off that part,
which moves its first end to its second.  Along a horizontal segment it keeps the heights, so it
keeps the order of the points of every horizontal line.

## Main results

* `BordismPresentation.StringNets.exists_isPlaneAut_segment`: the automorphism.
* `BordismPresentation.StringNets.IsPlaneAut.re_lt_re`: the order on horizontal lines is kept.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped NNReal

/-- **A point is moved along a segment of an open part of the open square** by an automorphism
fixed off that part, which keeps the heights if the segment is horizontal. -/
theorem exists_isPlaneAut_segment {a b : ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hOs : O ⊆ openUnitSquare) (hseg : segment ℝ a b ⊆ O) :
    ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧ F a = b ∧ (∀ z ∉ O, F z = z) ∧
      (a.im = b.im → ∀ z, (F z).im = z.im) := by
  have hcomp : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image ℝ a b]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hcomp.exists_cthickening_subset_open hO hseg
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * (|(b - a).re| + |(b - a).im|) / δ + 1)
  have hN1 : 16 * (|(b - a).re| + |(b - a).im|) / δ < N := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN1
  set d : ℂ := (N : ℝ)⁻¹ • (b - a) with hd
  have hsize : |d.re| ≤ δ / 16 ∧ |d.im| ≤ δ / 16 := by
    have h1 : 16 * (|(b - a).re| + |(b - a).im|) ≤ δ * N := by
      rw [div_lt_iff₀ hδ] at hN1
      linarith
    simp only [hd, Complex.smul_re, Complex.smul_im, smul_eq_mul, ← div_eq_inv_mul, abs_div,
      abs_of_pos hN0, div_le_iff₀ hN0]
    constructor <;> linarith [abs_nonneg (b - a).re, abs_nonneg (b - a).im]
  suffices h : ∀ k ≤ N, ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧ F a = a + (k : ℝ) • d ∧
      (∀ z ∉ O, F z = z) ∧ (a.im = b.im → ∀ z, (F z).im = z.im) by
    obtain ⟨F, h1, h2, h3, h4⟩ := h N le_rfl
    refine ⟨F, h1, ?_, h3, h4⟩
    rw [h2, hd, smul_smul, mul_inv_cancel₀ hN0.ne', one_smul, add_sub_cancel]
  intro k
  induction k with
  | zero => exact fun _ => ⟨Homeomorph.refl ℂ, IsPlaneAut.refl, by simp, fun z _ => rfl,
      fun _ z => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨F, hF, hFa, hFO, hFim⟩ := ih (Nat.le_of_succ_le hk)
    set p : ℂ := a + (k : ℝ) • d with hp
    -- the bump at the point reached
    have hpseg : p ∈ segment ℝ a b := by
      rw [segment_eq_image']
      refine ⟨k / N, ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one hN0]
        exact_mod_cast Nat.le_of_succ_le hk
      · show a + (k / N : ℝ) • (b - a) = p
        rw [hp, hd, div_eq_mul_inv, mul_smul]
    have hnear : ∀ x, boxDist p x < δ / 2 → x ∈ O := fun x hx =>
      hsub (Metric.mem_cthickening_of_dist_le x p δ _ hpseg
        ((dist_le_two_mul_boxDist p x).trans (by linarith)))
    let T : ℂ → ℝ := fun x => max 0 (δ / 16 + -(1 / 4) * boxDist p x)
    have hT : IsTameFun (1 / 4) T := (IsTameFun.const 0).max
      (((isTameFun_boxDist p).const_mul (c := -(1 / 4)) (by norm_num)).const_add (δ / 16))
    have hzero : ∀ (t : ℝ) x, x ∉ O → clampTo (T x) t = 0 := fun t x hx => by
      have : δ / 2 ≤ boxDist p x := not_lt.1 fun h => hx (hnear x h)
      rw [show T x = 0 from max_eq_left (by linarith), clampTo_zero_left]
    have hout : ∀ x ∉ openUnitSquare, x ∉ O := fun x hx h => hx (hOs h)
    obtain ⟨D, hD, hDd, -⟩ := exists_isPlaneAut_disp ((IsTameFun.const d.re).clamp hT)
      ((IsTameFun.const d.im).clamp hT) (fun x hx => hzero _ x (hout x hx))
      (fun x hx => hzero _ x (hout x hx))
    refine ⟨F.trans D, hF.trans hD, ?_, fun z hz => ?_, fun hab z => ?_⟩
    · show D (F a) = _
      have hT0 : δ / 16 ≤ T p := le_max_of_le_right (by simp [boxDist])
      rw [hFa, hDd]
      push_cast
      rw [add_smul, one_smul, ← add_assoc, ← hp]
      apply Complex.ext <;>
        simp [disp, clampTo_of_abs_le (hsize.1.trans hT0), clampTo_of_abs_le (hsize.2.trans hT0)]
    · show D (F z) = z
      rw [hFO z hz, hDd]
      simp [disp, hzero _ z hz]
    · show (D (F z)).im = z.im
      have hd0 : d.im = 0 := by simp [hd, hab]
      have hclamp : clampTo (T (F z)) 0 = 0 := by
        have : (0 : ℝ) ≤ T (F z) := le_max_left _ _
        exact clampTo_of_abs_le (by simpa using this)
      rw [hDd, ← hFim hab z]
      simp [disp, hd0, hclamp]

/-- An automorphism that keeps the heights keeps the order on horizontal lines. -/
theorem IsPlaneAut.re_lt_re {F : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F) (him : ∀ z, (F z).im = z.im)
    {z w : ℂ} (hzw : z.re < w.re) (hline : z.im = w.im) : (F z).re < (F w).re := by
  let f : ℝ → ℝ := fun t => (F ⟨t, z.im⟩).re
  have hfc : Continuous f := Complex.continuous_re.comp <| F.continuous.comp <| by
    have e : (fun t : ℝ => (⟨t, z.im⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (z.im : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp
    rw [e]
    fun_prop
  have hinj : Function.Injective f := fun s t hst => by
    simpa using congrArg Complex.re (F.injective
      (Complex.ext hst ((him ⟨s, z.im⟩).trans (him ⟨t, z.im⟩).symm)))
  have hfix : ∀ t, t ∉ Ioo (0 : ℝ) 1 → f t = t := fun t ht => by
    show (F ⟨t, z.im⟩).re = t
    rw [hF.fixed _ fun h => ht h.1]
  rcases hfc.strictMono_of_inj hinj with hm | hm
  · have := hm hzw
    simpa only [f, show (⟨z.re, z.im⟩ : ℂ) = z from rfl,
      show (⟨w.re, z.im⟩ : ℂ) = w from Complex.ext rfl hline] using this
  · have := hm (show (-1 : ℝ) < 2 by norm_num)
    rw [hfix 2 (fun h => by linarith [h.2]), hfix (-1) (fun h => by linarith [h.1])] at this
    norm_num at this

end BordismPresentation.StringNets
