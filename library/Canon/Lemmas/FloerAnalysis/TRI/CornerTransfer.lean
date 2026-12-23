/-
Gradients of a triangle in the chart of the strip and in the chart turned to its corner.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gradients in two charts of the triangle

The forms of one map of the disc in two turned strips have at corresponding points gradients
proportional to the absolute values of the complex derivatives of the two charts.  Near the
puncture `0` of the strip the point corresponds to one deep in the end of the chart turned by
`-i`: the exponential of `π` times its height is at most a multiple of the distance from the
puncture, and the quotient of the two derivatives at most a multiple of the inverse distance.

## Main results

* `FloerAnalysis.norm_fderivWithin_cornerForm`: the gradient and the derivative of the chart.
* `FloerAnalysis.exists_cornerTransfer`: the transfer near the puncture.
-/

open Complex Set HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Real linear maps of the plane composed with the multiplication by a complex number. -/
theorem norm_comp_mul_bounds (G : ℂ →L[ℝ] W) (c : ℂ) :
    ‖G.comp ((c • (1 : ℂ →L[ℝ] ℂ)).comp equivRealProdCLM.symm.toContinuousLinearMap)‖ ≤
        2 * ‖c‖ * ‖G‖ ∧
      ‖c‖ * ‖G‖ ≤
        ‖G.comp ((c • (1 : ℂ →L[ℝ] ℂ)).comp equivRealProdCLM.symm.toContinuousLinearMap)‖ := by
  set ι : ℝ × ℝ →L[ℝ] ℂ := equivRealProdCLM.symm.toContinuousLinearMap
  have hι : ∀ a : ℝ × ℝ, ‖ι a‖ ≤ 2 * ‖a‖ := fun a => by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [ι, ContinuousLinearEquiv.coe_coe, equivRealProdCLM_symm_apply, re_coord, im_coord,
      Prod.norm_def, Real.norm_eq_abs]
    linarith [le_max_left |a.1| |a.2|, le_max_right |a.1| |a.2|]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_, ?_⟩
  · show ‖G (c * ι a)‖ ≤ _
    calc ‖G (c * ι a)‖ ≤ ‖G‖ * (‖c‖ * ‖ι a‖) := (G.le_opNorm _).trans (by rw [norm_mul])
      _ ≤ ‖G‖ * (‖c‖ * (2 * ‖a‖)) := by gcongr; exact hι a
      _ = _ := by ring
  · set L := G.comp ((c • (1 : ℂ →L[ℝ] ℂ)).comp ι)
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [mul_comm, ← le_div_iff₀ (norm_pos_iff.2 hc)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    have hb : G b = L (equivRealProdCLM (b / c)) := by
      show G b = G (c * ι (equivRealProdCLM (b / c)))
      rw [show ι (equivRealProdCLM (b / c)) = b / c from equivRealProdCLM.symm_apply_apply _,
        mul_div_cancel₀ b hc]
    rw [hb, div_mul_eq_mul_div, mul_div_assoc]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [equivRealProdCLM_apply, Prod.norm_def, ← norm_div]
    exact max_le (abs_re_le_norm _) (abs_im_le_norm _)

/-- The form of a map in a turned strip is differentiable where the map is, with gradient
proportional to the derivative of the chart. -/
theorem norm_fderivWithin_cornerForm {g : ℂ → W} {r : ℂ} (hr : ‖r‖ = 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hv : discChart r (p.1 + p.2 * I) ∉ triangleVertices)
    (hg : DifferentiableWithinAt ℝ g (Metric.closedBall 0 1 \ triangleVertices)
      (discChart r (p.1 + p.2 * I)))
    {c : ℂ} (hc : HasDerivAt (discChart r) c (p.1 + p.2 * I)) :
    let G := fderivWithin ℝ g (Metric.closedBall 0 1 \ triangleVertices)
      (discChart r (p.1 + p.2 * I))
    ‖fderivWithin ℝ (cornerForm r g) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ 2 * ‖c‖ * ‖G‖ ∧
      ‖c‖ * ‖G‖ ≤ ‖fderivWithin ℝ (cornerForm r g) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ := by
  intro G
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  set P : Set ℂ := Metric.closedBall 0 1 \ triangleVertices
  set ι : ℝ × ℝ →L[ℝ] ℂ := equivRealProdCLM.symm.toContinuousLinearMap
  have hι : ι p = p.1 + p.2 * I := by simp [ι, equivRealProdCLM_symm_apply]
  have hchart : HasFDerivWithinAt (fun q : ℝ × ℝ => discChart r (ι q))
      ((c • (1 : ℂ →L[ℝ] ℂ)).comp ι) S p :=
    ((hι ▸ hc.complexToReal_fderiv).comp p ι.hasFDerivAt).hasFDerivWithinAt
  have hmaps : (fun q : ℝ × ℝ => discChart r (ι q)) ⁻¹' P ∈ 𝓝[S] p := by
    have hvert : triangleVerticesᶜ ∈ 𝓝 (discChart r (ι p)) := by
      refine IsOpen.mem_nhds ?_ (by rwa [hι])
      exact ((finite_singleton I).insert (-1) |>.insert (-I)).isClosed.isOpen_compl
    filter_upwards [self_mem_nhdsWithin, hchart.continuousWithinAt hvert] with q hq hq'
    refine ⟨mem_closedBall_zero_iff.2 (norm_discChart_le hr ?_), hq'⟩
    simpa [ι, equivRealProdCLM_symm_apply] using hq.1
  have hcomp : HasFDerivWithinAt (cornerForm r g) (G.comp ((c • (1 : ℂ →L[ℝ] ℂ)).comp ι)) S p := by
    have h := (HasFDerivWithinAt.comp p (g := g) (f := fun q : ℝ × ℝ => discChart r (ι q))
      (by rw [hι]; exact hg.hasFDerivWithinAt) (hchart.mono inter_subset_left)
      (fun q hq => hq.2 : MapsTo _ (S ∩ (fun q : ℝ × ℝ => discChart r (ι q)) ⁻¹' P) P)
      ).mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin hmaps)
    exact h.congr' (fun q _ => by simp [cornerForm, ι, equivRealProdCLM_symm_apply]) hp
  rw [hcomp.fderivWithin (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) p hp)]
  exact norm_comp_mul_bounds G c

/-- **The transfer near the puncture.**  A point of the strip near the puncture `0` is a point deep
in the end of the chart at `-1`, and the gradients in the two charts compare as the inverse of the
distance from the puncture. -/
theorem exists_cornerTransfer :
    ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ 0 → ‖p‖ < ε →
      ∃ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        discChart (-I) (q.1 + q.2 * I) = discChart 1 (p.1 + p.2 * I) ∧
        Real.exp (π * q.2) ≤ 16 * ‖p‖ ∧
        ∀ {g : ℂ → W}, DifferentiableWithinAt ℝ g (Metric.closedBall 0 1 \ triangleVertices)
            (discChart 1 (p.1 + p.2 * I)) →
          ‖p‖ * ‖fderivWithin ℝ (cornerForm 1 g) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤
            240 * ‖fderivWithin ℝ (cornerForm (-I) g) (Icc (0 : ℝ) 1 ×ˢ univ) q‖ := by
  refine ⟨1 / 32, by norm_num, by norm_num, fun p hp hp0 hsmall => ?_⟩
  set w : ℂ := p.1 + p.2 * I with hw
  have hwre : w.re ∈ Icc (0 : ℝ) 1 := by rw [hw, re_coord]; exact hp.1
  have hw0 : w ≠ 0 := fun h => hp0 (Prod.ext (by simpa [hw] using congrArg Complex.re h)
    (by simpa [hw] using congrArg Complex.im h))
  have hwp : ‖p‖ ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖p‖ := by
    refine ⟨?_, ?_⟩
    · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (by simpa [hw] using abs_re_le_norm w) (by simpa [hw] using abs_im_le_norm w)
    · refine (norm_le_abs_re_add_abs_im w).trans ?_
      rw [hw, re_coord, im_coord, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [le_max_left |p.1| |p.2|, le_max_right |p.1| |p.2|]
  set E := cexp (π * I * w) with hE
  have hζ : ‖(π : ℂ) * I * w‖ = π * ‖w‖ := by
    simp [norm_real, abs_of_pos Real.pi_pos]
  have hζle : ‖(π : ℂ) * I * w‖ ≤ 8 * ‖p‖ := by
    rw [hζ]; nlinarith [Real.pi_le_four, hwp.2, norm_nonneg w, Real.pi_pos]
  have hζge : ‖p‖ ≤ ‖(π : ℂ) * I * w‖ := by
    rw [hζ]; nlinarith [Real.pi_gt_three, hwp.1, norm_nonneg w]
  have hexp : ‖E - 1 - π * I * w‖ ≤ ‖(π : ℂ) * I * w‖ ^ 2 :=
    norm_exp_sub_one_sub_id_le (by linarith)
  have hup : ‖E - 1‖ ≤ 16 * ‖p‖ := by
    have := norm_le_norm_add_norm_sub' (E - 1) ((π : ℂ) * I * w)
    nlinarith [norm_nonneg ((π : ℂ) * I * w)]
  have hlow : ‖p‖ ≤ 2 * ‖E - 1‖ := by
    have := norm_le_norm_add_norm_sub ((E : ℂ) - 1) ((π : ℂ) * I * w)
    nlinarith [norm_nonneg ((π : ℂ) * I * w), norm_nonneg p]
  have hE1 : E ≠ 1 := fun h => by
    have : 0 < ‖p‖ := norm_pos_iff.2 hp0
    rw [h, sub_self, norm_zero] at hlow
    linarith
  have h1E : 3 / 2 ≤ ‖1 + E‖ ∧ ‖1 + E‖ ≤ 5 / 2 := by
    have h2 : (1 : ℂ) + E = 2 + (E - 1) := by ring
    have ha := norm_sub_norm_le (2 : ℂ) (-(E - 1))
    have hb := norm_add_le (2 : ℂ) (E - 1)
    rw [norm_neg, sub_neg_eq_add, ← h2, Complex.norm_ofNat] at ha
    rw [← h2, Complex.norm_ofNat] at hb
    exact ⟨by linarith, by linarith⟩
  have hEi : 1 / 2 ≤ ‖E + I‖ := by
    have h1 : (1 : ℝ) ≤ ‖(1 : ℂ) + I‖ := by simpa using abs_re_le_norm ((1 : ℂ) + I)
    have ha := norm_sub_norm_le ((1 : ℂ) + I) (-(E - 1))
    rw [norm_neg, sub_neg_eq_add, show (1 : ℂ) + I + (E - 1) = E + I by ring] at ha
    linarith
  have hEn : ‖E‖ ≤ 3 / 2 := by
    have := norm_le_norm_add_norm_sub' E 1
    rw [norm_one] at this
    linarith
  have hz1 : stripMap w ≠ -1 := fun h => hw0 ((stripMap_eq_neg_one_iff hwre).1 h)
  have hne : E + I ≠ 0 := exp_pi_I_mul_add_I_ne_zero hwre.1 hwre.2
  -- the point of the half plane of the chart at `-1`
  set e := halfPlanePoint (I * stripMap w) with he
  have hform : e = (1 + E) / (1 - E) := by
    have h1 : 1 - stripMap w = (1 + I) * (E + 1) / (E + I) := by
      rw [stripMap, ← hE, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
      linear_combination (-1 : ℂ) * I_mul_I
    have h2 : 1 + stripMap w = (1 - I) * (E - 1) / (E + I) := by
      rw [stripMap, ← hE, eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]
      linear_combination I_mul_I
    have hI' : I * (1 + I) = -(1 - I) := by linear_combination I_mul_I
    have h1I : (1 : ℂ) - I ≠ 0 := fun h => by simpa using congrArg Complex.re h
    rw [he, halfPlanePoint, show (1 : ℂ) + I * (I * stripMap w) = 1 - stripMap w by
        linear_combination stripMap w * I_mul_I,
      show (1 : ℂ) - I * (I * stripMap w) = 1 + stripMap w by
        linear_combination -stripMap w * I_mul_I,
      h1, h2, mul_div_assoc', div_div_div_cancel_right₀ hne, ← mul_assoc, hI', neg_mul, neg_div,
      mul_div_mul_left _ _ h1I, ← div_neg, neg_sub, add_comm E 1]
  have hee : ‖e‖ = ‖1 + E‖ / ‖E - 1‖ := by rw [hform, norm_div, norm_sub_rev (1 : ℂ) E]
  have hpE : 0 < ‖E - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hE1)
  have he3 : 1 ≤ ‖e‖ := by rw [hee, le_div_iff₀ hpE]; linarith
  have hep : ‖p‖ * ‖e‖ ≤ 5 := by
    rw [hee, mul_div_assoc', div_le_iff₀ hpE]
    nlinarith [norm_nonneg p]
  have he0 : e ≠ 0 := norm_pos_iff.1 (by linarith)
  have hv : stripMap w ∉ triangleVertices := stripMap_notMem_vertices hwre hw0
  have hn : ‖I * stripMap w‖ ≤ 1 := by simpa using norm_stripMap_le hwre.1 hwre.2
  have hnI : I * stripMap w ≠ -I := fun h => hz1 (mul_left_cancel₀ I_ne_zero (by rw [h]; ring))
  have hI : I * stripMap w ≠ I := fun h => he0 (by
    rw [he, halfPlanePoint, h, I_mul_I]; simp)
  set q₀ := stripInv (I * stripMap w) with hq₀def
  have hqre : q₀.re ∈ Icc (0 : ℝ) 1 := re_stripInv_mem hn hnI hI
  have heq : discChart (-I) (q₀.re + q₀.im * I) = discChart 1 w := by
    rw [re_add_im, discChart, discChart, one_mul, hq₀def, stripMap_stripInv_of_ne hn hnI hI]
    linear_combination -stripMap w * I_mul_I
  have hexpq : cexp (π * I * q₀) = e := exp_pi_I_mul_stripInv he0
  refine ⟨(q₀.re, q₀.im), ⟨hqre, trivial⟩, heq, ?_, fun {g} hg => ?_⟩
  · have h : Real.exp (-(π * q₀.im)) = ‖e‖ := by rw [← hexpq, norm_exp]; simp
    have h' : Real.exp (π * q₀.im) = ‖e‖⁻¹ := by rw [← h, ← Real.exp_neg, neg_neg]
    rw [h', hee, inv_div, div_le_iff₀ (by linarith [h1E.1])]
    nlinarith [norm_nonneg p]
  · set c₁ := 2 * (π : ℂ) * I * E / (E + I) ^ 2
    set c₂ := -I * (2 * (π : ℂ) * I * cexp (π * I * q₀) / (cexp (π * I * q₀) + I) ^ 2)
    have hc₁ : HasDerivAt (discChart 1) c₁ w := by
      have := (hasDerivAt_stripMap hne).const_mul (1 : ℂ)
      rw [one_mul] at this
      exact this
    have hne₂ : cexp (π * I * q₀) + I ≠ 0 := exp_pi_I_mul_add_I_ne_zero hqre.1 hqre.2
    have hc₂ : HasDerivAt (discChart (-I)) c₂ ((q₀.re : ℂ) + q₀.im * I) := by
      rw [re_add_im]; exact (hasDerivAt_stripMap hne₂).const_mul (-I)
    have b₁ := (norm_fderivWithin_cornerForm norm_one hp
      (by rw [discChart, one_mul]; exact hv) hg hc₁).1
    have b₂ := (norm_fderivWithin_cornerForm (r := -I) (p := (q₀.re, q₀.im)) (g := g) (by simp)
      ⟨hqre, trivial⟩ (by rw [heq, discChart, one_mul]; exact hv) (by rw [heq]; exact hg) hc₂).2
    rw [heq] at b₂
    set G := ‖fderivWithin ℝ g (Metric.closedBall 0 1 \ triangleVertices) (discChart 1 w)‖
    set D₁ := ‖fderivWithin ℝ (cornerForm 1 g) (Icc (0 : ℝ) 1 ×ˢ univ) p‖
    set D₂ := ‖fderivWithin ℝ (cornerForm (-I) g) (Icc (0 : ℝ) 1 ×ˢ univ) (q₀.re, q₀.im)‖
    have hG : 0 ≤ G := norm_nonneg _
    have n₁ : ‖c₁‖ ≤ 12 * π := by
      simp only [c₁, norm_div, norm_mul, norm_pow, norm_I, mul_one, Complex.norm_ofNat, norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hEn Real.pi_pos.le,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hEi 2) Real.pi_pos.le]
    have n₂ : π ≤ 2 * ‖e‖ * ‖c₂‖ := by
      simp only [c₂, hexpq, norm_div, norm_mul, norm_pow, norm_neg, norm_I, one_mul, mul_one,
        Complex.norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have h2 : ‖e + I‖ ^ 2 ≤ (2 * ‖e‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) 2
        rw [norm_I]; linarith
      have hpos : 0 < ‖e + I‖ := norm_pos_iff.2 (hexpq ▸ hne₂)
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h2 Real.pi_pos.le]
    have e₁ : ‖p‖ * D₁ ≤ 2 * (12 * π) * (‖p‖ * G) := by
      nlinarith [mul_le_mul_of_nonneg_left b₁ (norm_nonneg p),
        mul_le_mul_of_nonneg_right n₁ (mul_nonneg (norm_nonneg p) hG)]
    have e₂ : π * (‖p‖ * G) ≤ 10 * D₂ := by
      have hD₂ : 0 ≤ D₂ := norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right n₂ (mul_nonneg (norm_nonneg p) hG),
        mul_le_mul_of_nonneg_left b₂ (mul_nonneg (norm_nonneg p) (norm_nonneg e)),
        mul_le_mul_of_nonneg_right hep hD₂]
    nlinarith

end FloerAnalysis
