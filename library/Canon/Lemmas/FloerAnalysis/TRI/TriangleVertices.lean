/-
The automorphism of the triangle that permutes its vertices cyclically.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerMap
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.GLUB.Neighbourhood

/-!
# The three vertices of the triangle

The automorphism of the closed disc that carries `i` to `-1`, `-1` to `-i` and `-i` to `i` reads
`ζ ↦ 1 / (1 - ζ)` on the half plane and has order three.  In the strip it is the coordinate at the
puncture.  Composed with the coordinates of the strip it gives at each vertex holomorphic
coordinates in which that vertex is the upper end.

## Main results

* `FloerAnalysis.vertexShift`: the automorphism, `FloerAnalysis.vertexShift_iterate_three`.
* `FloerAnalysis.vertexShift_stripPointIn`: in the strip it is the coordinate at the puncture.
* `FloerAnalysis.vertexPoint`, `FloerAnalysis.vertexReading`: the vertices and their coordinates.
* `FloerAnalysis.hasLimits_vertexReading`: the ends in these coordinates.
* `FloerAnalysis.exists_vertexReading_eq`: near another vertex the time is bounded above.
-/

open Complex Function Set Filter Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- The fractional linear map that carries `i`, `-1`, `-i` to `-1`, `-i`, `i`. -/
def vertexShiftFun (z : ℂ) : ℂ :=
  (I + (1 + 2 * I) * z) / (1 - 2 * I - I * z)

/-- Its denominator does not vanish on the closed disc. -/
theorem vertexShift_den_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 - 2 * I - I * z ≠ 0 := by
  intro h
  have h0 : z = -2 - I := by linear_combination I * h + (z + 2) * I_mul_I
  have h1 : normSq z ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg z) hz
  rw [h0] at h1
  norm_num [normSq_apply] at h1

/-- It carries the closed disc into itself. -/
theorem norm_vertexShiftFun_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖vertexShiftFun z‖ ≤ 1 := by
  rw [vertexShiftFun, norm_div, div_le_one (norm_pos_iff.2 (vertexShift_den_ne_zero hz))]
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  have h1 : normSq z ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg z) hz
  simp only [normSq_apply] at h1 ⊢
  simp
  nlinarith

/-- The automorphism of the closed disc that carries `i` to `-1`, `-1` to `-i` and `-i` to
`i`. -/
def vertexShift : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1) where
  toFun z := ⟨vertexShiftFun z, mem_closedBall_zero_iff.2
    (norm_vertexShiftFun_le (mem_closedBall_zero_iff.1 z.2))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun z => ?_) _
    exact vertexShift_den_ne_zero (mem_closedBall_zero_iff.1 z.2)

/-- The values of the automorphism. -/
theorem coe_vertexShift (z : Metric.closedBall (0 : ℂ) 1) :
    (vertexShift z : ℂ) = vertexShiftFun z := rfl

/-- It has order three. -/
theorem vertexShift_iterate_three (z : Metric.closedBall (0 : ℂ) 1) :
    vertexShift (vertexShift (vertexShift z)) = z := by
  have hz := mem_closedBall_zero_iff.1 z.2
  have h1 := vertexShift_den_ne_zero hz
  have h2 := vertexShift_den_ne_zero (norm_vertexShiftFun_le hz)
  have h3 := vertexShift_den_ne_zero (norm_vertexShiftFun_le (norm_vertexShiftFun_le hz))
  refine Subtype.ext ?_
  simp only [coe_vertexShift]
  generalize (z : ℂ) = w at h1 h2 h3 ⊢
  have e1 : vertexShiftFun w * (1 - 2 * I - I * w) = I + (1 + 2 * I) * w :=
    div_mul_cancel₀ _ h1
  have e2 : vertexShiftFun (vertexShiftFun w) * (1 - 2 * I - I * vertexShiftFun w) =
      I + (1 + 2 * I) * vertexShiftFun w := div_mul_cancel₀ _ h2
  rw [show vertexShiftFun (vertexShiftFun (vertexShiftFun w)) =
    (I + (1 + 2 * I) * vertexShiftFun (vertexShiftFun w)) /
      (1 - 2 * I - I * vertexShiftFun (vertexShiftFun w)) from rfl, div_eq_iff h3]
  refine mul_right_cancel₀ h2 (mul_right_cancel₀ h1 ?_)
  linear_combination (norm := ring_nf)
    (1 + 2 * I + I * w) * (1 - 2 * I - I * w) * e2 +
      ((1 + 2 * I) * (1 + 2 * I + I * w) - I * I + I * (1 - 2 * I) * w) * e1
  simp only [show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul]]
  ring

/-- The vertex that the coordinates of index `k` put at the upper end. -/
def vertexPoint (k : Fin 3) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨![I, -1, -I] k, by fin_cases k <;> simp⟩

/-- The automorphism carries each vertex to the next one. -/
theorem vertexShift_vertexPoint (k : Fin 3) :
    vertexShift (vertexPoint k) = vertexPoint (k + 1) := by
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ w, w * (1 - 2 * I - I * z) = I + (1 + 2 * I) * z →
      vertexShiftFun z = w := fun z hz w h =>
    (div_eq_iff (vertexShift_den_ne_zero hz)).2 h.symm
  refine Subtype.ext (hne _ (mem_closedBall_zero_iff.1 (vertexPoint k).2) _ ?_)
  fin_cases k <;> simp [vertexPoint] <;> ring_nf <;> simp [I_sq] <;> ring_nf

/-- Three turns are the identity on the closed disc. -/
theorem vertexShiftFun_iterate_three {z : ℂ} (hz : ‖z‖ ≤ 1) :
    vertexShiftFun (vertexShiftFun (vertexShiftFun z)) = z :=
  congrArg Subtype.val (vertexShift_iterate_three ⟨z, mem_closedBall_zero_iff.2 hz⟩)

/-- The images of the three vertices. -/
theorem vertexShiftFun_vertices :
    vertexShiftFun I = -1 ∧ vertexShiftFun (-1) = -I ∧ vertexShiftFun (-I) = I := by
  have h : ∀ k : Fin 3, vertexShiftFun (vertexPoint k : ℂ) = (vertexPoint (k + 1) : ℂ) :=
    fun k => congrArg Subtype.val (vertexShift_vertexPoint k)
  exact ⟨by simpa [vertexPoint] using h 0, by simpa [vertexPoint] using h 1,
    by simpa [vertexPoint] using h 2⟩

/-- The iterate of index `k` of the automorphism carries the upper end to its vertex. -/
theorem iterate_vertexShift_top (k : Fin 3) :
    vertexShift^[k.val] (vertexPoint 0) = vertexPoint k := by
  fin_cases k <;> simp [vertexShift_vertexPoint]

/-- The exponential of the coordinate at the puncture. -/
theorem exp_pi_I_mul_cornerMap {w : ℂ} (h : cornerExp 0 w ≠ 1) :
    cexp (π * I * cornerMap 0 w) = 1 / (1 - cexp (π * I * w)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [cornerMap, show (π : ℂ) * I * (1 + I / π * log (cornerExp 0 w - 1)) =
    π * I + -log (cornerExp 0 w - 1) by
      field_simp
      linear_combination log (cornerExp 0 w - 1) * I_sq, Complex.exp_add, exp_pi_mul_I,
    Complex.exp_neg, exp_log (sub_ne_zero.2 h),
    show cornerExp 0 w = cexp (π * I * w) by simp [cornerExp], neg_one_mul, one_div, ← inv_neg,
    neg_sub]

/-- **In the strip the automorphism is the coordinate at the puncture.** -/
theorem vertexShift_stripPointIn {s : Icc (0 : ℝ) 1} {t : ℝ} (h : ¬((s : ℝ) = 0 ∧ t = 0)) :
    (vertexShift (GLUB.stripPointIn s t) : ℂ) =
      stripMap (cornerMap 0 ((s : ℝ) + t * I)) := by
  set w : ℂ := (s : ℝ) + t * I with hw
  have hre : w.re ∈ Icc (0 : ℝ) 1 := by simp [hw]
  have hsp : (GLUB.stripPointIn s t : ℂ) = stripMap w := rfl
  have hE := exp_pi_I_mul_add_I_ne_zero hre.1 hre.2
  have hexp : cornerExp 0 w = cexp (π * I * w) := by simp [cornerExp]
  have hne : cornerExp 0 w - 1 ≠ 0 := fun h0 => by
    have h1 := congrArg (fun q : ℂ => ‖q‖) (sub_eq_zero.1 h0)
    simp only [cornerExp_eq, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, Real.exp_eq_one_iff] at h1
    have ht : t = 0 := by simpa [hw, Real.pi_ne_zero] using h1
    have h2 := sub_eq_zero.1 h0
    rw [cornerExp_eq] at h2
    have hc : Real.cos (π * (s : ℝ)) = 1 := by
      simpa [hw, ht, Complex.exp_re] using congrArg Complex.re h2
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [s.2.1, Real.pi_pos])
      (by nlinarith [s.2.2, Real.pi_pos])] at hc
    exact h ⟨(mul_eq_zero.1 hc).resolve_left Real.pi_ne_zero, ht⟩
  have hκ := exp_pi_I_mul_cornerMap (w := w) (sub_ne_zero.1 hne)
  have hd : 1 - cexp (π * I * w) ≠ 0 := fun h0 => hne (by rw [hexp]; linear_combination -h0)
  have hκre := re_cornerMap_mem (c := (0 : ℝ)) hre
  have hE' := exp_pi_I_mul_add_I_ne_zero hκre.1 hκre.2
  rw [hκ] at hE'
  have hzd := vertexShift_den_ne_zero (norm_stripMap_le hre.1 hre.2)
  have hz : stripMap w * (cexp (π * I * w) + I) = -I * (cexp (π * I * w) - I) :=
    div_mul_cancel₀ _ hE
  rw [coe_vertexShift, hsp]
  generalize stripMap w = z at hzd hz
  rw [stripMap, hκ, vertexShiftFun]
  generalize cexp (π * I * w) = E at hE hE' hz hd
  have hF : 1 / (1 - E) * (1 - E) = 1 := div_mul_cancel₀ _ hd
  generalize 1 / (1 - E) = F at hE' hF
  have hG : 1 + I - I * E ≠ 0 := fun h0 => mul_ne_zero hE' hd (by linear_combination hF + h0)
  calc (I + (1 + 2 * I) * z) / (1 - 2 * I - I * z) = (E - 1 - I) / (1 + I - I * E) := by
        rw [div_eq_div_iff hzd hG]
        refine mul_right_cancel₀ hE ?_
        linear_combination (norm := ring_nf)
          ((1 + 2 * I) * (1 + I - I * E) + I * (E - 1 - I)) * hz
        simp only [show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul], I_sq, I_pow_four]
        ring
    _ = -I * (F - I) / (F + I) := by
        rw [div_eq_div_iff hG hE']
        refine mul_right_cancel₀ hd ?_
        linear_combination (norm := ring_nf) -((-I) * (1 + I - I * E) - (E - 1 - I)) * hF
        simp only [show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul], I_sq]
        ring

/-- The coordinates of the disc that put the vertex of index `k` at the upper end. -/
def vertexReading (k : Fin 3) (s : Icc (0 : ℝ) 1) (t : ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  vertexShift^[k.val] (GLUB.stripPointIn s t)

/-- They are continuous. -/
theorem continuous_vertexReading (k : Fin 3) :
    Continuous fun p : Icc (0 : ℝ) 1 × ℝ => vertexReading k p.1 p.2 :=
  (vertexShift.continuous.iterate _).comp GLUB.continuous_stripPointIn

/-- **The ends in these coordinates.** -/
theorem hasLimits_vertexReading {X : Type*} [MetricSpace X]
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (k : Fin 3) :
    GLUB.HasLimits (fun s t => u (vertexReading k s t)) (u (vertexPoint (k - 1)))
      (u (vertexPoint k)) := by
  set g : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1) :=
    ⟨vertexShift^[k.val], vertexShift.continuous.iterate _⟩ with hg
  have htop : g StripPath.topPoint = vertexPoint k := by
    rw [show StripPath.topPoint = vertexPoint 0 from Subtype.ext (by
      simp [StripPath.topPoint, vertexPoint])]
    exact iterate_vertexShift_top k
  have hbot : g StripPath.bottomPoint = vertexPoint (k - 1) := by
    rw [show StripPath.bottomPoint = vertexPoint 2 from Subtype.ext (by
      simp [StripPath.bottomPoint, vertexPoint])]
    fin_cases k <;> simp [hg, vertexShift_vertexPoint]
    rfl
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨R, hR⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1
      (StripPath.tendsto_stripArc_atBot (u.comp g)) ε hε)
    refine ⟨R, fun s t ht => ?_⟩
    rw [← hbot]
    exact (ContinuousMap.dist_apply_le_dist s).trans_lt (hR t ht)
  · obtain ⟨R, hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1
      (StripPath.tendsto_stripArc_atTop (u.comp g)) ε hε)
    refine ⟨R, fun s t ht => ?_⟩
    rw [← htop]
    exact (ContinuousMap.dist_apply_le_dist s).trans_lt (hR t ht)

/-- High in the strip the coordinate at the puncture, and its coordinate again, are low. -/
theorem im_cornerMap_le {w : ℂ} (ht : 1 ≤ w.im) :
    cornerExp 0 w ≠ 1 ∧ (cornerMap 0 w).im ≤ 1 ∧
      cornerExp 0 (cornerMap 0 w) ≠ 1 ∧ (cornerMap 0 (cornerMap 0 w)).im ≤ 1 := by
  have hπ := Real.two_le_pi
  set E := cornerExp 0 w with hEdef
  have hE : ‖E‖ ≤ 1 / 2 := by
    rw [hEdef, cornerExp_eq, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le two_pos ?_
    have h2 : (2 : ℝ) ≤ π * (w.im - 0) := by rw [sub_zero]; nlinarith
    linarith [Real.add_one_le_exp (π * (w.im - 0))]
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hE1 : E ≠ 1 := fun h => by rw [h, norm_one] at hE; norm_num at hE
  have hne : E - 1 ≠ 0 := sub_ne_zero.2 hE1
  have hlog : ∀ q : ℂ, q ≠ 0 → ‖q‖ ≤ 2 → Real.log ‖q‖ / π ≤ 1 := fun q hq hq2 => by
    rw [div_le_one Real.pi_pos]
    linarith [Real.log_le_sub_one_of_pos (norm_pos_iff.2 hq)]
  have hκ : cornerExp 0 (cornerMap 0 w) = 1 / (1 - E) := by
    simpa [hEdef, cornerExp] using exp_pi_I_mul_cornerMap hE1
  have h1E : (1 : ℂ) - E ≠ 0 := sub_ne_zero.2 (Ne.symm hE1)
  have h2 : cornerExp 0 (cornerMap 0 w) - 1 = E / (1 - E) := by
    rw [hκ, eq_div_iff h1E, sub_mul, div_mul_cancel₀ _ h1E]
    ring
  refine ⟨hE1, ?_, fun h => ?_, ?_⟩
  · rw [im_cornerMap]
    refine hlog _ hne ((norm_sub_le _ _).trans ?_)
    rw [norm_one]
    linarith
  · rw [h, sub_self, eq_comm, div_eq_zero_iff] at h2
    exact h2.elim hE0 h1E
  · rw [im_cornerMap]
    have h1 : (1 / 2 : ℝ) ≤ ‖1 - E‖ := by
      have := norm_sub_norm_le (1 : ℂ) E
      rw [norm_one] at this
      linarith
    refine hlog _ (sub_ne_zero.2 fun h => ?_) ?_
    · rw [h, sub_self, eq_comm, div_eq_zero_iff] at h2
      exact h2.elim hE0 h1E
    · rw [h2, norm_div, div_le_iff₀ (by linarith)]
      linarith

/-- **Near another vertex the time is bounded above.** -/
theorem exists_vertexReading_eq {j k : Fin 3} (hjk : j ≠ k) (s : Icc (0 : ℝ) 1) {t : ℝ}
    (ht : 1 ≤ t) : ∃ s' t', t' ≤ 1 ∧ vertexReading k s' t' = vertexReading j s t := by
  set w : ℂ := (s : ℝ) + t * I with hw
  have hre : w.re ∈ Icc (0 : ℝ) 1 := by simp [hw]
  obtain ⟨hE, him, hE', him'⟩ := im_cornerMap_le (w := w) (by simp [hw, ht])
  set w₁ := cornerMap 0 w
  set w₂ := cornerMap 0 w₁
  have hre₁ : w₁.re ∈ Icc (0 : ℝ) 1 := re_cornerMap_mem hre
  have hre₂ : w₂.re ∈ Icc (0 : ℝ) 1 := re_cornerMap_mem hre₁
  have hpt : ∀ (q : ℂ) (hq : q.re ∈ Icc (0 : ℝ) 1),
      (GLUB.stripPointIn ⟨q.re, hq⟩ q.im : ℂ) = stripMap q := fun q hq => by
    show stripMap ((q.re : ℂ) + q.im * I) = _
    rw [re_add_im]
  have hone : vertexShift (GLUB.stripPointIn s t) = GLUB.stripPointIn ⟨w₁.re, hre₁⟩ w₁.im := by
    refine Subtype.ext ?_
    rw [hpt _ hre₁, vertexShift_stripPointIn fun h => hE ?_]
    rw [cornerExp]
    simp [hw, h.1, h.2]
  have htwo : vertexShift (GLUB.stripPointIn ⟨w₁.re, hre₁⟩ w₁.im) =
      GLUB.stripPointIn ⟨w₂.re, hre₂⟩ w₂.im := by
    refine Subtype.ext ?_
    rw [hpt _ hre₂, vertexShift_stripPointIn fun h => hE' ?_, re_add_im]
    rw [show w₁ = 0 from Complex.ext h.1 h.2, cornerExp]
    simp
  have hm : (k.val + (j - k).val) % 3 = j.val := by clear hjk; revert j k; decide
  have hn : (j - k).val = 1 ∨ (j - k).val = 2 := by revert hm; revert j k; decide
  obtain ⟨s', t', ht', he⟩ : ∃ s' t', t' ≤ 1 ∧
      GLUB.stripPointIn s' t' = vertexShift^[(j - k).val] (GLUB.stripPointIn s t) := by
    rcases hn with hn | hn <;> rw [hn]
    · exact ⟨_, _, him, hone.symm⟩
    · exact ⟨_, _, him', ((congrArg vertexShift hone).trans htwo).symm⟩
  refine ⟨s', t', ht', ?_⟩
  have hper : IsPeriodicPt vertexShift 3 (GLUB.stripPointIn s t) := vertexShift_iterate_three _
  rw [vertexReading, vertexReading, he, ← iterate_add_apply, ← hper.iterate_mod_apply, hm]

end FloerAnalysis
