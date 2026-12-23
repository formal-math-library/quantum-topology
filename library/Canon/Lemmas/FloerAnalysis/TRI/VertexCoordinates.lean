/-
The coordinates that put a vertex on top and the ends of the turned strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerNeck
import Canon.Lemmas.FloerAnalysis.TRI.PunctureCoordinate
import Canon.Lemmas.FloerAnalysis.TRI.TriangleVertices

/-!
# Vertices on top

The ends at `-i` and at `-1` are read in the strip turned downwards, while the coordinates of
`TriangleVertices` put each vertex on top.  Deep in the end the two differ by the reflection
`s ↦ 1 - s` of the arcs and a translation in time, up to an error that tends to zero uniformly.
At `i` they are equal.

## Main results

* `FloerAnalysis.endPoint_symm`: the strip turned by a half turn.
* `FloerAnalysis.exists_reflectedCoordinate`: a reflected coordinate from its exponential.
* `FloerAnalysis.exists_vertexCoordinate_bottom`, `FloerAnalysis.exists_vertexCoordinate_side`,
  `FloerAnalysis.vertexReading_zero`: the three vertices.
* `FloerAnalysis.exists_nhds_vertexReading_notMem`: bounded times avoid the vertex.
-/

open Complex Set Filter Topology Function
open HeegaardFloer (stripMap)
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- The point of the disc with a given value of the exponential of its strip coordinate. -/
theorem coe_endPoint (r : Circle) (σ : ℝ) (s : Icc (0 : ℝ) 1) (t : ℝ) :
    (endPoint r σ (s, t) : ℂ) =
      r * (-I * (cexp (π * I * ((s : ℝ) + (σ * t : ℝ) * I)) - I) /
        (cexp (π * I * ((s : ℝ) + (σ * t : ℝ) * I)) + I)) :=
  rfl

/-- A coordinate of the strip turned downwards read upwards: the disc is turned by a half turn. -/
theorem endPoint_symm (s : Icc (0 : ℝ) 1) (t : ℝ) :
    (endPoint 1 (-1) (unitInterval.symm s, t) : ℂ) = -(GLUB.stripPointIn s t : ℂ) := by
  set w : ℂ := (s : ℝ) + t * I with hw
  have hre : w.re ∈ Icc (0 : ℝ) 1 := by simp [hw]
  have he : cexp (π * I * ((unitInterval.symm s : ℝ) + (-1 * t : ℝ) * I)) =
      -(cexp (π * I * w))⁻¹ := by
    rw [← Complex.exp_neg, show (π : ℂ) * I * ((unitInterval.symm s : ℝ) + (-1 * t : ℝ) * I) =
      π * I + -(π * I * w) by simp [hw]; ring, Complex.exp_add, exp_pi_mul_I, neg_one_mul]
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hre.1 hre.2
  have hE' := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
    (w := ((unitInterval.symm s : ℝ) : ℂ) + (-1 * t : ℝ) * I)
    (by simpa using (unitInterval.symm s).2.1) (by simpa using (unitInterval.symm s).2.2)
  rw [he] at hE'
  rw [coe_endPoint, show (GLUB.stripPointIn s t : ℂ) = stripMap w from rfl, he, stripMap,
    Circle.coe_one, one_mul]
  have hE0 : cexp (π * I * w) ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (π * I * w) = E at hE hE' hE0
  rw [← neg_div, div_eq_div_iff hE' hE]
  field_simp
  linear_combination (2 * E) * I_mul_I

/-- The reflected coordinate: deep in the strip there is a coordinate, the reflection in the arcs
and a translation up to an error tending to zero, whose exponential downwards is `1 - ν / E` for
the exponential `E` upwards. -/
theorem exists_reflectedCoordinate {ν : ℝ} (hν : 0 < ν) :
    ∃ (η : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (T₀ : ℝ),
      (∀ ε > 0, ∃ T, ∀ s t, T ≤ t → dist (η (s, t)).1 (unitInterval.symm s) ≤ ε ∧
        |(η (s, t)).2 - (t + Real.log ν / π)| ≤ ε) ∧
      ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), T₀ ≤ t →
        cexp (π * I * (((η (s, t)).1 : ℝ) + (-1 * (η (s, t)).2 : ℝ) * I)) =
          1 - (ν : ℂ) / cexp (π * I * ((s : ℝ) + t * I)) := by
  set δ : ℂ → ℂ := fun x => Complex.log (1 - x / ν) / (π * I) with hδ
  have hδc : ContinuousAt δ 0 :=
    ContinuousAt.div_const (ContinuousAt.clog (by fun_prop) (by simp [slitPlane])) _
  have hπI : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  set E : Icc (0 : ℝ) 1 × ℝ → ℂ := fun p => cexp (π * I * ((p.1 : ℝ) + p.2 * I)) with hE
  have hEn : ∀ p, ‖E p‖ = Real.exp (-(π * p.2)) := fun p => by
    rw [hE, norm_exp]
    simp
  set ω : Icc (0 : ℝ) 1 × ℝ → ℂ := fun p =>
    1 - ((p.1 : ℝ) + p.2 * I) - (Real.log ν / π : ℝ) * I + δ (E p) with hω
  have hsmall : ∀ ε > 0, ∃ T, ∀ p : Icc (0 : ℝ) 1 × ℝ, T ≤ p.2 →
      ‖δ (E p)‖ ≤ ε ∧ ‖E p‖ < ν := by
    intro ε hε
    obtain ⟨r, hr, hrε⟩ := Metric.continuousAt_iff.1 hδc ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop Real.pi_pos)).eventually
          (eventually_lt_nhds (lt_min hr hν)))
    refine ⟨T, fun p hp => ?_⟩
    have hlt : ‖E p‖ < min r ν := by
      rw [hEn]
      exact hT p.2 hp
    refine ⟨?_, hlt.trans_le (min_le_right _ _)⟩
    have h := (hrε (by rw [dist_zero_right]; exact hlt.trans_le (min_le_left _ _))).le
    rwa [show δ 0 = 0 by simp [hδ], dist_zero_right] at h
  have hdrift : (ω = fun p =>
      (((1 - (p.1 : ℝ)) + (δ (E p)).re : ℝ) : ℂ) +
        ((-p.2 - Real.log ν / π + (δ (E p)).im : ℝ) : ℂ) * I) := funext fun p => by
    apply Complex.ext <;> simp [hω]
  obtain ⟨T₁, hT₁⟩ := hsmall (1 / 2) (by norm_num)
  have hexp : ∀ p : Icc (0 : ℝ) 1 × ℝ, T₁ ≤ p.2 →
      cexp (π * I * ω p) = 1 - (ν : ℂ) / E p ∧ (ω p).re ∈ Icc (0 : ℝ) 1 := fun p hp => by
    obtain ⟨h1, h2⟩ := hT₁ p hp
    have hne : 1 - E p / ν ≠ 0 := by
      refine sub_ne_zero.2 fun h => ?_
      have h' := congrArg (fun q : ℂ => ‖q‖) h
      simp only [norm_one, norm_div, norm_real, Real.norm_of_nonneg hν.le] at h'
      rw [eq_div_iff hν.ne', one_mul] at h'
      exact h2.ne h'.symm
    have hE0 : E p ≠ 0 := Complex.exp_ne_zero _
    have e : cexp (π * I * ω p) = 1 - (ν : ℂ) / E p := by
      have hsplit : (π : ℂ) * I * ω p = (π * I + -(π * I * ((p.1 : ℝ) + p.2 * I))) +
          ((Real.log ν : ℝ) : ℂ) + Complex.log (1 - E p / ν) := by
        rw [hω]
        simp only [hδ]
        push_cast
        field_simp
        linear_combination (-(Real.log ν : ℂ)) * I_mul_I
      rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_add, exp_pi_mul_I,
        Complex.exp_neg, exp_log hne, ← ofReal_exp, Real.exp_log hν]
      change -1 * (E p)⁻¹ * ν * (1 - E p / ν) = _
      have hνc : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
      field_simp
      ring
    refine ⟨e, re_mem_of_im_exp_nonneg ?_ ?_ ?_⟩
    · have him : 0 ≤ (E p).im := im_exp_pi_I_mul_nonneg (by simp)
      rw [e, sub_im, one_im, div_im]
      simp only [ofReal_im, ofReal_re, zero_mul, zero_div, zero_sub, neg_neg]
      exact div_nonneg (mul_nonneg hν.le him) (normSq_nonneg _)
    all_goals
      have hre := (abs_re_le_norm _).trans h1
      rw [hdrift]
      simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero]
      linarith [(abs_le.1 hre).1, (abs_le.1 hre).2, p.1.2.1, p.1.2.2]
  refine ⟨fun p => (projIcc 0 1 zero_le_one (ω p).re, -(ω p).im), T₁, fun ε hε => ?_,
    fun s t ht => ?_⟩
  · obtain ⟨T, hT⟩ := hsmall ε hε
    refine ⟨max T T₁, fun s t ht => ?_⟩
    obtain ⟨h1, -⟩ := hT (s, t) ((le_max_left _ _).trans ht)
    obtain ⟨-, hre⟩ := hexp (s, t) ((le_max_right _ _).trans ht)
    dsimp only
    constructor
    · rw [Subtype.dist_eq, projIcc_of_mem zero_le_one hre, Real.dist_eq]
      change |(ω (s, t)).re - (unitInterval.symm s : ℝ)| ≤ ε
      rw [hdrift]
      refine le_trans (le_of_eq ?_) ((abs_re_le_norm _).trans h1)
      simp
    · refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans h1)
      rw [hdrift, ← abs_neg]
      congr 1
      simp
      ring
  · obtain ⟨he, hre⟩ := hexp (s, t) ht
    refine Eq.trans ?_ he
    dsimp only
    congr 1
    rw [projIcc_of_mem zero_le_one hre]
    apply Complex.ext <;> simp

/-- **The vertex `i`**: its end is the strip. -/
theorem vertexReading_zero (s : Icc (0 : ℝ) 1) (t : ℝ) :
    vertexReading 0 s t = endPoint 1 1 (s, t) := by
  refine Subtype.ext ?_
  rw [coe_endPoint]
  simp [vertexReading, GLUB.stripPointIn, StripPath.coe_stripPoint, stripMap, StripPath.stripPair]

/-- The automorphism in the exponential of the strip coordinate. -/
theorem vertexShiftFun_exp {E : ℂ} (hE : E + I ≠ 0) (h1 : 1 - E ≠ 0)
    (hz : ‖-I * (E - I) / (E + I)‖ ≤ 1) :
    vertexShiftFun (-I * (E - I) / (E + I)) =
      -I * (1 / (1 - E) - I) / (1 / (1 - E) + I) := by
  have hzd := vertexShift_den_ne_zero hz
  have hd : -I * (E - I) / (E + I) * (E + I) = -I * (E - I) := div_mul_cancel₀ _ hE
  generalize -I * (E - I) / (E + I) = z at hzd hd
  have hF : (1 : ℂ) / (1 - E) * (1 - E) = 1 := div_mul_cancel₀ _ h1
  generalize (1 : ℂ) / (1 - E) = F at hF
  have hFI : F + I ≠ 0 := fun h => by
    have e : F = -I := eq_neg_of_add_eq_zero_left h
    rw [e] at hF
    have : E = 1 - I := by linear_combination (-I) * hF + (E - 1) * I_mul_I
    subst this
    have hz' : z = -I * (1 - I - I) := by linear_combination hd
    rw [hz'] at hzd
    apply hzd
    linear_combination (1 - 2 * I) * I_mul_I
  rw [vertexShiftFun, div_eq_div_iff hzd hFI]
  refine mul_right_cancel₀ hE (mul_right_cancel₀ h1 ?_)
  linear_combination (norm := ring_nf)
    ((1 + 2 * I) * (1 + I - I * E) + I * (E - 1 - I)) * hd +
      ((I + (1 + 2 * I) * z) + I * (1 - 2 * I - I * z)) * (E + I) * hF
  simp only [show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul], I_sq, I_pow_four]
  ring

/-- Deep in the strip the exponential is small. -/
theorem exp_small {s : Icc (0 : ℝ) 1} {t : ℝ} (ht : 1 ≤ t) :
    ‖cexp (π * I * ((s : ℝ) + t * I))‖ < 1 / 2 ∧
      cexp (π * I * ((s : ℝ) + t * I)) + I ≠ 0 ∧
      (1 : ℂ) - cexp (π * I * ((s : ℝ) + t * I)) ≠ 0 ∧
      1 / (1 - cexp (π * I * ((s : ℝ) + t * I))) + I ≠ 0 ∧
      ‖(GLUB.stripPointIn s t : ℂ)‖ ≤ 1 := by
  set E := cexp (π * I * ((s : ℝ) + t * I)) with hE
  have hn : ‖E‖ < 1 / 2 := by
    rw [hE, norm_exp, one_div, ← Real.exp_log two_pos, ← Real.exp_neg, Real.exp_lt_exp]
    have := Real.log_two_lt_d9
    simp
    nlinarith [Real.pi_gt_three]
  have h1 : (1 : ℂ) - E ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hn
    norm_num at hn
  refine ⟨hn, fun h => by
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_I] at hn
      norm_num at hn,
    h1, fun h => ?_, mem_closedBall_zero_iff.1 (GLUB.stripPointIn s t).2⟩
  rw [div_add' _ _ _ h1, div_eq_zero_iff] at h
  have e : E = 1 - I := by
    linear_combination I * (h.resolve_right h1) + (E - 1) * I_mul_I
  rw [e] at hn
  have : (1 : ℝ) ≤ ‖(1 : ℂ) - I‖ := by simpa using Complex.abs_re_le_norm ((1 : ℂ) - I)
  linarith

/-- **The vertex `-1`**: deep in its end the strip turned by `-i` and the coordinate on top. -/
theorem exists_vertexCoordinate_side :
    ∃ (η : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (T₀ : ℝ),
      (∀ ε > 0, ∃ T, ∀ s t, T ≤ t → dist (η (s, t)).1 (unitInterval.symm s) ≤ ε ∧
        |(η (s, t)).2 - (t + Real.log 2 / π)| ≤ ε) ∧
      ∀ s t, T₀ ≤ t → vertexReading 1 s t = endPoint circleNegI (-1) (η (s, t)) := by
  obtain ⟨η, T₀, hη, he⟩ := exists_reflectedCoordinate two_pos
  refine ⟨η, max T₀ 1, hη, fun s t ht => Subtype.ext ?_⟩
  obtain ⟨hn, hEI, h1, hF, hz⟩ := exp_small (s := s) ((le_max_right _ _).trans ht)
  have he' := he s t ((le_max_left _ _).trans ht)
  set p := η (s, t)
  have hp := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
    (w := ((p.1 : ℝ) : ℂ) + (-1 * p.2 : ℝ) * I) (by simpa using p.1.2.1) (by simpa using p.1.2.2)
  change vertexShiftFun (stripMap ((s : ℝ) + t * I)) = (endPoint circleNegI (-1) (p.1, p.2) : ℂ)
  rw [coe_endPoint]
  have hv := vertexShiftFun_exp hEI h1 hz
  rw [stripMap, hv, he', circleNegI]
  push_cast at he' hp ⊢
  rw [he'] at hp
  have hE0 : cexp (π * I * ((s : ℝ) + t * I)) ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (π * I * ((s : ℝ) + t * I)) = E at hEI h1 hF hp hE0
  rw [← mul_div_assoc, div_eq_div_iff hF hp]
  field_simp
  ring_nf
  simp only [show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul], I_sq]
  ring

/-- **The vertex `-i`**: deep in its end the strip turned downwards and the coordinate on top. -/
theorem exists_vertexCoordinate_bottom :
    ∃ (η : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (T₀ : ℝ),
      (∀ ε > 0, ∃ T, ∀ s t, T ≤ t → dist (η (s, t)).1 (unitInterval.symm s) ≤ ε ∧
        |(η (s, t)).2 - (t + 0)| ≤ ε) ∧
      ∀ s t, T₀ ≤ t → vertexReading 2 s t = endPoint 1 (-1) (η (s, t)) := by
  obtain ⟨η, T₀, hη, he⟩ := exists_reflectedCoordinate one_pos
  simp only [Real.log_one, zero_div] at hη
  refine ⟨η, max T₀ 1, hη, fun s t ht => Subtype.ext ?_⟩
  obtain ⟨hn, hEI, h1, hF, hz⟩ := exp_small (s := s) ((le_max_right _ _).trans ht)
  have he' := he s t ((le_max_left _ _).trans ht)
  set p := η (s, t)
  have hp := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
    (w := ((p.1 : ℝ) : ℂ) + (-1 * p.2 : ℝ) * I) (by simpa using p.1.2.1) (by simpa using p.1.2.2)
  change vertexShiftFun (vertexShiftFun (stripMap ((s : ℝ) + t * I))) =
    (endPoint 1 (-1) (p.1, p.2) : ℂ)
  rw [coe_endPoint]
  have hv := vertexShiftFun_exp hEI h1 hz
  have hz' := norm_vertexShiftFun_le hz
  change ‖vertexShiftFun (stripMap ((s : ℝ) + t * I))‖ ≤ 1 at hz'
  rw [stripMap, hv] at hz'
  rw [stripMap, hv]
  push_cast at he' hp ⊢
  rw [he'] at hp ⊢
  have hE0 : cexp (π * I * ((s : ℝ) + t * I)) ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (π * I * ((s : ℝ) + t * I)) = E at hEI h1 hF hp hE0 hz'
  have hF1 : 1 - 1 / (1 - E) ≠ 0 := fun h => hE0 (by
    rw [sub_eq_zero, eq_div_iff h1] at h
    linear_combination -h)
  rw [vertexShiftFun_exp hF hF1 hz', show (1 : ℂ) / (1 - 1 / (1 - E)) = 1 - 1 / E by
    rw [show (1 : ℂ) - 1 / (1 - E) = -E / (1 - E) by
      rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
      ring, one_div_div]
    field_simp
    ring]
  simp

/-- **Bounded times avoid the vertex.** -/
theorem exists_nhds_vertexReading_notMem (k : Fin 3) (T : ℝ) :
    ∃ W ∈ 𝓝 (vertexPoint k), ∀ s t, t ≤ T → vertexReading k s t ∉ W := by
  set g := vertexShift^[2 * k.val] with hg
  have hgk : ∀ z, g (vertexShift^[k.val] z) = z := fun z => by
    rw [hg, ← iterate_add_apply, show 2 * k.val + k.val = 3 * k.val by ring]
    exact (IsPeriodicPt.mul_const (show IsPeriodicPt vertexShift 3 z from
      vertexShift_iterate_three z) k.val)
  refine ⟨(fun z => discHeight (g z : ℂ)) ⁻¹' Ioi (Real.tanh (π * T)),
    ((continuous_discHeight.comp continuous_subtype_val).comp
      (vertexShift.continuous.iterate _)).continuousAt.preimage_mem_nhds (Ioi_mem_nhds ?_),
    fun s t ht h => ?_⟩
  · rw [← iterate_vertexShift_top k]
    simp only [comp_apply]
    rw [← hg, hgk]
    simp [vertexPoint, discHeight_I, Real.tanh_lt_one]
  · simp only [mem_preimage, mem_Ioi, vertexReading, hgk] at h
    rw [show (GLUB.stripPointIn s t : ℂ) = stripMap ((s : ℝ) + t * I) from rfl,
      discHeight_stripMap (by simp)] at h
    simp at h
    exact h.not_ge (tanh_pi_mul_le ht)

end FloerAnalysis
