/-
The map of the closed quadrant to the closed disc.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.LINK.FreeNearPairs
import Canon.Lemmas.FloerAnalysis.LINK.FreeShape
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The quadrant as a disc

`FloerAnalysis.Link.quadrantDisc` carries the closed quadrant into the closed disc and the open
quadrant holomorphically and bijectively, with non-vanishing derivative, onto the open disc.  After
the exponential it is the map of the strip, so a disc read on the quadrant is the disc at the time
of the point; its values on the axes are on the two tori, at the origin and at infinity the ends.

## Main results

* `FloerAnalysis.Link.mapsTo_quadrantDisc`, `FloerAnalysis.Link.bijOn_quadrantDisc`: the images.
* `FloerAnalysis.Link.analyticAt_quadrantDisc`: holomorphy and the derivative.
* `FloerAnalysis.Link.quadrantDisc_quadrantTime`: it is the map of the strip at the time.
* `FloerAnalysis.Link.stripTime_mul`: rays go to lines of the strip.
* `FloerAnalysis.Link.tendsto_quadrantDisc_cocompact`: infinity goes to `i`.
* `FloerAnalysis.Link.diskExtension_quadrantDisc_mem`: the edges of a disc.
-/

open Set Metric Complex Topology Filter HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis.Link

/-- The difference of the squared norms of denominator and numerator. -/
theorem normSq_quadrant (z : ℂ) :
    normSq (1 - I * z ^ 2) - normSq (1 + I * z ^ 2) = 8 * (z.re * z.im) := by
  simp [normSq_apply, pow_two]
  ring

/-- The denominator does not vanish on the closed quadrant. -/
theorem one_sub_I_mul_sq_ne_zero {z : ℂ} (hz : z ∈ closedQuadrant) : 1 - I * z ^ 2 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp [pow_two] at h1
  nlinarith [mul_nonneg hz.1 hz.2]

/-- The squared norm of the map. -/
theorem normSq_quadrantDisc (z : ℂ) :
    normSq (quadrantDisc z) = normSq (1 + I * z ^ 2) / normSq (1 - I * z ^ 2) := by
  simp [quadrantDisc]

/-- The closed quadrant goes into the closed disc. -/
theorem mapsTo_quadrantDisc : MapsTo quadrantDisc closedQuadrant (closedBall 0 1) := fun z hz => by
  have hd := normSq_pos.2 (one_sub_I_mul_sq_ne_zero hz)
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← normSq_eq_norm_sq,
    normSq_quadrantDisc, div_le_one hd]
  nlinarith [normSq_quadrant z, mul_nonneg hz.1 hz.2]

/-- Only the open quadrant goes into the open disc. -/
theorem quadrantDisc_mem_ball_iff {z : ℂ} (hz : z ∈ closedQuadrant) :
    quadrantDisc z ∈ ball (0 : ℂ) 1 ↔ z ∈ quadrant := by
  have hd := normSq_pos.2 (one_sub_I_mul_sq_ne_zero hz)
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), ← normSq_eq_norm_sq,
    normSq_quadrantDisc, div_lt_one hd]
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne hz.1 fun h0 => ?_, lt_of_le_of_ne hz.2 fun h0 => ?_⟩ <;>
      nlinarith [normSq_quadrant z, congrArg (· * z.im) h0, congrArg (z.re * ·) h0]
  · intro h
    nlinarith [normSq_quadrant z, mul_pos h.1 h.2]

/-- **The open quadrant goes bijectively onto the open disc.** -/
theorem bijOn_quadrantDisc : BijOn quadrantDisc quadrant (ball 0 1) := by
  have hcl : quadrant ⊆ closedQuadrant := fun z hz => ⟨hz.1.le, hz.2.le⟩
  refine ⟨fun z hz => (quadrantDisc_mem_ball_iff (hcl hz)).2 hz, fun z hz w hw h => ?_,
    fun w hw => ?_⟩
  · have h1 := one_sub_I_mul_sq_ne_zero (hcl hz)
    have h2 := one_sub_I_mul_sq_ne_zero (hcl hw)
    rw [quadrantDisc, quadrantDisc, div_eq_div_iff h1 h2] at h
    have : (z - w) * (z + w) = 0 := by
      linear_combination (1 / 2 : ℂ) * h + (z ^ 2 - w ^ 2) * Complex.I_sq
    rcases mul_eq_zero.1 this with h' | h'
    · exact sub_eq_zero.1 h'
    · have := congrArg Complex.re h'
      simp at this
      linarith [hz.1, hw.1]
  · have hw1 : I * w + 1 ≠ 0 := fun h => by
      have : ‖I * w‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h]; simp
      simp at this
      rw [mem_ball_zero_iff] at hw
      linarith
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-I * ((I * w - 1) / (I * w + 1))) two_pos
    obtain ⟨z, hz0, hz2⟩ : ∃ z : ℂ, 0 ≤ z.re ∧ z ^ 2 = v ^ 2 := by
      rcases le_total 0 v.re with h | h
      · exact ⟨v, h, rfl⟩
      · exact ⟨-v, by simpa using h, neg_sq v⟩
    have hIz : I * z ^ 2 = (I * w - 1) / (I * w + 1) := by
      rw [hz2, hv]; field_simp; ring_nf; simp [I_sq]
    have hval : quadrantDisc z = w := by
      rw [quadrantDisc, hIz]
      field_simp
      ring_nf
      simp [I_sq]
    have hpos : 0 < z.re * z.im := by
      have h := normSq_quadrant z
      rw [hIz] at h
      have e1 : 1 - (I * w - 1) / (I * w + 1) = 2 / (I * w + 1) := by field_simp; ring
      have e2 : 1 + (I * w - 1) / (I * w + 1) = 2 * (I * w) / (I * w + 1) := by field_simp; ring
      rw [e1, e2] at h
      simp only [normSq_div, normSq_mul, normSq_I, one_mul] at h
      have hn := normSq_pos.2 hw1
      have hw2 : normSq w < 1 := by
        rw [normSq_eq_norm_sq]; nlinarith [mem_ball_zero_iff.1 hw, norm_nonneg w]
      have h4 : normSq (2:ℂ) = 4 := by norm_num [normSq_apply]
      rw [h4, ← sub_div] at h
      have : 0 < (4 - 4 * normSq w) / normSq (I * w + 1) := div_pos (by linarith) hn
      linarith
    refine ⟨z, ⟨?_, ?_⟩, hval⟩
    · rcases hz0.eq_or_lt with h | h
      · rw [← h] at hpos; simp at hpos
      · exact h
    · exact pos_of_mul_pos_right hpos hz0

/-- **The map is holomorphic with non-vanishing derivative** on the open quadrant. -/
theorem analyticAt_quadrantDisc {z : ℂ} (hz : z ∈ quadrant) :
    AnalyticAt ℂ quadrantDisc z ∧ deriv quadrantDisc z ≠ 0 := by
  have h := one_sub_I_mul_sq_ne_zero (show z ∈ closedQuadrant from ⟨hz.1.le, hz.2.le⟩)
  refine ⟨(analyticAt_const.mul
      (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2)))).div
    (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow 2))) h, ?_⟩
  have hd : HasDerivAt quadrantDisc (4 * z / (1 - I * z ^ 2) ^ 2) z := by
    have h1 : HasDerivAt (fun z : ℂ => I * z ^ 2) (I * (2 * z)) z := by
      simpa using ((hasDerivAt_id z).pow 2).const_mul I
    refine (((h1.const_add 1).const_mul (-I)).div (h1.const_sub 1) h).congr_deriv ?_
    field_simp
    ring_nf
    simp [I_sq]
  rw [hd.deriv]
  exact div_ne_zero (mul_ne_zero (by norm_num) fun h0 => by
    subst h0; exact lt_irrefl (0 : ℝ) hz.1) (pow_ne_zero 2 h)

/-! ### Continuity and the two ends -/

/-- The map is continuous on the closed quadrant. -/
theorem continuousOn_quadrantDisc : ContinuousOn quadrantDisc closedQuadrant :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hz => one_sub_I_mul_sq_ne_zero hz

/-- The origin goes to `-i`. -/
theorem quadrantDisc_zero : quadrantDisc 0 = -Complex.I := by simp [quadrantDisc]

/-- Infinity goes to `i`. -/
theorem tendsto_quadrantDisc_cocompact :
    Tendsto quadrantDisc (cocompact ℂ ⊓ 𝓟 closedQuadrant) (𝓝 Complex.I) := by
  have h0 : Tendsto (fun z : ℂ => (z ^ 2)⁻¹) (cocompact ℂ ⊓ 𝓟 closedQuadrant) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp
      ((tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left)))
    filter_upwards [((tendsto_norm_cocompact_atTop (E := ℂ)).mono_left
      inf_le_left).eventually_ge_atTop 1] with z hz
    simp only [norm_norm, norm_inv, norm_pow, Function.comp_apply]
    exact inv_anti₀ (by linarith) (by nlinarith)
  have hc : ContinuousAt (fun w : ℂ => -Complex.I * (w + Complex.I) / (w - Complex.I)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have h := hc.tendsto.comp h0
  rw [show -Complex.I * (0 + Complex.I) / (0 - Complex.I) = Complex.I by simp] at h
  refine h.congr' ?_
  filter_upwards [((tendsto_norm_cocompact_atTop (E := ℂ)).mono_left
    inf_le_left).eventually_gt_atTop 0] with z hz
  have hz0 : z ^ 2 ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 hz)
  simp only [Function.comp_apply, quadrantDisc]
  rw [← mul_div_mul_right (-Complex.I * ((z ^ 2)⁻¹ + Complex.I)) _ hz0]
  congr 1
  · rw [mul_assoc, add_mul, inv_mul_cancel₀ hz0]
  · rw [sub_mul, inv_mul_cancel₀ hz0]

/-- The real part of the image has the sign of the real part of `z ^ 2`. -/
theorem re_quadrantDisc (z : ℂ) :
    (quadrantDisc z).re =
      2 * (z.re ^ 2 - z.im ^ 2) / Complex.normSq (1 - Complex.I * z ^ 2) := by
  rw [quadrantDisc, Complex.div_re, ← add_div]
  congr 1
  simp [pow_two]
  ring

/-- The axes go into the circle. -/
theorem norm_quadrantDisc_eq_one {z : ℂ} (hz : z ∈ closedQuadrant) (h : z.re = 0 ∨ z.im = 0) :
    ‖quadrantDisc z‖ = 1 :=
  (mem_closedBall_zero_iff.1 (mapsTo_quadrantDisc hz)).eq_of_not_lt fun hlt =>
    have hq := (quadrantDisc_mem_ball_iff hz).1 (mem_ball_zero_iff.2 hlt)
    h.elim hq.1.ne' hq.2.ne'

/-! ### The time of a point -/

/-- **After the exponential it is the map of the strip.** -/
theorem quadrantDisc_quadrantTime (q : ℝ × ℝ) :
    quadrantDisc (quadrantTime q) = stripMap (q.1 + q.2 * Complex.I) := by
  set E := Complex.exp (π * Complex.I * (q.1 + q.2 * Complex.I)) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have h : quadrantTime q ^ 2 * E = -1 := by
    rw [quadrantTime, hE, mul_pow, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add,
      Complex.I_sq, show ((2 : ℕ) : ℂ) * (-(π / 2 : ℝ) * Complex.I * (q.1 + Complex.I * q.2)) +
        π * Complex.I * (q.1 + q.2 * Complex.I) = 0 by push_cast; ring]
    simp
  have h2 : quadrantTime q ^ 2 = -1 / E := by rw [eq_div_iff hE0, h]
  rw [quadrantDisc, stripMap, ← hE, h2, mul_div_assoc, mul_div_assoc]
  congr 1
  rw [← mul_div_mul_right (1 + Complex.I * (-1 / E)) (1 - Complex.I * (-1 / E)) hE0]
  congr 1 <;> · field_simp; ring

/-- **Rays go to lines of the strip.** -/
theorem stripTime_mul {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : z ≠ 0) :
    stripTime (l * z) = ((stripTime z).1, (stripTime z).2 + 2 / π * Real.log l) := by
  rw [stripTime, stripTime, Complex.log_ofReal_mul hl hz]
  simp
  ring

section Disk

variable {X : Type*} [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X))

/-- A disc read on the quadrant is the disc at the time of the point. -/
theorem diskExtension_quadrantDisc_eq {z : ℂ} (hz : z ∈ closedQuadrant) (h0 : z ≠ 0) :
    diskExtension u (quadrantDisc z) = stripForm u (stripTime z) := by
  conv_lhs => rw [← (quadrantTime_stripTime hz h0).2, quadrantDisc_quadrantTime]
  rfl

/-- A disc read on the closed quadrant is continuous. -/
theorem continuousOn_diskExtension_quadrantDisc :
    ContinuousOn (fun z => diskExtension u (quadrantDisc z)) closedQuadrant := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (u.continuous.comp ((continuousOn_quadrantDisc.domRestrict).subtype_mk fun z =>
    mapsTo_quadrantDisc z.2)).congr fun z => ?_
  simp [Set.domRestrict, diskExtension, mapsTo_quadrantDisc z.2]

variable {u} {T₀ T₁ : Set X} {x y : X}

/-- **The edges**: a Whitney disc read on the closed quadrant is in the first torus on the real
axis and in the second on the imaginary one, and is `x` at the origin. -/
theorem diskExtension_quadrantDisc_mem (hu : IsWhitneyDisk T₀ T₁ x y u) :
    (∀ z ∈ closedQuadrant, z.im = 0 → diskExtension u (quadrantDisc z) ∈ T₀) ∧
      (∀ z ∈ closedQuadrant, z.re = 0 → diskExtension u (quadrantDisc z) ∈ T₁) ∧
      diskExtension u (quadrantDisc 0) = x := by
  obtain ⟨hx, -, hA, hB⟩ := hu
  refine ⟨fun z hz h => ?_, fun z hz h => ?_, ?_⟩
  · rw [diskExtension, dif_pos (mapsTo_quadrantDisc hz)]
    exact hA _ (norm_quadrantDisc_eq_one hz (Or.inr h)) (by rw [re_quadrantDisc, h]; exact div_nonneg (by nlinarith) (normSq_nonneg _))
  · rw [diskExtension, dif_pos (mapsTo_quadrantDisc hz)]
    exact hB _ (norm_quadrantDisc_eq_one hz (Or.inl h)) (by rw [re_quadrantDisc, h]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (normSq_nonneg _))
  · rw [quadrantDisc_zero, diskExtension, dif_pos (by simp)]
    exact hx _ rfl

/-- A Whitney disc read on the closed quadrant tends to `y` at infinity. -/
theorem tendsto_diskExtension_quadrantDisc (hu : IsWhitneyDisk T₀ T₁ x y u) :
    Tendsto (fun z => diskExtension u (quadrantDisc z)) (cocompact ℂ ⊓ 𝓟 closedQuadrant)
      (𝓝 y) := by
  obtain ⟨-, hy, -⟩ := hu
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hc : ContinuousWithinAt (diskExtension u) (closedBall (0 : ℂ) 1) Complex.I := by
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ hI]
    refine u.continuous.continuousAt.congr (Eventually.of_forall fun w => ?_)
    simp [Set.domRestrict, diskExtension]
  have h := hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_quadrantDisc_cocompact,
    (eventually_inf_principal.2 (Eventually.of_forall fun z hz => mapsTo_quadrantDisc hz))⟩)
  rw [show diskExtension u Complex.I = y by rw [diskExtension, dif_pos hI]; exact hy _ rfl] at h
  exact h

end Disk

end FloerAnalysis.Link
end
