/-
Closed curves of the 3-sphere from periodic arcs.
-/
import Canon.Lemmas.Knot.WildKnot

/-!
# Closing a periodic arc

The complement of half a great circle of the 3-sphere has the coordinates `ℂ × ℝ` of
`Canon.Lemmas.Knot.WildKnot`, in which the two ends of the half circle are at `t = ∞` and `t = -∞`.
A simple arc of `ℂ × ℝ` that is invariant under `t ↦ t + 2π` makes up a simple closed curve
together with the half circle.

## Main results

* `ComparisonTheorems.TameLink.isEmbedding_closedArc`, `ComparisonTheorems.TameLink.range_closedArc`.
-/

open Set Topology Knot.WildKnot

noncomputable section

namespace ComparisonTheorems.TameLink

/-- A bounded function of the slope, times the first coordinate, is continuous on the circle. -/
theorem continuous_re_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → E}
    (hG : Continuous G) {M : ℝ} (hM : ∀ s, ‖G s‖ ≤ M) :
    Continuous fun c : Circle => (c : ℂ).re • G ((c : ℂ).im / (c : ℂ).re) := by
  have hre : Continuous fun c : Circle => (c : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun c : Circle => (c : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun c => ?_
  rcases eq_or_ne (c : ℂ).re 0 with h0 | h0
  · rw [ContinuousAt, h0, zero_smul]
    refine squeeze_zero_norm (a := fun d : Circle => |(d : ℂ).re| * M) (fun d => ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    · simpa [h0, Pi.mul_def] using (hre.abs.mul (continuous_const (y := M))).tendsto c
  · exact hre.continuousAt.smul (hG.continuousAt.comp (him.continuousAt.div hre.continuousAt h0))

variable (v : C(Circle, ℂ)) (a : C(Circle, ℝ))

/-- The arc `s ↦ (v, s + a)`, with `v` and `a` periodic functions of `s`. -/
def periodicArc (s : ℝ) : ℂ × ℝ := (v (Circle.exp s), s + a (Circle.exp s))

/-- The vector whose direction is the closed curve on the right half circle. -/
def closedArcVec (c : Circle) : EuclideanSpace ℝ (Fin 4) :=
  (c : ℂ).im • e₃ + (c : ℂ).re • (stereo (v (Circle.exp ((c : ℂ).im / (c : ℂ).re))) +
    a (Circle.exp ((c : ℂ).im / (c : ℂ).re)) • e₃)

/-- The closed curve: the left half of the unit circle runs along the half great circle, the right
half along the arc. -/
def closedArc (c : Circle) : Sphere₃ :=
  if (c : ℂ).re ≤ 0 then semicircle c else direction₄ (closedArcVec v a c)

variable {v a}

/-- Off the vertical axis the vector is a multiple of a point of the arc. -/
theorem closedArcVec_eq_smul {c : Circle} (h : (c : ℂ).re ≠ 0) :
    closedArcVec v a c = (c : ℂ).re • (stereo (periodicArc v a ((c : ℂ).im / (c : ℂ).re)).1 +
      (periodicArc v a ((c : ℂ).im / (c : ℂ).re)).2 • e₃) := by
  rw [closedArcVec, periodicArc, add_smul, smul_add, smul_add, smul_add,
    smul_smul _ ((c : ℂ).im / (c : ℂ).re), mul_div_cancel₀ _ h]
  abel

/-- The vector does not vanish. -/
theorem closedArcVec_ne_zero (c : Circle) : closedArcVec v a c ≠ 0 := by
  rcases eq_or_ne (c : ℂ).re 0 with h | h
  · have h1 := re_sq_add_im_sq c
    rw [h] at h1
    rw [closedArcVec, h, zero_smul, add_zero]
    refine smul_ne_zero (fun h2 => by rw [h2] at h1; norm_num at h1) fun he => ?_
    simpa [e₃] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) he
  · rw [closedArcVec_eq_smul h]
    exact smul_ne_zero h (stereo_add_ne_zero _ _)

/-- The closed curve is continuous. -/
theorem continuous_closedArc : Continuous (closedArc v a) := by
  have hre : Continuous fun c : Circle => (c : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun c : Circle => (c : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have he : ‖e₃‖ = 1 := by simp [e₃, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  refine continuous_if_le hre continuous_const ?_ ?_ ?_
  · refine (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).subtype_mk _).continuousOn
    fin_cases i <;> simp <;> fun_prop
  · refine (continuous_direction₄_comp ((him.smul continuous_const).add (continuous_re_smul
      (G := fun s => stereo (v (Circle.exp s)) + a (Circle.exp s) • e₃) (M := 1 + ‖a‖) ?_
        fun s => ?_)) closedArcVec_ne_zero).continuousOn
    · exact (continuous_stereo.comp (v.continuous.comp Circle.exp.continuous)).add
        ((a.continuous.comp Circle.exp.continuous).smul continuous_const)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (by simpa using norm_stereo_add (v (Circle.exp s)) 0 :
          ‖stereo (v (Circle.exp s))‖ = 1).le
      · rw [norm_smul, he, mul_one]
        exact a.norm_coe_le_norm _
  · intro c hc
    apply Subtype.ext
    rw [coe_direction₄ (closedArcVec_ne_zero c), closedArcVec, hc, zero_smul, add_zero]
    have habs : |(c : ℂ).im| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
      simpa [hc] using re_sq_add_im_sq c
    rw [norm_smul, he, Real.norm_eq_abs, habs, mul_one, inv_one, one_smul]
    ext i
    fin_cases i <;> simp [semicircle, e₃, hc]

/-- On the open right half circle the curve runs along the arc. -/
theorem closedArc_of_pos {c : Circle} (h : 0 < (c : ℂ).re) :
    closedArc v a c = place (periodicArc v a ((c : ℂ).im / (c : ℂ).re)) := by
  rw [closedArc, if_neg (not_le.2 h), closedArcVec_eq_smul h.ne', direction₄_smul h]
  rfl

/-- On the closed left half circle the curve is that of `Knot.WildKnot.curve`. -/
theorem closedArc_of_nonpos {c : Circle} (h : (c : ℂ).re ≤ 0) : closedArc v a c = curve c := by
  rw [closedArc, curve, if_pos h, if_pos h]

/-- If the arc is injective, the closed curve is an embedding of the circle. -/
theorem isEmbedding_closedArc (h : Function.Injective (periodicArc v a)) :
    IsEmbedding (closedArc v a) := by
  refine (continuous_closedArc.isClosedEmbedding fun c d hcd => ?_).isEmbedding
  have key {c d : Circle} (hc : (c : ℂ).re ≤ 0) (hd : 0 < (d : ℂ).re) :
      closedArc v a c ≠ closedArc v a d := fun h' => by
    rw [closedArc_of_nonpos hc, closedArc_of_pos hd] at h'
    exact (coords_place _).1 (h' ▸ curve_mem_halfCircle hc)
  rcases le_or_gt (c : ℂ).re 0 with hc | hc <;> rcases le_or_gt (d : ℂ).re 0 with hd | hd
  · rw [closedArc_of_nonpos hc, closedArc_of_nonpos hd] at hcd
    exact injective_curve hcd
  · exact absurd hcd (key hc hd)
  · exact absurd hcd.symm (key hd hc)
  · rw [closedArc_of_pos hc, closedArc_of_pos hd] at hcd
    exact injective_curve (by rw [curve_of_pos hc, curve_of_pos hd, h (injective_place hcd)])

/-- The closed curve consists of the arc and the half great circle. -/
theorem range_closedArc :
    range (closedArc v a) = place '' range (periodicArc v a) ∪ halfCircle := by
  refine subset_antisymm ?_ (union_subset ?_ fun x hx => ?_)
  · rintro _ ⟨c, rfl⟩
    rcases le_or_gt (c : ℂ).re 0 with hc | hc
    · exact .inr (closedArc_of_nonpos (v := v) (a := a) hc ▸ curve_mem_halfCircle hc)
    · exact .inl ⟨_, mem_range_self _, (closedArc_of_pos hc).symm⟩
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ : place (line s) ∈ range curve := range_curve ▸ .inl ⟨_, mem_range_self s, rfl⟩
    have hpos : 0 < (c : ℂ).re := not_le.1 fun h =>
      (coords_place (line s)).1 (hc ▸ curve_mem_halfCircle h)
    rw [curve_of_pos hpos] at hc
    exact ⟨c, by rw [closedArc_of_pos hpos, injective_line (injective_place hc)]⟩
  · obtain ⟨c, rfl⟩ : x ∈ range curve := range_curve ▸ .inr hx
    have hc : (c : ℂ).re ≤ 0 := not_lt.1 fun h => (coords_place _).1 (curve_of_pos h ▸ hx)
    exact ⟨c, closedArc_of_nonpos hc⟩

end ComparisonTheorems.TameLink
