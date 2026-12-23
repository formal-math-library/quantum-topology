/-
Ellipses with horizontal and vertical axes: their equation and their turning points.
-/
import Canon.Lemmas.Manifold.JetGerm
import Canon.Lemmas.AnnularIsotopy.Examples.Turn

/-!
# Ellipses

The ellipse with centre `c` and half-axes `r` and `s` is the set of the zeros of the function
`ellipse c r s`. Near its highest and its lowest point it is the graph of a smooth function.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set
open scoped ContDiff Topology

/-- The equation of the ellipse with centre `c`, horizontal half-axis `r` and vertical half-axis
`s`. -/
noncomputable def ellipse (c : ℂ) (r s : ℝ) (z : ℂ) : ℝ :=
  ((z.re - c.re) / r) ^ 2 + ((z.im - c.im) / s) ^ 2 - 1

variable {c : ℂ} {r s : ℝ}

/-- The equation of an ellipse is a smooth function. -/
theorem contDiff_ellipse : ContDiff ℝ ∞ (ellipse c r s) := by
  unfold ellipse
  have h1 : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  fun_prop

/-- The derivative of the equation of an ellipse in horizontal direction. -/
theorem fderiv_ellipse_one (z : ℂ) :
    fderiv ℝ (ellipse c r s) z 1 = 2 * (z.re - c.re) / r ^ 2 := by
  have h : HasDerivAt (fun t : ℝ => ellipse c r s (z + t • (1 : ℂ)))
      (fderiv ℝ (ellipse c r s) z 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z + t • (1 : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add z
    have h2 : HasFDerivAt (ellipse c r s) (fderiv ℝ (ellipse c r s) z) (z + (0 : ℝ) • (1 : ℂ)) := by
      simpa using (contDiff_ellipse.differentiable (by simp) z).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  refine h.unique ?_
  have h3 : HasDerivAt (fun t : ℝ => ((z.re + t - c.re) / r) ^ 2 + ((z.im - c.im) / s) ^ 2 - 1)
      (2 * (z.re - c.re) / r ^ 2) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_add z.re).sub_const c.re).div_const r).fun_pow 2
    refine ((this.add_const (((z.im - c.im) / s) ^ 2)).sub_const 1).congr_deriv ?_
    simp
    ring
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp [ellipse]

/-- Near its point above the centre, or below it if `s` is negative, an ellipse is the graph of a
smooth function with a non-degenerate extremum. -/
theorem exists_graph_ellipse (hs : s ≠ 0) : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    (∀ᶠ z in 𝓝 (⟨c.re, c.im + s⟩ : ℂ), ellipse c r s z = 0 ↔ z.im = f z.re) ∧
    deriv f c.re = 0 ∧ deriv (deriv f) c.re = -s / r ^ 2 := by
  let u : ℝ → ℝ := fun x => 1 - ((x - c.re) / r) ^ 2
  have hu0 : u c.re = 1 := by simp [u]
  have hu : ContDiff ℝ ∞ u := by
    unfold u
    fun_prop
  have hpos : ∀ᶠ x in 𝓝 c.re, 0 < u x :=
    hu.continuous.continuousAt.eventually (lt_mem_nhds (by rw [hu0]; exact one_pos))
  obtain ⟨f, hf, hfe⟩ := JetGerm.exists_contDiff_eventuallyEq (t := c.re)
    (φ := fun x => c.im + s * √(u x)) (hpos.mono fun x hx =>
      (contDiffAt_const.add (contDiffAt_const.mul (hu.contDiffAt.sqrt hx.ne'))).contMDiffAt)
  have hud : ∀ x, HasDerivAt u (-(2 * (x - c.re) / r ^ 2)) x := fun x => by
    refine ((((hasDerivAt_id x).sub_const c.re).div_const r).fun_pow 2).const_sub 1
      |>.congr_deriv ?_
    simp
    ring
  have hd : deriv f =ᶠ[𝓝 c.re] fun x => s * (-(2 * (x - c.re) / r ^ 2) / (2 * √(u x))) := by
    filter_upwards [hfe.eventually_nhds, hpos] with x hx hx0
    exact (((hud x).sqrt hx0.ne').const_mul s |>.const_add c.im).congr_of_eventuallyEq hx |>.deriv
  refine ⟨f, hf, ?_, by simpa using hd.self_of_nhds, ?_⟩
  · have hre : Filter.Tendsto Complex.re (𝓝 (⟨c.re, c.im + s⟩ : ℂ)) (𝓝 c.re) :=
      Complex.continuous_re.continuousAt
    have him : ∀ᶠ z in 𝓝 (⟨c.re, c.im + s⟩ : ℂ), 0 < (z.im - c.im) / s := by
      have h : Continuous fun z : ℂ => (z.im - c.im) / s := by fun_prop
      exact h.continuousAt.eventually (lt_mem_nhds (by simp [hs]))
    filter_upwards [hre.eventually hfe, hre.eventually hpos, him] with z h1 h2 h3
    have h4 : ellipse c r s z = 0 ↔ ((z.im - c.im) / s) ^ 2 = u z.re := by
      simp only [ellipse, u]
      constructor <;> intro h <;> linarith
    rw [h4, h1, eq_comm, ← Real.sqrt_eq_iff_eq_sq h2.le h3.le, eq_div_iff hs]
    constructor <;> intro h <;> linarith
  · rw [hd.deriv_eq]
    have h1 : HasDerivAt (fun x => -(2 * (x - c.re) / r ^ 2)) (-(2 / r ^ 2)) c.re := by
      refine ((((hasDerivAt_id c.re).sub_const c.re).const_mul 2).div_const (r ^ 2)).neg
        |>.congr_deriv (by simp)
    have h2 := ((hud c.re).sqrt (by rw [hu0]; exact one_ne_zero)).const_mul 2
    have h3 := ((h1.div h2 (by simp [hu0])).const_mul s).deriv
    refine h3.trans ?_
    simp only [hu0, Real.sqrt_one, sub_self]
    ring

/-- Above its centre an ellipse has a maximum, and below its centre a minimum. -/
theorem exists_extremum_of_ellipse {T : Set ℂ} {c q : ℂ} {r s : ℝ} {b : Bool} (hr : r ≠ 0)
    (hq : q = ⟨c.re, c.im + s⟩) (hs : if b then 0 < s else s < 0)
    (hT : ∀ᶠ z in 𝓝 q, z ∈ T ↔ ellipse c r s z = 0) :
    q ∈ T ∧ ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ᶠ z in 𝓝 q, z ∈ T ↔ z.im = f z.re) ∧
      deriv f q.re = 0 ∧ if b then deriv (deriv f) q.re < 0 else 0 < deriv (deriv f) q.re := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  obtain ⟨f, hf, hz, h1, h2⟩ := exists_graph_ellipse (c := c) (r := r) hs0
  subst hq
  have h0 : ellipse c r s ⟨c.re, c.im + s⟩ = 0 := by simp [ellipse, hs0]
  refine ⟨hT.self_of_nhds.2 h0, f, hf, ?_, h1, ?_⟩
  · filter_upwards [hT, hz] with z h3 h4
    rw [h3, h4]
  · have hr2 : 0 < r ^ 2 := by positivity
    simp only [h2]
    split_ifs at hs ⊢
    · exact div_neg_of_neg_of_pos (by linarith) hr2
    · exact div_pos (by linarith) hr2

/-- The height is not regular above and below the centre of an ellipse. -/
theorem not_isSubmersiveOnAt_of_ellipse {T : Set ℂ} {c : ℂ} {r s : ℝ} (hs : s ≠ 0)
    (hT : ∀ z, ellipse c r s z = 0 → z ∈ T) :
    ¬ HigherBord.IsSubmersiveOnAt 1 T Complex.imLm ⊤ ⟨c.re, c.im + s⟩ := by
  obtain ⟨f, hf, hz, h1, -⟩ := exists_graph_ellipse (c := c) (r := r) hs
  have h0 : ellipse c r s ⟨c.re, c.im + s⟩ = 0 := by simp [ellipse, hs]
  exact not_isSubmersiveOnAt_of_eventually (T := {z | ellipse c r s z = 0}) hf h1 h0 hz hT

/-- An ellipse has one point only at its greatest and at its least height. -/
theorem re_eq_of_ellipse {c z : ℂ} {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (h : ellipse c r s z = 0)
    (hz : (z.im - c.im) ^ 2 = s ^ 2) : z.re = c.re := by
  rw [ellipse, div_pow (z.im - c.im), hz, div_self (pow_ne_zero 2 hs), add_sub_cancel_right,
    sq_eq_zero_iff, div_eq_zero_iff, or_iff_left hr] at h
  exact sub_eq_zero.1 h

/-- The equation of an ellipse does not see the sign of a half-axis. -/
theorem ellipse_neg (c : ℂ) (r s : ℝ) : ellipse c r (-s) = ellipse c r s := by
  ext z
  simp only [ellipse, div_neg, neg_sq]

/-- Where the height is not regular on an ellipse, the ellipse is at its highest or lowest point. -/
theorem eq_of_ellipse {c : ℂ} {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) {z : ℂ} (h : ellipse c r s z = 0)
    (h' : fderiv ℝ (ellipse c r s) z 1 = 0) : z = ⟨c.re, c.im + s⟩ ∨ z = ⟨c.re, c.im - s⟩ := by
  rw [fderiv_ellipse_one, div_eq_zero_iff] at h'
  have h1 : z.re - c.re = 0 := by simpa [hr] using h'
  have h2 : ((z.im - c.im) / s) ^ 2 = 1 := by
    rw [ellipse, h1] at h
    linarith [h, (by norm_num : ((0 : ℝ) / r) ^ 2 = 0)]
  rw [← one_pow 2, sq_eq_sq_iff_eq_or_eq_neg, div_eq_iff hs, div_eq_iff hs] at h2
  exact h2.imp (fun h3 => Complex.ext (by simpa [sub_eq_zero] using h1) (by simp; linarith))
    fun h3 => Complex.ext (by simpa [sub_eq_zero] using h1) (by simp; linarith)

/-- An ellipse with equal half-axes is a circle. -/
theorem mem_sphere_iff_ellipse (hr : 0 < r) {z : ℂ} :
    z ∈ Metric.sphere c r ↔ ellipse c r r z = 0 := by
  rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← pow_two, ← pow_two, ellipse, div_pow,
    div_pow, ← add_div, sub_eq_zero, div_eq_one_iff_eq (by positivity)]

/-- An ellipse lies in the rectangle around it. -/
theorem abs_le_of_ellipse_eq_zero (hr : 0 < r) (hs : 0 < s) {z : ℂ} (h : ellipse c r s z = 0) :
    |z.re - c.re| ≤ r ∧ |z.im - c.im| ≤ s := by
  unfold ellipse at h
  constructor
  · have h1 : ((z.re - c.re) / r) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((z.im - c.im) / s)]
    have h2 := (sq_le_one_iff_abs_le_one _).1 h1
    rwa [abs_div, abs_of_pos hr, div_le_one hr] at h2
  · have h1 : ((z.im - c.im) / s) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((z.re - c.re) / r)]
    have h2 := (sq_le_one_iff_abs_le_one _).1 h1
    rwa [abs_div, abs_of_pos hs, div_le_one hs] at h2

/-- A horizontal line between the highest and the lowest point of an ellipse meets it in two
points. -/
theorem setOf_im_eq_and_ellipse_eq_zero (hr : 0 < r) {y : ℝ} (hy : ((y - c.im) / s) ^ 2 < 1) :
    ∃ t > 0, {z : ℂ | z.im = y ∧ ellipse c r s z = 0} = {⟨c.re - t, y⟩, ⟨c.re + t, y⟩} ∧
      t ^ 2 = r ^ 2 * (1 - ((y - c.im) / s) ^ 2) := by
  have h0 : 0 < 1 - ((y - c.im) / s) ^ 2 := by linarith
  refine ⟨r * √(1 - ((y - c.im) / s) ^ 2), by positivity, ?_, by rw [mul_pow, Real.sq_sqrt h0.le]⟩
  ext z
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Complex.ext_iff]
  have h1 : ellipse c r s z = 0 ∧ z.im = y ↔
      (z.re - c.re) ^ 2 = (r * √(1 - ((y - c.im) / s) ^ 2)) ^ 2 ∧ z.im = y := by
    refine and_congr_left fun hz => ?_
    rw [mul_pow, Real.sq_sqrt h0.le, ellipse, hz, div_pow (z.re - c.re)]
    generalize ((y - c.im) / s) ^ 2 = k
    field_simp
    constructor <;> intro h <;> linarith
  rw [and_comm, h1, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ⟨h | h, hz⟩
    · exact Or.inr ⟨by linarith, hz⟩
    · exact Or.inl ⟨by linarith, hz⟩
  · rintro (⟨h, hz⟩ | ⟨h, hz⟩)
    · exact ⟨Or.inr (by linarith), hz⟩
    · exact ⟨Or.inl (by linarith), hz⟩

/-- The derivative of the equation of an ellipse in vertical direction. -/
theorem fderiv_ellipse_I (z : ℂ) :
    fderiv ℝ (ellipse c r s) z Complex.I = 2 * (z.im - c.im) / s ^ 2 := by
  have h : HasDerivAt (fun t : ℝ => ellipse c r s (z + t • Complex.I))
      (fderiv ℝ (ellipse c r s) z Complex.I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z + t • Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add z
    have h2 : HasFDerivAt (ellipse c r s) (fderiv ℝ (ellipse c r s) z)
        (z + (0 : ℝ) • Complex.I) := by
      simpa using (contDiff_ellipse.differentiable (by simp) z).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  refine h.unique ?_
  have h3 : HasDerivAt (fun t : ℝ => ((z.re - c.re) / r) ^ 2 + ((z.im + t - c.im) / s) ^ 2 - 1)
      (2 * (z.im - c.im) / s ^ 2) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_add z.im).sub_const c.im).div_const s).fun_pow 2
    refine ((this.const_add (((z.re - c.re) / r) ^ 2)).sub_const 1).congr_deriv ?_
    simp
    ring
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp [ellipse]

/-- The derivative of the equation does not vanish on an ellipse. -/
theorem fderiv_ellipse_ne_zero (hr : r ≠ 0) (hs : s ≠ 0) {z : ℂ} (h : ellipse c r s z = 0) :
    fderiv ℝ (ellipse c r s) z ≠ 0 := by
  intro h0
  have h1 := fderiv_ellipse_one (c := c) (r := r) (s := s) z
  have h2 := fderiv_ellipse_I (c := c) (r := r) (s := s) z
  rw [h0, zero_apply, eq_comm, div_eq_zero_iff] at h1 h2
  have h3 : z.re - c.re = 0 := by simpa [hr] using h1
  have h4 : z.im - c.im = 0 := by simpa [hs] using h2
  rw [ellipse, h3, h4] at h
  norm_num at h

end ComparisonTheorems.AnnularIsotopy.Examples
