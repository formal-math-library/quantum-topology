/-
The Gauss linking integral of two closed curves in `ℝ × ℝ × ℝ`, and its invariance along a
smooth family of pairs of disjoint closed curves.
-/
import Mathlib

/-!
# The Gauss linking integral

For two `T`-periodic curves `c₁ c₂ : ℝ → ℝ × ℝ × ℝ` the (un-normalised) Gauss linking integral is

`gaussLinking T c₁ c₂ = ∫₀ᵀ ∫₀ᵀ det (c₁'(s), c₂'(t), c₁(s) - c₂(t)) / |c₁(s) - c₂(t)|³ dt ds`,

written in coordinates (no norm on `ℝ × ℝ × ℝ` is involved).  For disjoint closed curves it is
`4π` times their linking number.

The main result, `GaussLinking.gaussLinking_eq_of_smooth_family`, says that the integral is
constant along a `C²` family of pairs of disjoint `T`-periodic curves.  The proof differentiates
under the integral sign and uses that the pull-back of the solid-angle form is closed
(`GaussLinking.solidAngleForm_closed`), a pointwise identity resting on the symmetry of second
derivatives.
-/

open MeasureTheory Set Filter Topology

namespace GaussLinking

/-! ### The kernel -/

/-- The determinant of three vectors of `ℝ × ℝ × ℝ` (their triple product). -/
def det3 (a b c : ℝ × ℝ × ℝ) : ℝ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1)
    + a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

/-- The Euclidean scalar product on `ℝ × ℝ × ℝ`, in coordinates. -/
def dot3 (a b : ℝ × ℝ × ℝ) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- The Gauss integrand `det (a, b, d) / |d|³`, with `|d|` the Euclidean length of `d`.
It is `0` at `d = 0`. -/
noncomputable def gaussIntegrand (a b d : ℝ × ℝ × ℝ) : ℝ :=
  det3 a b d / Real.sqrt (dot3 d d) ^ 3

/-- The (un-normalised) Gauss linking integral of two `T`-periodic curves in `ℝ × ℝ × ℝ`:
the integral over `[0, T]²` of `det (c₁'(s), c₂'(t), c₁(s) - c₂(t)) / |c₁(s) - c₂(t)|³`. -/
noncomputable def gaussLinking (T : ℝ) (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t)

/-- The scalar square of a non-zero vector is positive. -/
theorem dot3_self_pos {d : ℝ × ℝ × ℝ} (h : d ≠ 0) : 0 < dot3 d d := by
  obtain ⟨x, y, z⟩ := d
  have h' : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (by simp [hc.1, hc.2.1, hc.2.2])
  simp only [dot3]
  rcases h' with h' | h' | h'
  · nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_pos_of_ne_zero h']
  · nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_pos_of_ne_zero h']
  · nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_pos_of_ne_zero h']

/-- The Gauss integrand is odd in its second argument. -/
theorem gaussIntegrand_neg_right (a b d : ℝ × ℝ × ℝ) :
    gaussIntegrand a (-b) d = -gaussIntegrand a b d := by
  simp only [gaussIntegrand, det3, Prod.fst_neg, Prod.snd_neg]
  ring

/-! ### Derivatives of the kernel along a path -/

/-- Derivative of the first coordinate of a path in `ℝ × ℝ × ℝ`. -/
theorem hasDerivAt_c1 {a : ℝ → ℝ × ℝ × ℝ} {a' : ℝ × ℝ × ℝ} {τ : ℝ} (ha : HasDerivAt a a' τ) :
    HasDerivAt (fun τ => (a τ).1) a'.1 τ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ ha

/-- Derivative of the second coordinate of a path in `ℝ × ℝ × ℝ`. -/
theorem hasDerivAt_c2 {a : ℝ → ℝ × ℝ × ℝ} {a' : ℝ × ℝ × ℝ} {τ : ℝ} (ha : HasDerivAt a a' τ) :
    HasDerivAt (fun τ => (a τ).2.1) a'.2.1 τ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt τ ha

/-- Derivative of the third coordinate of a path in `ℝ × ℝ × ℝ`. -/
theorem hasDerivAt_c3 {a : ℝ → ℝ × ℝ × ℝ} {a' : ℝ × ℝ × ℝ} {τ : ℝ} (ha : HasDerivAt a a' τ) :
    HasDerivAt (fun τ => (a τ).2.2) a'.2.2 τ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt τ ha

/-- The Leibniz rule for the determinant of three paths. -/
theorem hasDerivAt_det3 {a b c : ℝ → ℝ × ℝ × ℝ} {a' b' c' : ℝ × ℝ × ℝ} {τ : ℝ}
    (ha : HasDerivAt a a' τ) (hb : HasDerivAt b b' τ) (hc : HasDerivAt c c' τ) :
    HasDerivAt (fun τ => det3 (a τ) (b τ) (c τ))
      (det3 a' (b τ) (c τ) + det3 (a τ) b' (c τ) + det3 (a τ) (b τ) c') τ := by
  have a1 := hasDerivAt_c1 ha; have a2 := hasDerivAt_c2 ha; have a3 := hasDerivAt_c3 ha
  have b1 := hasDerivAt_c1 hb; have b2 := hasDerivAt_c2 hb; have b3 := hasDerivAt_c3 hb
  have c1 := hasDerivAt_c1 hc; have c2 := hasDerivAt_c2 hc; have c3 := hasDerivAt_c3 hc
  unfold det3
  exact (((a1.fun_mul ((b2.fun_mul c3).fun_sub (b3.fun_mul c2))).fun_sub
    (a2.fun_mul ((b1.fun_mul c3).fun_sub (b3.fun_mul c1)))).fun_add
    (a3.fun_mul ((b1.fun_mul c2).fun_sub (b2.fun_mul c1)))).congr_deriv (by ring)

/-- Derivative of the scalar square of a path. -/
theorem hasDerivAt_dot3_self {d : ℝ → ℝ × ℝ × ℝ} {d' : ℝ × ℝ × ℝ} {τ : ℝ}
    (hd : HasDerivAt d d' τ) :
    HasDerivAt (fun τ => dot3 (d τ) (d τ)) (2 * dot3 (d τ) d') τ := by
  have d1 := hasDerivAt_c1 hd; have d2 := hasDerivAt_c2 hd; have d3 := hasDerivAt_c3 hd
  unfold dot3
  exact (((d1.fun_mul d1).fun_add (d2.fun_mul d2)).fun_add (d3.fun_mul d3)).congr_deriv (by ring)

/-- Derivative of the Gauss integrand along three paths, the third of which does not vanish. -/
theorem hasDerivAt_gaussIntegrand {a b d : ℝ → ℝ × ℝ × ℝ} {a' b' d' : ℝ × ℝ × ℝ} {τ : ℝ}
    (ha : HasDerivAt a a' τ) (hb : HasDerivAt b b' τ) (hd : HasDerivAt d d' τ) (h0 : d τ ≠ 0) :
    HasDerivAt (fun τ => gaussIntegrand (a τ) (b τ) (d τ))
      ((det3 a' (b τ) (d τ) + det3 (a τ) b' (d τ) + det3 (a τ) (b τ) d')
          / Real.sqrt (dot3 (d τ) (d τ)) ^ 3
        - 3 * det3 (a τ) (b τ) (d τ) * dot3 (d τ) d' / Real.sqrt (dot3 (d τ) (d τ)) ^ 5) τ := by
  have hpos := dot3_self_pos h0
  have hr : 0 < Real.sqrt (dot3 (d τ) (d τ)) := Real.sqrt_pos.mpr hpos
  have h1 := hasDerivAt_det3 ha hb hd
  have h2 := ((hasDerivAt_dot3_self hd).sqrt hpos.ne').fun_pow 3
  have h3 := h1.fun_div h2 (pow_pos hr 3).ne'
  unfold gaussIntegrand
  refine h3.congr_deriv ?_
  generalize Real.sqrt (dot3 (d τ) (d τ)) = r at hr ⊢
  have hr' : r ≠ 0 := hr.ne'
  field_simp
  push_cast
  ring

/-! ### The pull-back of the solid-angle form -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Gauss integrand of smooth maps, the third of which never vanishes, is smooth. -/
theorem contDiff_gaussIntegrand_comp {n : WithTop ℕ∞} {a b d : E → ℝ × ℝ × ℝ}
    (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) (hd : ContDiff ℝ n d) (h0 : ∀ q, d q ≠ 0) :
    ContDiff ℝ n (fun q => gaussIntegrand (a q) (b q) (d q)) := by
  have a1 := ha.fst; have a2 := ha.snd.fst; have a3 := ha.snd.snd
  have b1 := hb.fst; have b2 := hb.snd.fst; have b3 := hb.snd.snd
  have d1 := hd.fst; have d2 := hd.snd.fst; have d3 := hd.snd.snd
  unfold gaussIntegrand det3 dot3
  refine ContDiff.div ?_ ?_ ?_
  · exact ((a1.mul ((b2.mul d3).sub (b3.mul d2))).sub (a2.mul ((b1.mul d3).sub (b3.mul d1)))).add
      (a3.mul ((b1.mul d2).sub (b2.mul d1)))
  · refine ContDiff.pow (ContDiff.sqrt (((d1.mul d1).add (d2.mul d2)).add (d3.mul d3)) ?_) 3
    intro q
    exact (dot3_self_pos (h0 q)).ne'
  · intro q
    exact (pow_pos (Real.sqrt_pos.mpr (dot3_self_pos (h0 q))) 3).ne'

/-- The derivative of a map along a line, in terms of its Fréchet derivative. -/
theorem hasDerivAt_comp_line {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : E → W}
    {p : E} (hF : DifferentiableAt ℝ F p) (a : E) :
    HasDerivAt (fun τ : ℝ => F (p + τ • a)) (fderiv ℝ F p a) 0 := by
  have hl : HasDerivAt (fun τ : ℝ => p + τ • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add p
  have hF' : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • a) := by simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt 0 hl

/-- The pull-back by `X` of the solid-angle form of `ℝ × ℝ × ℝ` minus the origin, evaluated on
two constant vector fields `v`, `w`: the function `q ↦ det (DX(q) v, DX(q) w, X q) / |X q|³`. -/
noncomputable def solidAngleForm (X : E → ℝ × ℝ × ℝ) (v w : E) (q : E) : ℝ :=
  gaussIntegrand (fderiv ℝ X q v) (fderiv ℝ X q w) (X q)

/-- For a `C²` map `X` without zeros the coefficients of the pulled-back solid-angle form are
continuously differentiable. -/
theorem contDiff_solidAngleForm {X : E → ℝ × ℝ × ℝ} (hX : ContDiff ℝ 2 X) (h0 : ∀ q, X q ≠ 0)
    (v w : E) : ContDiff ℝ 1 (solidAngleForm X v w) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ X) := hX.fderiv_right (by norm_num)
  exact contDiff_gaussIntegrand_comp (h1.clm_apply contDiff_const) (h1.clm_apply contDiff_const)
    (hX.of_le (by norm_num)) h0

/-- The directional derivatives of the coefficients of the pulled-back solid-angle form. -/
theorem fderiv_solidAngleForm {X : E → ℝ × ℝ × ℝ} (hX : ContDiff ℝ 2 X) (h0 : ∀ q, X q ≠ 0)
    (v w a p : E) :
    fderiv ℝ (solidAngleForm X v w) p a =
      (det3 (fderiv ℝ (fderiv ℝ X) p a v) (fderiv ℝ X p w) (X p)
        + det3 (fderiv ℝ X p v) (fderiv ℝ (fderiv ℝ X) p a w) (X p)
        + det3 (fderiv ℝ X p v) (fderiv ℝ X p w) (fderiv ℝ X p a))
          / Real.sqrt (dot3 (X p) (X p)) ^ 3
      - 3 * det3 (fderiv ℝ X p v) (fderiv ℝ X p w) (X p) * dot3 (X p) (fderiv ℝ X p a)
        / Real.sqrt (dot3 (X p) (X p)) ^ 5 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ X) := hX.fderiv_right (by norm_num)
  have hXd : DifferentiableAt ℝ X p := (hX.differentiable (by norm_num)) p
  have hDd : DifferentiableAt ℝ (fderiv ℝ X) p := (h1.differentiable one_ne_zero) p
  have hx := hasDerivAt_comp_line hXd a
  have hv : HasDerivAt (fun τ : ℝ => fderiv ℝ X (p + τ • a) v) (fderiv ℝ (fderiv ℝ X) p a v) 0 :=
    ((ContinuousLinearMap.apply ℝ (ℝ × ℝ × ℝ) v).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_comp_line hDd a))
  have hw : HasDerivAt (fun τ : ℝ => fderiv ℝ X (p + τ • a) w) (fderiv ℝ (fderiv ℝ X) p a w) 0 :=
    ((ContinuousLinearMap.apply ℝ (ℝ × ℝ × ℝ) w).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_comp_line hDd a))
  have hk := hasDerivAt_gaussIntegrand hv hw hx (by simpa using h0 p)
  have hΩ : DifferentiableAt ℝ (solidAngleForm X v w) p :=
    ((contDiff_solidAngleForm hX h0 v w).differentiable one_ne_zero) p
  have := (hasDerivAt_comp_line hΩ a).unique hk
  simpa using this

/-- The pull-back of the solid-angle form by a `C²` map without zeros is closed: the cyclic sum
of the directional derivatives of its coefficients vanishes. -/
theorem solidAngleForm_closed {X : E → ℝ × ℝ × ℝ} (hX : ContDiff ℝ 2 X) (h0 : ∀ q, X q ≠ 0)
    (a b c p : E) :
    fderiv ℝ (solidAngleForm X b c) p a + fderiv ℝ (solidAngleForm X c a) p b
      + fderiv ℝ (solidAngleForm X a b) p c = 0 := by
  have hsymm : IsSymmSndFDerivAt ℝ X p :=
    hX.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hba : fderiv ℝ (fderiv ℝ X) p b a = fderiv ℝ (fderiv ℝ X) p a b := hsymm b a
  have hcb : fderiv ℝ (fderiv ℝ X) p c b = fderiv ℝ (fderiv ℝ X) p b c := hsymm c b
  have hac : fderiv ℝ (fderiv ℝ X) p a c = fderiv ℝ (fderiv ℝ X) p c a := hsymm a c
  rw [fderiv_solidAngleForm hX h0, fderiv_solidAngleForm hX h0, fderiv_solidAngleForm hX h0,
    hba, hcb, hac]
  have hpos := dot3_self_pos (h0 p)
  have hr : 0 < Real.sqrt (dot3 (X p) (X p)) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (dot3 (X p) (X p)) ^ 2 = dot3 (X p) (X p) := Real.sq_sqrt hpos.le
  generalize Real.sqrt (dot3 (X p) (X p)) = r at hr hsq ⊢
  generalize fderiv ℝ (fderiv ℝ X) p a b = xab
  generalize fderiv ℝ (fderiv ℝ X) p b c = xbc
  generalize fderiv ℝ (fderiv ℝ X) p c a = xca
  generalize fderiv ℝ X p a = xa
  generalize fderiv ℝ X p b = xb
  generalize fderiv ℝ X p c = xc
  generalize X p = x at hsq ⊢
  have hr' : r ≠ 0 := hr.ne'
  have e1 : det3 xab xc x + det3 xb xca x + det3 xb xc xa
      + (det3 xbc xa x + det3 xc xab x + det3 xc xa xb)
      + (det3 xca xb x + det3 xa xbc x + det3 xa xb xc) = 3 * det3 xa xb xc := by
    simp only [det3]; ring
  have e2 : det3 xb xc x * dot3 x xa + det3 xc xa x * dot3 x xb + det3 xa xb x * dot3 x xc
      = det3 xa xb xc * r ^ 2 := by
    rw [hsq]; simp only [det3, dot3]; ring
  have e3 : ∀ N₁ N₂ N₃ M₁ M₂ M₃ : ℝ, N₁ / r ^ 3 - 3 * M₁ / r ^ 5 + (N₂ / r ^ 3 - 3 * M₂ / r ^ 5)
      + (N₃ / r ^ 3 - 3 * M₃ / r ^ 5) = (N₁ + N₂ + N₃) / r ^ 3 - 3 * (M₁ + M₂ + M₃) / r ^ 5 := by
    intro N₁ N₂ N₃ M₁ M₂ M₃; ring
  have e4 : ∀ M₁ k : ℝ, 3 * M₁ * k / r ^ 5 = 3 * (M₁ * k) / r ^ 5 := by
    intros; ring
  simp only [e4]
  rw [e3, e1, e2]
  field_simp
  ring

/-- A map invariant under a translation has a translation-invariant derivative. -/
theorem fderiv_add_period {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {X : E → W}
    {k : E} (h : ∀ q, X (q + k) = X q) (q : E) : fderiv ℝ X (q + k) = fderiv ℝ X q := by
  rw [← fderiv_comp_add_right]
  congr 1
  funext x
  exact h x

/-! ### Calculus in three real variables -/

/-- Differentiation under the integral sign for a family of functions on a compact interval
whose derivative in the parameter is jointly continuous. -/
theorem hasDerivAt_intervalIntegral_of_continuous
    {F F' : ℝ → ℝ → ℝ} (hF : ∀ x t, HasDerivAt (fun x => F x t) (F' x t) x)
    (hFc : ∀ x, Continuous (F x))
    (hF' : Continuous (Function.uncurry F')) (a b x₀ : ℝ) :
    HasDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF'.continuousOn
  have hF'c : ∀ x, Continuous (F' x) := fun x =>
    hF'.comp (Continuous.prodMk_right x)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => C) (s := Metric.ball x₀ 1)
    (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (hFc x).aestronglyMeasurable
  · exact (hFc x₀).intervalIntegrable a b
  · exact (hF'c x₀).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht x hx => ?_
    exact hC (x, t) ⟨Metric.ball_subset_closedBall hx, uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ x _ => hF x t

section ThreeVariables

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Partial derivative in the first variable of a differentiable map of three real variables. -/
theorem hasDerivAt_fst3 {g : ℝ × ℝ × ℝ → W} (hg : Differentiable ℝ g) (u s t : ℝ) :
    HasDerivAt (fun u => g (u, s, t)) (fderiv ℝ g (u, s, t) (1, 0, 0)) u := by
  have h : HasDerivAt (fun u : ℝ => ((u, s, t) : ℝ × ℝ × ℝ)) (1, 0, 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u ((s, t) : ℝ × ℝ))
  exact (hg (u, s, t)).hasFDerivAt.comp_hasDerivAt u h

/-- Partial derivative in the second variable of a differentiable map of three real variables. -/
theorem hasDerivAt_snd3 {g : ℝ × ℝ × ℝ → W} (hg : Differentiable ℝ g) (u s t : ℝ) :
    HasDerivAt (fun s => g (u, s, t)) (fderiv ℝ g (u, s, t) (0, 1, 0)) s := by
  have h : HasDerivAt (fun s : ℝ => ((u, s, t) : ℝ × ℝ × ℝ)) (0, 1, 0) s :=
    (hasDerivAt_const s u).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  exact (hg (u, s, t)).hasFDerivAt.comp_hasDerivAt s h

/-- Partial derivative in the third variable of a differentiable map of three real variables. -/
theorem hasDerivAt_thd3 {g : ℝ × ℝ × ℝ → W} (hg : Differentiable ℝ g) (u s t : ℝ) :
    HasDerivAt (fun t => g (u, s, t)) (fderiv ℝ g (u, s, t) (0, 0, 1)) t := by
  have h : HasDerivAt (fun t : ℝ => ((u, s, t) : ℝ × ℝ × ℝ)) (0, 0, 1) t :=
    (hasDerivAt_const t u).prodMk ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  exact (hg (u, s, t)).hasFDerivAt.comp_hasDerivAt t h

end ThreeVariables

/-- A directional derivative of a continuously differentiable function is continuous. -/
theorem continuous_fderiv_apply {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (v : ℝ × ℝ × ℝ) :
    Continuous (fun p => fderiv ℝ g p v) :=
  (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- If `∂f/∂u + ∂A/∂s + ∂B/∂t = 0` and `A`, `B` take equal values on opposite sides of the
square `[0,T]²`, then the integral of `f (u, ·, ·)` over the square does not depend on `u`. -/
theorem integral_const_of_div_eq_zero
    {f A B : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (T : ℝ)
    (hdiv : ∀ p, fderiv ℝ f p (1, 0, 0) + fderiv ℝ A p (0, 1, 0) + fderiv ℝ B p (0, 0, 1) = 0)
    (hAper : ∀ u t, A (u, T, t) = A (u, 0, t))
    (hBper : ∀ u s, B (u, s, T) = B (u, s, 0)) (u u' : ℝ) :
    ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, f (u, s, t) =
      ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, f (u', s, t) := by
  have hfd := hf.differentiable one_ne_zero
  have hAd := hA.differentiable one_ne_zero
  have hBd := hB.differentiable one_ne_zero
  have cf := continuous_fderiv_apply hf (1, 0, 0)
  have cA := continuous_fderiv_apply hA (0, 1, 0)
  have cB := continuous_fderiv_apply hB (0, 0, 1)
  have key : ∀ u, HasDerivAt (fun u => ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, f (u, s, t)) 0 u := by
    intro u
    -- differentiate the inner integral
    have h1 : ∀ u s, HasDerivAt (fun u => ∫ t in (0:ℝ)..T, f (u, s, t))
        (∫ t in (0:ℝ)..T, fderiv ℝ f (u, s, t) (1, 0, 0)) u := by
      intro u s
      refine hasDerivAt_intervalIntegral_of_continuous (F := fun u t => f (u, s, t))
        (F' := fun u t => fderiv ℝ f (u, s, t) (1, 0, 0)) (fun u t => hasDerivAt_fst3 hfd u s t)
        (fun u => ?_) ?_ 0 T u
      · exact hf.continuous.comp (by fun_prop)
      · exact cf.comp (by fun_prop)
    -- differentiate the outer integral
    have h2 : HasDerivAt (fun u => ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, f (u, s, t))
        (∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, fderiv ℝ f (u, s, t) (1, 0, 0)) u := by
      refine hasDerivAt_intervalIntegral_of_continuous
        (F := fun u s => ∫ t in (0:ℝ)..T, f (u, s, t))
        (F' := fun u s => ∫ t in (0:ℝ)..T, fderiv ℝ f (u, s, t) (1, 0, 0))
        (fun u s => h1 u s) (fun u => ?_) ?_ 0 T u
      · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s t => f (u, s, t)) (hf.continuous.comp (by fun_prop)) 0 T
      · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : ℝ × ℝ) t => fderiv ℝ f (p.1, p.2, t) (1, 0, 0)) (cf.comp (by fun_prop)) 0 T
    -- the derivative vanishes
    have h3 : (∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, fderiv ℝ f (u, s, t) (1, 0, 0)) = 0 := by
      have e1 : ∀ s t, fderiv ℝ f (u, s, t) (1, 0, 0) =
          -fderiv ℝ A (u, s, t) (0, 1, 0) - fderiv ℝ B (u, s, t) (0, 0, 1) := by
        intro s t; linarith [hdiv (u, s, t)]
      have cA' : ∀ s, Continuous fun t => fderiv ℝ A (u, s, t) (0, 1, 0) :=
        fun s => cA.comp (by fun_prop)
      have cB' : ∀ s, Continuous fun t => fderiv ℝ B (u, s, t) (0, 0, 1) :=
        fun s => cB.comp (by fun_prop)
      -- the `B` part integrates to zero in `t`
      have eB : ∀ s, ∫ t in (0:ℝ)..T, fderiv ℝ B (u, s, t) (0, 0, 1) = 0 := by
        intro s
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => B (u, s, t)) (fun t _ => hasDerivAt_thd3 hBd u s t)
          ((cB' s).intervalIntegrable 0 T), hBper, sub_self]
      -- the `A` part is an `s`-derivative
      have hK : ∀ s, HasDerivAt (fun s => ∫ t in (0:ℝ)..T, A (u, s, t))
          (∫ t in (0:ℝ)..T, fderiv ℝ A (u, s, t) (0, 1, 0)) s := by
        intro s
        refine hasDerivAt_intervalIntegral_of_continuous (F := fun s t => A (u, s, t))
          (F' := fun s t => fderiv ℝ A (u, s, t) (0, 1, 0)) (fun s t => hasDerivAt_snd3 hAd u s t)
          (fun s => ?_) ?_ 0 T s
        · exact hA.continuous.comp (by fun_prop)
        · exact cA.comp (by fun_prop)
      have cK : Continuous fun s => ∫ t in (0:ℝ)..T, fderiv ℝ A (u, s, t) (0, 1, 0) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s t => fderiv ℝ A (u, s, t) (0, 1, 0)) (cA.comp (by fun_prop)) 0 T
      have eA : ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, fderiv ℝ A (u, s, t) (0, 1, 0) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => ∫ t in (0:ℝ)..T, A (u, s, t)) (fun s _ => hK s)
          (cK.intervalIntegrable 0 T)]
        simp only [hAper, sub_self]
      have e2 : ∀ s, ∫ t in (0:ℝ)..T, fderiv ℝ f (u, s, t) (1, 0, 0) =
          -∫ t in (0:ℝ)..T, fderiv ℝ A (u, s, t) (0, 1, 0) := by
        intro s
        simp only [e1]
        rw [intervalIntegral.integral_sub (f := fun t => -fderiv ℝ A (u, s, t) (0, 1, 0))
          (g := fun t => fderiv ℝ B (u, s, t) (0, 0, 1)) ((cA' s).neg.intervalIntegrable 0 T)
          ((cB' s).intervalIntegrable 0 T), eB, sub_zero, intervalIntegral.integral_neg]
      simp only [e2, intervalIntegral.integral_neg, eA, neg_zero]
    rw [h3] at h2; exact h2
  have hd : Differentiable ℝ (fun u => ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, f (u, s, t)) :=
    fun u => (key u).differentiableAt
  exact is_const_of_deriv_eq_zero hd (fun u => (key u).deriv) u u'

/-! ### Invariance of the linking integral -/

/-- **Invariance of the Gauss linking integral.** Along a twice continuously differentiable
family `(g₁ u, g₂ u)` of pairs of disjoint `T`-periodic curves in `ℝ × ℝ × ℝ` the Gauss linking
integral does not depend on `u`. -/
theorem gaussLinking_eq_of_smooth_family {g₁ g₂ : ℝ → ℝ → ℝ × ℝ × ℝ} {T : ℝ}
    (h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g₁ p.1 p.2))
    (h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g₂ p.1 p.2))
    (hp₁ : ∀ u s, g₁ u (s + T) = g₁ u s) (hp₂ : ∀ u t, g₂ u (t + T) = g₂ u t)
    (hne : ∀ u s t, g₁ u s ≠ g₂ u t) (u u' : ℝ) :
    gaussLinking T (g₁ u) (g₂ u) = gaussLinking T (g₁ u') (g₂ u') := by
  set X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => g₁ q.1 q.2.1 - g₂ q.1 q.2.2 with hXdef
  have hX : ContDiff ℝ 2 X := by
    refine ContDiff.sub ?_ ?_
    · exact h₁.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    · exact h₂.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have h0 : ∀ q, X q ≠ 0 := fun q => sub_ne_zero.mpr (hne _ _ _)
  have hXd : Differentiable ℝ X := hX.differentiable (by norm_num)
  -- the partial derivatives of `X` in the two curve parameters
  have hs : ∀ u s t, fderiv ℝ X (u, s, t) (0, 1, 0) = deriv (g₁ u) s := by
    intro u s t
    have := (hasDerivAt_snd3 hXd u s t).deriv
    rw [← this]
    show deriv (fun s => g₁ u s - g₂ u t) s = deriv (g₁ u) s
    exact deriv_sub_const _
  have ht : ∀ u s t, fderiv ℝ X (u, s, t) (0, 0, 1) = -deriv (g₂ u) t := by
    intro u s t
    have := (hasDerivAt_thd3 hXd u s t).deriv
    rw [← this]
    show deriv (fun t => g₁ u s - g₂ u t) t = -deriv (g₂ u) t
    rw [deriv_const_sub]
  have hker : ∀ u s t, gaussIntegrand (deriv (g₁ u) s) (deriv (g₂ u) t) (g₁ u s - g₂ u t)
      = -solidAngleForm X (0, 1, 0) (0, 0, 1) (u, s, t) := by
    intro u s t
    rw [solidAngleForm, hs, ht, gaussIntegrand_neg_right, neg_neg]
  -- periodicity
  have hXs : ∀ q, X (q + (0, T, 0)) = X q := by
    intro q; simp [hXdef, hp₁]
  have hXt : ∀ q, X (q + (0, 0, T)) = X q := by
    intro q; simp [hXdef, hp₂]
  have hAper : ∀ u t, solidAngleForm X (0, 0, 1) (1, 0, 0) (u, T, t)
      = solidAngleForm X (0, 0, 1) (1, 0, 0) (u, 0, t) := by
    intro u t
    have e : ((u, T, t) : ℝ × ℝ × ℝ) = (u, 0, t) + (0, T, 0) := by simp
    simp only [solidAngleForm]
    rw [e, fderiv_add_period hXs, hXs]
  have hBper : ∀ u s, solidAngleForm X (1, 0, 0) (0, 1, 0) (u, s, T)
      = solidAngleForm X (1, 0, 0) (0, 1, 0) (u, s, 0) := by
    intro u s
    have e : ((u, s, T) : ℝ × ℝ × ℝ) = (u, s, 0) + (0, 0, T) := by simp
    simp only [solidAngleForm]
    rw [e, fderiv_add_period hXt, hXt]
  have key := integral_const_of_div_eq_zero (contDiff_solidAngleForm hX h0 (0, 1, 0) (0, 0, 1))
    (contDiff_solidAngleForm hX h0 (0, 0, 1) (1, 0, 0))
    (contDiff_solidAngleForm hX h0 (1, 0, 0) (0, 1, 0)) T
    (fun p => solidAngleForm_closed hX h0 (1, 0, 0) (0, 1, 0) (0, 0, 1) p) hAper hBper u u'
  simp only [gaussLinking, hker, intervalIntegral.integral_neg, key]

end GaussLinking
