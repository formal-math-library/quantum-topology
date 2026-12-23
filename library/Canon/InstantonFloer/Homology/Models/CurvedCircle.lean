/-
A connection with the holonomies of a model singular connection that is curved near the link.
-/
import Canon.Lemmas.InstantonFloer.MeridianExists
import Canon.Lemmas.FurtherProofs.SingularModel.Meridian
import Canon.Lemmas.FurtherProofs.SingularModel.PathModel
import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Phase
import Canon.Lemmas.Tangle.FramingClass

/-!
# A curved connection with traceless holonomies

Around the great circle `z₁ = 0` the connection `d + A` of `curvedForm` is the sum of a flat
connection with holonomy of order four and of a multiple of the section of the adjoint bundle that
changes sign around the circle.  Its holonomy around every small disc transverse to the circle has
real part zero, but it is not flat.

## Main results

* `re_holonomyAround_curvedForm`: the holonomies have real part zero.
* `exists_curved_near_circle`: a link of three circles with an arc between two of them has a
  connection with the holonomies of a model singular connection that is curved near the third
  circle.
-/

open scoped Quaternion ContDiff Topology Real Manifold
open Metric Filter FurtherProofs.SingularModel StatementNotions.HolomorphicVolumeForm

noncomputable section

namespace SingularInstanton

namespace HomologySanity

/-! ### The number of turns around a simple zero -/

/-- A function on the disc that vanishes at the centre only, where its differential is injective,
turns once around zero along the boundary circle. -/
theorem log_sub_of_simple_zero {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ ∞ f)
    (h0 : f 0 = 0) (hinj : ∀ y, fderiv ℝ f 0 y = 0 → y = 0)
    (hne : ∀ y, ‖y‖ ≤ 1 → y ≠ 0 → f y ≠ 0) {Λ : ℝ → ℂ} (hΛ : Continuous Λ)
    (hexp : ∀ τ, Complex.exp (Λ τ) = f (circlePoint τ)) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ Λ (2 * π) - Λ 0 = σ * (2 * π) * Complex.I := by
  obtain ⟨a, σ, κ, hσ, hκ, happ⟩ := exists_circle_approx hinj
  refine ⟨σ, hσ, ?_⟩
  have ha : a ≠ 0 := fun e => by
    have h1 := (norm_nonneg _).trans (happ 0)
    rw [e, norm_zero] at hκ
    linarith
  -- a small circle
  have hη : 0 < (‖a‖ - κ) / 2 := by linarith
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hf.differentiable (by simp) 0).hasFDerivAt.isLittleO.def hη)
  set r := min (ρ / 2) 1 with hr
  have hr0 : 0 < r := lt_min (by linarith) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hnorm : ∀ {s : ℝ}, 0 < s → ∀ τ, ‖s • circlePoint τ‖ = s := fun hs τ => by
    rw [norm_smul, norm_circlePoint, mul_one, Real.norm_eq_abs, abs_of_pos hs]
  set E : ℝ → ℂ := fun τ => r * a * Complex.exp (((σ * τ : ℝ) : ℂ) * Complex.I) with hE
  have hra : (r : ℂ) * a ≠ 0 := mul_ne_zero (by exact_mod_cast hr0.ne') ha
  have hE0 : ∀ τ, E τ ≠ 0 := fun τ => mul_ne_zero hra (Complex.exp_ne_zero _)
  have hEn : ∀ τ, ‖E τ‖ = r * ‖a‖ := fun τ => by
    simp only [hE, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr0]
  have hnear : ∀ τ, ‖f (r • circlePoint τ) - E τ‖ < r * ‖a‖ := fun τ => by
    have h1 := hball (r • circlePoint τ) (by
      rw [mem_ball_zero_iff, hnorm hr0]
      exact (min_le_left _ _).trans_lt (by linarith))
    simp only [sub_zero, h0, hnorm hr0, map_smul] at h1
    have h2 := happ τ
    set L := fderiv ℝ f 0 (circlePoint τ)
    have e : E τ = r • (a * Complex.exp (((σ * τ : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.real_smul, ← mul_assoc]
    calc ‖f (r • circlePoint τ) - E τ‖
        ≤ ‖f (r • circlePoint τ) - r • L‖ + ‖r • L - E τ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (‖a‖ - κ) / 2 * r + r * κ := by
          refine add_le_add h1 ?_
          rw [e, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
          exact mul_le_mul_of_nonneg_left h2 hr0.le
      _ < r * ‖a‖ := by nlinarith
  -- the logarithms on the circles between the small one and the boundary
  have hclamp : ∀ s : ℝ, 0 < max r (min s 1) ∧ max r (min s 1) ≤ 1 := fun s =>
    ⟨hr0.trans_le (le_max_left _ _), max_le hr1 (min_le_right _ _)⟩
  have hcp : Continuous circlePoint := contDiff_circlePoint.continuous
  have hper : ∀ τ, circlePoint (τ + 2 * π) = circlePoint τ := fun τ => by
    simp only [circlePoint, Real.cos_add_two_pi, Real.sin_add_two_pi]
  obtain ⟨M, hM, hMf⟩ := exists_log (A := ℝ × ℝ)
    (f := fun p => f (max r (min p.1 1) • circlePoint p.2))
    (hf.continuous.comp (by fun_prop)) fun p => hne _
      (by rw [hnorm (hclamp _).1]; exact (hclamp _).2) fun e => by
        have := hnorm (hclamp p.1).1 p.2
        rw [e, norm_zero] at this
        exact (hclamp p.1).1.ne this
  have hjump : M (1, 0 + 2 * π) - M (1, 0) = M (r, 0 + 2 * π) - M (r, 0) :=
    sub_eq_sub_of_exp_eq (L := fun p : ℝ × ℝ => M (p.1, p.2 + 2 * π)) (M := M)
      (by fun_prop) hM (fun p => by simp only [hMf, hper]) (1, 0) (r, 0)
  have hone : Λ (2 * π) - M (1, 2 * π) = Λ 0 - M (1, 0) :=
    sub_eq_sub_of_exp_eq hΛ (M := fun τ => M (1, τ)) (by fun_prop)
      (fun τ => by simp only [hMf, hexp, min_self, max_eq_right hr1, one_smul]) _ _
  set q : ℝ → ℂ := fun τ => f (r • circlePoint τ) / E τ with hq
  have hslit : ∀ τ, q τ ∈ Complex.slitPlane := fun τ => by
    refine Or.inl ?_
    have h1 : ‖q τ - 1‖ < 1 := by
      rw [hq, div_sub_one (hE0 τ), norm_div, hEn, div_lt_one (mul_pos hr0 (norm_pos_iff.2 ha))]
      exact hnear τ
    have h2 := (Complex.abs_re_le_norm (q τ - 1)).trans_lt h1
    rw [abs_lt, Complex.sub_re, Complex.one_re] at h2
    linarith
  have hqc : Continuous q := (hf.continuous.comp (by fun_prop)).div
    (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))) hE0
  have hsmall : Complex.log (r * a) + ((σ * (2 * π) : ℝ) : ℂ) * Complex.I +
      Complex.log (q (2 * π)) - M (r, 2 * π) =
        Complex.log (r * a) + ((σ * 0 : ℝ) : ℂ) * Complex.I + Complex.log (q 0) - M (r, 0) :=
    sub_eq_sub_of_exp_eq (L := fun τ : ℝ => Complex.log (r * a) +
      ((σ * τ : ℝ) : ℂ) * Complex.I + Complex.log (q τ)) (M := fun τ => M (r, τ))
      ((continuous_const.add (by fun_prop)).add
        (continuous_iff_continuousAt.2 fun τ => (hqc.continuousAt).clog (hslit τ))) (by fun_prop)
      (fun τ => by
        have h1 : min r 1 = r := min_eq_left hr1
        rw [hMf, Complex.exp_add, Complex.exp_add, Complex.exp_log hra,
          Complex.exp_log (Complex.slitPlane_ne_zero (hslit τ)), h1, max_self, hq]
        exact mul_div_cancel₀ _ (hE0 τ)) _ _
  have hqper : q (2 * π) = q 0 := by
    have h1 : circlePoint (2 * π) = circlePoint 0 := by simpa using hper 0
    have h2 : Complex.exp (((σ * (2 * π) : ℝ) : ℂ) * Complex.I) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨σ, by push_cast; ring⟩
    simp only [hq, hE, h1, h2, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [hqper] at hsmall
  simp only [zero_add] at hjump
  push_cast at hsmall
  linear_combination hone + hjump - hsmall

/-! ### The connection around the circle -/

/-- The connection form on the complement of the great circle `z₁ = 0`: the sum of the flat form
`i d(arg z₁) / 4` and of the first left-invariant 1-form times `(|z₁| + conj z₁) j`. -/
def curvedForm : Form := fun a x =>
  ((coordOne (x * imUnit a) / coordOne x).im / 4) • imUnit 0 +
    (imUnit a).imI • ((‖coordOne x‖ + (coordOne x).re) • imUnit 1 - (coordOne x).im • imUnit 2)

/-- The form has imaginary values. -/
theorem re_curvedForm (a : Fin 3) (x : ℍ[ℝ]) : (curvedForm a x).re = 0 := by
  simp [curvedForm, re_imUnit]

/-- The form is smooth off the circle. -/
theorem contDiffAt_curvedForm {x : ℍ[ℝ]} (hx : coordOne x ≠ 0) (a : Fin 3) :
    ContDiffAt ℝ ∞ (curvedForm a) x := by
  have h1 : ContDiffAt ℝ ∞ coordOne x := coordOne.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun y : ℍ[ℝ] => coordOne (y * imUnit a)) x :=
    (coordOne.contDiff.comp (contDiff_id.mul contDiff_const)).contDiffAt
  have hre : ContDiffAt ℝ ∞ (fun y => (coordOne y).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x h1
  have him : ContDiffAt ℝ ∞ (fun y => (coordOne y).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x h1
  have hdiv : ContDiffAt ℝ ∞ (fun y => (coordOne (y * imUnit a) / coordOne y).im / 4) x :=
    (Complex.imCLM.contDiff.contDiffAt.comp x (h2.mul (h1.inv hx))).div_const 4
  exact (hdiv.smul contDiffAt_const).add (ContDiffAt.const_smul _
    ((((h1.norm ℝ hx).add hre).smul contDiffAt_const).sub (him.smul contDiffAt_const)))

/-- The form on the velocity of a curve on the sphere. -/
theorem alongCurve_curvedForm {c : ℝ → ℍ[ℝ]} {c' : ℍ[ℝ]} {τ : ℝ} (hd : HasDerivAt c c' τ)
    (hn : ∀ t, ‖c t‖ = 1) : alongCurve curvedForm c τ =
      ((coordOne c' / coordOne (c τ)).im / 4) • imUnit 0 + (star (c τ) * c').imI •
        ((‖coordOne (c τ)‖ + (coordOne (c τ)).re) • imUnit 1 -
          (coordOne (c τ)).im • imUnit 2) := by
  let L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
    { toFun := fun v => ((coordOne v / coordOne (c τ)).im / 4) • imUnit 0 +
        (star (c τ) * v).imI • ((‖coordOne (c τ)‖ + (coordOne (c τ)).re) • imUnit 1 -
          (coordOne (c τ)).im • imUnit 2)
      map_add' := fun v w => by
        simp only [map_add, add_div, Complex.add_im, mul_add, Quaternion.imI_add, add_smul]
        abel
      map_smul' := fun r v => by
        simp only [map_smul, Complex.real_smul, mul_div_assoc, Complex.im_ofReal_mul,
          mul_smul_comm, Quaternion.imI_smul, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  refine alongCurve_eq_clm hd (.of_forall hn) (L := L) fun a => ?_
  show curvedForm a (c τ) = ((coordOne (c τ * imUnit a) / coordOne (c τ)).im / 4) • imUnit 0 +
    (star (c τ) * (c τ * imUnit a)).imI • _
  rw [← mul_assoc, star_mul_of_norm_eq_one (hn τ), one_mul]
  rfl

/-- The section `(|z| + conj z) j` is carried to a real multiple of `j` by the square root of the
direction of `z`. -/
theorem turn_mul_imUnit_one {z l : ℂ} (hz : Complex.exp l = z) {r : ℝ}
    (hr : r = l.im / (2 * π)) :
    (2 * ‖z‖ * Real.cos (l.im / 2)) • (quarterTurn (imUnit 0) r * imUnit 1) =
      ((‖z‖ + z.re) • imUnit 1 - z.im • imUnit 2) * quarterTurn (imUnit 0) r := by
  have hang : π / 2 * r = l.im / 4 := by
    rw [hr]
    field_simp
    ring
  have hn : ‖z‖ = Real.exp l.re := by rw [← hz, Complex.norm_exp]
  have hre : z.re = ‖z‖ * Real.cos l.im := by rw [hn, ← hz, Complex.exp_re]
  have him : z.im = ‖z‖ * Real.sin l.im := by rw [hn, ← hz, Complex.exp_im]
  set C := Real.cos (l.im / 4) with hC
  set S := Real.sin (l.im / 4) with hS
  have h1 : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have h2 : Real.cos (l.im / 2) = C ^ 2 - S ^ 2 := by
    rw [show l.im / 2 = 2 * (l.im / 4) by ring, Real.cos_two_mul']
  have h3 : Real.sin (l.im / 2) = 2 * S * C := by
    rw [show l.im / 2 = 2 * (l.im / 4) by ring, Real.sin_two_mul]
  have h4 : Real.cos l.im = (C ^ 2 - S ^ 2) ^ 2 - (2 * S * C) ^ 2 := by
    rw [← h2, ← h3, ← Real.cos_two_mul', show 2 * (l.im / 2) = l.im by ring]
  have h5 : Real.sin l.im = 2 * (2 * S * C) * (C ^ 2 - S ^ 2) := by
    rw [← h2, ← h3, ← Real.sin_two_mul, show 2 * (l.im / 2) = l.im by ring]
  rw [quarterTurn, hang, ← hC, ← hS, hre, him, h2, h4, h5]
  ext
  · simp [Quaternion.re_mul, imUnit_coords, re_imUnit]
  · simp [Quaternion.imI_mul, imUnit_coords, re_imUnit]
  · simp [Quaternion.imJ_mul, imUnit_coords, re_imUnit]
    linear_combination (-‖z‖ * C * (C ^ 2 - 3 * S ^ 2 - 1)) * h1
  · simp [Quaternion.imK_mul, imUnit_coords, re_imUnit]
    linear_combination (-‖z‖ * S * (S ^ 2 - 3 * C ^ 2 - 1)) * h1

/-- The identity of the equation of parallel transport for a product of three factors. -/
theorem solution_identity {a X q J r s : ℍ[ℝ]} (h : q * J = X * q) :
    (-a * q * r + q * (-J * r)) * s = -(a + X) * (q * r * s) := by
  have h' : q * (-J * r) = -(X * q * r) := by
    rw [← h]
    noncomm_ring
  rw [h']
  noncomm_ring

/-- Along a closed curve that turns once around the great circle the holonomy has real part
zero. -/
theorem re_holonomyAround_curvedForm {c : ℝ → ℍ[ℝ]} (hc : ContDiff ℝ ∞ c) (hn : ∀ τ, ‖c τ‖ = 1)
    {l : ℝ → ℂ} (hl : ContDiff ℝ ∞ l) (hexp : ∀ τ, Complex.exp (l τ) = coordOne (c τ)) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hturn : l (2 * π) - l 0 = σ * (2 * π) * Complex.I) :
    (holonomyAround curvedForm c).re = 0 := by
  have hcd : ∀ τ, HasDerivAt c (deriv c τ) τ := fun τ => (hc.differentiable (by simp) τ).hasDerivAt
  have hld : ∀ τ, HasDerivAt l (deriv l τ) τ := fun τ => (hl.differentiable (by simp) τ).hasDerivAt
  have hdiv : ∀ τ, coordOne (deriv c τ) / coordOne (c τ) = deriv l τ := fun τ => by
    have h1 := (hld τ).cexp.unique ((coordOne.hasFDerivAt.comp_hasDerivAt τ
      (hcd τ)).congr_of_eventuallyEq (.of_forall hexp))
    rw [← h1, hexp, mul_div_cancel_left₀]
    exact hexp τ ▸ Complex.exp_ne_zero _
  have hlc : Continuous (deriv l) := hl.continuous_deriv (by simp)
  have hcc : Continuous (deriv c) := hc.continuous_deriv (by simp)
  -- the angle of the flat part and of the rotating part
  set p : ℝ → ℝ := fun τ => (l τ).im / (2 * π) with hp
  have hpd : ∀ τ, HasDerivAt p ((deriv l τ).im / (2 * π)) τ := fun τ =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hld τ)).div_const _
  set g : ℝ → ℝ := fun τ => 2 / π * ((star (c τ) * deriv c τ).imI *
    (2 * ‖coordOne (c τ)‖ * Real.cos ((l τ).im / 2))) with hg
  have hgc : Continuous g := by
    have h1 := hc.continuous
    have h2 := hl.continuous
    have h3 : Continuous fun τ => (star (c τ) * deriv c τ).imI :=
      Quaternion.continuous_imI.comp ((continuous_star.comp h1).mul hcc)
    have h4 := Complex.continuous_im.comp h2
    exact continuous_const.mul (h3.mul ((continuous_const.mul
      (coordOne.continuous.comp h1).norm).mul (Real.continuous_cos.comp (h4.div_const 2))))
  set ψ : ℝ → ℝ := fun τ => ∫ s in (0 : ℝ)..τ, g s with hψ
  have hψd : ∀ τ, HasDerivAt ψ (g τ) τ := fun τ => (hgc.integral_hasStrictDerivAt 0 τ).hasDerivAt
  have halong : ∀ τ, alongCurve curvedForm c τ = ((deriv l τ).im / 4) • imUnit 0 +
      (star (c τ) * deriv c τ).imI • ((‖coordOne (c τ)‖ + (coordOne (c τ)).re) • imUnit 1 -
        (coordOne (c τ)).im • imUnit 2) := fun τ => by
    rw [alongCurve_curvedForm (hcd τ) hn, hdiv]
  have hcont : Continuous (alongCurve curvedForm c) := by
    rw [funext halong]
    have h1 := hc.continuous
    have h3 : Continuous fun τ => (star (c τ) * deriv c τ).imI :=
      Quaternion.continuous_imI.comp ((continuous_star.comp h1).mul hcc)
    have h4 := coordOne.continuous.comp h1
    exact (((Complex.continuous_im.comp hlc).div_const 4).smul continuous_const).add
      (h3.smul (((h4.norm.add (Complex.continuous_re.comp h4)).smul continuous_const).sub
        ((Complex.continuous_im.comp h4).smul continuous_const)))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 (2 * π))
    hcont.continuousOn
  set Q : ℝ → ℍ[ℝ] := fun τ => quarterTurn (imUnit 0) (p τ) with hQ
  have hu := holonomyAround_eq_of_solution (A := curvedForm) (c := c) (K := K)
    (fun τ hτ => hK τ (Set.Ico_subset_Icc_self hτ))
    (u := fun τ => Q τ * quarterTurn (imUnit 1) (ψ τ) * quarterTurn (imUnit 0) (-p 0))
    (by
      have h1 : ψ 0 = 0 := intervalIntegral.integral_same
      simp only [hQ, h1, quarterTurn_zero, mul_one, quarterTurn_mul, add_neg_cancel])
    fun τ => by
      refine (((hasDerivAt_quarterTurn 0 (hpd τ)).mul (hasDerivAt_quarterTurn 1 (hψd τ))).mul_const
        _).congr_deriv ?_
      have h1 := turn_mul_imUnit_one (hexp τ) (r := p τ) rfl
      have h2 : Q τ * ((π / 2 * g τ) • imUnit 1) = ((star (c τ) * deriv c τ).imI •
          ((‖coordOne (c τ)‖ + (coordOne (c τ)).re) • imUnit 1 -
            (coordOne (c τ)).im • imUnit 2)) * Q τ := by
        rw [smul_mul_assoc, ← h1, smul_smul, mul_smul_comm]
        congr 1
        simp only [hg]
        field_simp
      have h3 : π / 2 * ((deriv l τ).im / (2 * π)) = (deriv l τ).im / 4 := by
        field_simp
        ring
      rw [halong, h3]
      exact solution_identity h2
  have hp1 : p (2 * π) - p 0 = σ := by
    have h1 := congrArg Complex.im hturn
    simp at h1
    simp only [hp]
    field_simp
    linarith
  rw [hu, re_mul_comm, ← mul_assoc, quarterTurn_mul, re_mul_comm, re_quarterTurn_mul,
    neg_add_eq_sub, hp1]
  rcases hσ with rfl | rfl <;> simp

/-- A smooth disc in the sphere that is transverse to the great circle `z₁ = 0` at its centre and
does not meet it elsewhere has a holonomy of real part zero. -/
theorem re_holonomyAround_disc {δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} (hδ : ContDiff ℝ ∞ δ)
    (hn : ∀ y, ‖y‖ ≤ 1 → ‖δ y‖ = 1) (hne : ∀ y, ‖y‖ ≤ 1 → y ≠ 0 → coordOne (δ y) ≠ 0) {t : ℝ}
    (h0 : δ 0 = toQuaternion (greatCircle 1 t))
    (hind : LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
      fderiv ℝ δ 0 (EuclideanSpace.single 1 1), toQuaternion (deriv (greatCircle 1) t)]) :
    (holonomyAround curvedForm fun τ => δ !₂[Real.cos τ, Real.sin τ]).re = 0 := by
  have hcs := Real.sin_sq_add_cos_sq t
  have hd := hδ.differentiable (by simp) 0
  have hf : ContDiff ℝ ∞ fun y => coordOne (δ y) := coordOne.contDiff.comp hδ
  have hfd : ∀ y, fderiv ℝ (fun y => coordOne (δ y)) 0 y = coordOne (fderiv ℝ δ 0 y) := fun y =>
    DFunLike.congr_fun (coordOne.hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv y
  have hz0 : ∀ τ, coordOne (δ (circlePoint τ)) ≠ 0 := fun τ =>
    hne _ (norm_circlePoint τ).le fun e => by simpa [e] using norm_circlePoint τ
  obtain ⟨l, hl, -, hexp⟩ := TangleB.Curve.exists_contDiff_log
    (hf.comp contDiff_circlePoint) hz0
  have hexp' : ∀ τ, Complex.exp (Complex.log (coordOne (δ (circlePoint 0))) + l τ) =
      coordOne (δ (circlePoint τ)) := fun τ => by
    rw [Complex.exp_add, Complex.exp_log (hz0 0)]
    exact (hexp τ).symm
  obtain ⟨σ, hσ, hturn⟩ := log_sub_of_simple_zero hf
    (by rw [h0]; exact coordOne_greatCircle_one t) (fun y hy => by
      rw [hfd] at hy
      have hR : (fderiv ℝ δ 0 y).re = 0 := congrArg Complex.re hy
      have hI : (fderiv ℝ δ 0 y).imI = 0 := congrArg Complex.im hy
      have horth := inner_fderiv_eq_zero hd (by
        filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos] with z hz
        exact hn z (mem_closedBall_zero_iff.1 hz)) y
      rw [h0, inner_eq_components] at horth
      have ho : Real.cos t * (fderiv ℝ δ 0 y).imJ + Real.sin t * (fderiv ℝ δ 0 y).imK = 0 := by
        simpa [toQuaternion, greatCircle] using horth
      rw [(hasDerivAt_greatCircle_one t).deriv] at hind
      refine eq_zero_of_linearIndependent hind
        (l := -(Real.sin t * (fderiv ℝ δ 0 y).imJ) + Real.cos t * (fderiv ℝ δ 0 y).imK) ?_
      ext <;> simp [toQuaternion_coords, hR, hI]
      · linear_combination (-(fderiv ℝ δ 0 y).imJ) * hcs + Real.cos t * ho
      · linear_combination (-(fderiv ℝ δ 0 y).imK) * hcs + Real.sin t * ho)
    hne (continuous_const.add hl.continuous) hexp'
  exact re_holonomyAround_curvedForm (hδ.comp contDiff_circlePoint)
    (fun τ => hn _ (norm_circlePoint τ).le) (contDiff_const.add hl) hexp' hσ hturn

/-! ### The curvature -/

/-- The frame derivatives of a function with values in the line of `i` have no component
along `j`. -/
theorem imJ_frameDeriv (a : Fin 3) {f : ℍ[ℝ] → ℍ[ℝ]} (hf : ∀ y, (f y).imJ = 0) (x : ℍ[ℝ]) :
    (frameDeriv a f x).imJ = 0 := by
  rw [frameDeriv]
  by_cases h : DifferentiableAt ℝ
    (fun s : ℝ => f (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))) 0
  · have h1 := coordTwo.hasFDerivAt.comp_hasDerivAt 0 h.hasDerivAt
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1
    exact h2.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s => hf _))
  · rw [deriv_zero_of_not_differentiableAt h]
    rfl

/-- The form is not flat where `z₁` is positive. -/
theorem curvatureForm_curvedForm_ne_zero {x : ℍ[ℝ]} (hre : 0 < (coordOne x).re) :
    curvatureForm curvedForm 0 x ≠ 0 := by
  intro h
  have h1 : ∀ y, curvedForm 1 y = ((coordOne (y * imUnit 1) / coordOne y).im / 4) • imUnit 0 :=
    fun y => by simp [curvedForm, imUnit_coords]
  have h2 : ∀ y, curvedForm 2 y = ((coordOne (y * imUnit 2) / coordOne y).im / 4) • imUnit 0 :=
    fun y => by simp [curvedForm, imUnit_coords]
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have h4 := imJ_frameDeriv 1 (f := curvedForm 2) (fun y => by simp [h2, imUnit_coords]) x
  have h5 := imJ_frameDeriv 2 (f := curvedForm 1) (fun y => by simp [h1, imUnit_coords]) x
  have h6 : ⁅curvedForm 1 x, curvedForm 2 x⁆ = 0 := by
    rw [h1, h2, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm, sub_self]
  have h7 : (curvedForm 0 x).imJ = ‖coordOne x‖ + (coordOne x).re := by
    simp [curvedForm, imUnit_coords]
  change (frameDeriv 1 (curvedForm 2) x - frameDeriv 2 (curvedForm 1) x -
    (2 : ℝ) • curvedForm 0 x + ⁅curvedForm 1 x, curvedForm 2 x⁆).imJ = 0 at h3
  simp only [h6, add_zero, Quaternion.imJ_sub, Quaternion.imJ_smul, h4, h5, h7, smul_eq_mul] at h3
  linarith [norm_nonneg (coordOne x)]

/-! ### The link of three circles -/

/-- The smooth function of `|z₁|` that is `1` up to the distance `r` and `0` from the distance
`2 r` on. -/
def circleBump (r : ℝ) (x : ℍ[ℝ]) : ℝ := Real.smoothTransition (2 - ‖coordOne x‖ ^ 2 / r ^ 2)

/-- The function is smooth. -/
theorem contDiff_circleBump (r : ℝ) : ContDiff ℝ ∞ (circleBump r) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((coordOne.contDiff.norm_sq ℝ).div_const _))

/-- Near the circle the function is `1`. -/
theorem circleBump_of_le {r : ℝ} (hr : 0 < r) {x : ℍ[ℝ]} (hx : ‖coordOne x‖ ≤ r) :
    circleBump r x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : ‖coordOne x‖ ^ 2 / r ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  linarith

/-- Away from the circle the function is `0`. -/
theorem circleBump_of_ge {r : ℝ} (hr : 0 < r) {x : ℍ[ℝ]} (hx : 2 * r ≤ ‖coordOne x‖) :
    circleBump r x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 2 ≤ ‖coordOne x‖ ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The first coordinate is at most the norm. -/
theorem norm_coordOne_le (x : ℍ[ℝ]) : ‖coordOne x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (by nlinarith [norm_sq_eq_coord x, sq_nonneg ‖coordTwo x‖]) (norm_nonneg x)

/-- The connection that is `A` away from the circle and `curvedForm` near it. -/
def joinedForm (A : Form) (r : ℝ) : Form := fun a x =>
  A a x + circleBump r x • (curvedForm a x - A a x)

/-- The points of the first great circle have first coordinate of norm one. -/
theorem norm_coordOne_greatCircle_zero (s : ℝ) :
    ‖coordOne (toQuaternion (greatCircle 0 s))‖ = 1 := by
  rw [coordOne_greatCircle_zero]
  simp [Complex.norm_def, Complex.normSq_apply, ← sq]

/-- A meridian disk of the first great circle keeps a distance from the second one. -/
theorem exists_pos_le_norm_coordOne {t : ℝ} {v : TangentSpace (𝓡 3) (greatLink 0 t)}
    (D : MeridianDisk greatLink 0 t v) :
    ∃ r > 0, 4 * r ≤ 1 ∧ ∀ z, ‖z‖ ≤ 1 → 4 * r ≤ ‖coordOne (diskMap D z)‖ := by
  have hD : ∀ z : ℂ, ‖z‖ ≤ 1 → coordOne (diskMap D z) ≠ 0 := fun z hz e => by
    obtain ⟨s, hs⟩ := (exists_eq_greatCircle_one_iff (norm_diskMap D z)).2 e
    obtain rfl := D.eq_zero_of_apply_eq hz (j := 1) (s := s)
      (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective hs))
    have h1 := norm_coordOne_greatCircle_zero t
    rw [show toQuaternion (greatCircle 0 t) = diskMap D 0 from congrArg
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion p) D.apply_zero.symm,
      e, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩
    ((coordOne.continuous.comp (contDiff_diskMap D).continuous).norm).continuousOn
  have hpos : 0 < ‖coordOne (diskMap D z)‖ := norm_pos_iff.2 (hD z (mem_closedBall_zero_iff.1 hz))
  refine ⟨min 1 ‖coordOne (diskMap D z)‖ / 4, by positivity, ?_, fun y hy => ?_⟩ <;>
    rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (hmin (mem_closedBall_zero_iff.2 hy))

/-- Near the circle the joined connection is curved. -/
theorem joinedForm_of_le (A : Form) {r : ℝ} (hr : 0 < r) {x : ℍ[ℝ]} (hx : ‖coordOne x‖ ≤ r)
    (a : Fin 3) : joinedForm A r a x = curvedForm a x := by
  rw [joinedForm, circleBump_of_le hr hx, one_smul, add_sub_cancel]

/-- Away from the circle the joined connection is the given one. -/
theorem joinedForm_of_ge (A : Form) {r : ℝ} (hr : 0 < r) {x : ℍ[ℝ]} (hx : 2 * r ≤ ‖coordOne x‖)
    (a : Fin 3) : joinedForm A r a x = A a x := by
  rw [joinedForm, circleBump_of_ge hr hx, zero_smul, add_zero]

/-- The joined connection is smooth where the given one is, off the circle. -/
theorem smoothOn_joinedForm {A : Form} (r : ℝ) {V : Set ℍ[ℝ]} (hA : ∀ a, SmoothOn (A a) V)
    (hV : ∀ x ∈ V, coordOne x ≠ 0) (a : Fin 3) : SmoothOn (joinedForm A r a) V := fun y hy => by
  have hy' : ‖y‖⁻¹ • y ∈ V := hy
  have hy0 : y ≠ 0 := fun e => hV _ hy' (by simp [e])
  have hn : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y :=
    ((contDiffAt_norm ℝ hy0).inv (norm_ne_zero_iff.2 hy0)).smul contDiffAt_id
  exact (hA a y hy).add (((contDiff_circleBump r).contDiffAt.comp y hn).contDiffWithinAt.smul
    ((ContDiffAt.comp (g := curvedForm a) (f := fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y
      (contDiffAt_curvedForm (hV _ hy') a) hn).contDiffWithinAt.sub (hA a y hy)))

/-- A link of three circles with an arc between two of them has a connection that has the
holonomies of a model singular connection around all small discs and is curved arbitrarily near
the third circle. -/
theorem exists_curved_near_circle :
    ∃ (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3) (A : Form),
      ((∀ a, SmoothOn (A a) Γ.complement) ∧ (∀ a, ∀ x ∈ Γ.complement, (A a x).re = 0) ∧
        ∃ ε > 0, ∀ δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ], ContDiff ℝ ∞ δ →
          (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖δ y‖ = 1 ∧ δ y ∈ thickening ε Γ.singularSet ∧ (y ≠ 0 → δ y ∉ Γ.singularSet)) →
          (∀ i t, δ 0 = toQuaternion (Γ.link i t) →
            LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
              fderiv ℝ δ 0 (EuclideanSpace.single 1 1),
              toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) t)] →
            (holonomyAround A fun τ => δ !₂[Real.cos τ, Real.sin τ]).re = 0) ∧
          ∀ s ∈ Set.Ioo (0 : ℝ) 1, δ 0 = toQuaternion (Γ.arcCoe s) →
            LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
              fderiv ℝ δ 0 (EuclideanSpace.single 1 1), toQuaternion (deriv Γ.arcCoe s)] →
            holonomyAround A (fun τ => δ !₂[Real.cos τ, Real.sin τ]) = -1) ∧
      ∀ ε > 0, ∃ x ∈ Γ.complement ∩ thickening ε Γ.singularSet, curvatureForm A 0 x ≠ 0 := by
  obtain ⟨v, ⟨D⟩⟩ := exists_nonempty_meridianDisk greatLink 0 0
  obtain ⟨A, hsm, hre, ε, hε, -, hhol⟩ := exists_isSingularModel D
  obtain ⟨r, hr, hr1, hdisk⟩ := exists_pos_le_norm_coordOne D
  have hcircle : ∀ s, toQuaternion (greatCircle 1 s) ∈ D.arcLink.singularSet := fun s =>
    (mem_singularSet_arcLink D).2 (Or.inl ⟨1, s, rfl⟩)
  have hsing : ∀ x ∈ D.arcLink.singularSet, coordOne x = 0 ∨ 4 * r ≤ ‖coordOne x‖ := fun x hx => by
    rcases (mem_singularSet_arcLink D).1 hx with ⟨j, s, rfl⟩ | ⟨z, rfl, hz⟩
    · fin_cases j
      · exact Or.inr (hr1.trans (norm_coordOne_greatCircle_zero s).ge)
      · exact Or.inl rfl
    · refine Or.inr (hdisk z ?_)
      rcases hz with hz | ⟨h1, h2, h3⟩
      · exact hz.le
      · rwa [show z = (z.re : ℂ) from Complex.ext rfl h1, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg h2]
  have hne : ∀ x, ‖x‖ = 1 → x ∉ D.arcLink.singularSet → coordOne x ≠ 0 := fun x hx hx' e => by
    obtain ⟨s, rfl⟩ := (exists_eq_greatCircle_one_iff hx).2 e
    exact hx' (hcircle s)
  refine ⟨D.arcLink, joinedForm A r, ⟨smoothOn_joinedForm r hsm fun x hx => hne x hx.1 hx.2,
    fun a x hx => ?_, min ε r, lt_min hε hr, fun δ hδ hball => ?_⟩, fun η hη => ?_⟩
  · simp [joinedForm, re_curvedForm, hre a x hx]
  · have hcp : ∀ τ : ℝ, !₂[Real.cos τ, Real.sin τ] ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun τ =>
      mem_closedBall_zero_iff.2 (norm_circlePoint τ).le
    have h0m : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
    -- the disc stays on one side
    have hdich : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖coordOne (δ y)‖ < r ∨ 3 * r < ‖coordOne (δ y)‖ := fun y hy => by
      obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 (hball y hy).2.1
      have h1 : ‖coordOne (δ y) - coordOne z‖ < r := by
        rw [← map_sub]
        exact ((norm_coordOne_le _).trans_eq (dist_eq_norm _ _).symm).trans_lt
          (hd.trans_le (min_le_right _ _))
      rcases hsing z hz with h | h
      · exact Or.inl (by rwa [h, sub_zero] at h1)
      · refine Or.inr ?_
        have := norm_sub_norm_le (coordOne z) (coordOne (δ y))
        rw [norm_sub_rev] at this
        linarith
    have hcont : ContinuousOn (fun y => ‖coordOne (δ y)‖) (closedBall 0 1) :=
      (coordOne.continuous.comp hδ.continuous).norm.continuousOn
    have hpre := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
    have hmid : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖coordOne (δ y)‖ ≠ 2 * r :=
      fun y hy e => by rcases hdich y hy with h | h <;> linarith
    rcases hdich 0 h0m with h0 | h0
    · have hnear : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖coordOne (δ y)‖ ≤ r :=
        fun y hy => by
          refine ((hdich y hy).resolve_right fun h => ?_).le
          obtain ⟨w, hw, e⟩ := hpre.intermediate_value h0m hy hcont
            (show 2 * r ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
          exact hmid w hw e
      refine ⟨fun i t hi hind => ?_, fun s hs hi => ?_⟩
      · rw [holonomyAround_congr fun τ => alongCurve_congr fun a =>
          joinedForm_of_le A hr (hnear _ (hcp τ)) a]
        revert hi hind
        refine Fin.lastCases ?_ (fun j => ?_) i
        · intro hi
          rw [hi, D.arcLink_link_last] at h0
          have := hdisk _ (Complex.norm_exp_ofReal_mul_I t).le
          exact absurd (this.trans_lt h0) (by linarith)
        · rw [D.arcLink_link_castSucc]
          fin_cases j
          · intro hi
            rw [hi] at h0
            exact absurd ((norm_coordOne_greatCircle_zero t).symm.trans_lt h0) (by linarith)
          · exact fun hi hind => re_holonomyAround_disc hδ
              (fun y hy => (hball y (mem_closedBall_zero_iff.2 hy)).1)
              (fun y hy hy0 => hne _ (hball y (mem_closedBall_zero_iff.2 hy)).1
                ((hball y (mem_closedBall_zero_iff.2 hy)).2.2 hy0)) hi hind
      · rw [hi] at h0
        have := hdisk (s : ℂ) (by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
          exact hs.2.le)
        exact absurd (this.trans_lt h0) (by linarith)
    · have hfar : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, 2 * r ≤ ‖coordOne (δ y)‖ :=
        fun y hy => by
          refine (lt_of_lt_of_le ?_ ((hdich y hy).resolve_left fun h => ?_).le).le
          · linarith
          · obtain ⟨w, hw, e⟩ := hpre.intermediate_value hy h0m hcont
              (show 2 * r ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
            exact hmid w hw e
      rw [holonomyAround_congr fun τ => alongCurve_congr fun a =>
        joinedForm_of_ge A hr (hfar _ (hcp τ)) a]
      exact hhol δ hδ fun y hy => ⟨(hball y hy).1,
        thickening_mono (min_le_left _ _) _ (hball y hy).2.1, (hball y hy).2.2⟩
  · set x : ℝ → ℍ[ℝ] := fun θ => Real.sin θ • (1 : ℍ[ℝ]) + Real.cos θ • imUnit 1 with hx
    have hxc : Continuous x := by fun_prop
    have hcoord : ∀ θ, coordOne (x θ) = (Real.sin θ : ℂ) := fun θ => by
      apply Complex.ext <;>
        simp [hx, coordOne_apply, imUnit_coords, re_imUnit, -Complex.ofReal_sin]
    have hx0 : x 0 = toQuaternion (greatCircle 1 0) := by
      ext <;> simp [hx, toQuaternion, greatCircle, imUnit_coords, re_imUnit]
    have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), x θ ∈ thickening η D.arcLink.singularSet :=
      (hxc.continuousAt.eventually_mem (isOpen_thickening.mem_nhds (by
        rw [hx0]
        exact self_subset_thickening hη _ (hcircle 0)))).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ‖coordOne (x θ)‖ < r :=
      ((coordOne.continuous.comp hxc).norm.continuousAt.eventually_lt continuousAt_const
        (by simp [hcoord, hr])).filter_mono nhdsWithin_le_nhds
    obtain ⟨θ, hθ1, hθ2, hθ3, hθ4⟩ := (h1.and (h2.and (Ioo_mem_nhdsGT Real.pi_pos))).exists
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ3 hθ4
    have hnorm : ‖x θ‖ = 1 := by
      have h3 : ‖x θ‖ * ‖x θ‖ = 1 := by
        rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        simp [hx, imUnit_coords, re_imUnit]
      nlinarith [norm_nonneg (x θ)]
    refine ⟨x θ, ⟨⟨hnorm, fun h => ?_⟩, hθ1⟩, ?_⟩
    · rcases hsing _ h with h | h
      · rw [hcoord] at h
        exact hsin.ne' (by exact_mod_cast h)
      · linarith
    · have hev : ∀ a, joinedForm A r a =ᶠ[𝓝 (x θ)] curvedForm a := fun a => by
        filter_upwards [(coordOne.continuous.norm.continuousAt (x := x θ)).eventually_lt
          continuousAt_const hθ2] with y hy
        exact joinedForm_of_le A hr hy.le a
      have h3 : curvatureForm (joinedForm A r) 0 (x θ) = curvatureForm curvedForm 0 (x θ) := by
        simp only [curvatureForm, frameDeriv_congr_of_eventuallyEq _ (hev _), (hev _).eq_of_nhds]
      rw [h3]
      exact curvatureForm_curvedForm_ne_zero (by rw [hcoord]; exact_mod_cast hsin)

end HomologySanity

end SingularInstanton
