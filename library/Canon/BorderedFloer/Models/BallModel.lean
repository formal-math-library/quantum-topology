/-
The closed three-ball as a model of a bordered manifold of genus zero.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Manifold.Models.ClosedBallFrame
import Canon.Manifold.Models.ClosedBallOutward

/-!
# The three-ball with a parametrised sphere

The unit sphere of three-space is parametrised by the unit disc, the centre going to the first
basis vector, the circle of radius one half to the equator and the whole boundary to the opposite
pole; the open ball is parametrised by three-space, the plane of the last two coordinates going
to the equatorial disc.  The two closed halves of the ball are handlebodies of genus zero.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ClosedBall

noncomputable section

namespace BorderedFloer.BallModel

/-- Three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vector with three given coordinates. -/
def vec (a b c : ℝ) : E3 := !₂[a, b, c]

/-- The coordinates of a vector. -/
@[simp] theorem vec_apply (a b c : ℝ) :
    vec a b c 0 = a ∧ vec a b c 1 = b ∧ vec a b c 2 = c :=
  ⟨rfl, rfl, rfl⟩

/-- The square of the norm of a vector. -/
theorem norm_sq_eq (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-! ### The parametrisation of the sphere -/

/-- The denominator of the parametrisation of the sphere. -/
def den (z : ℂ) : ℝ := (1 - ‖z‖) ^ 2 + ‖z‖ ^ 2

/-- The denominator is positive. -/
theorem den_pos (z : ℂ) : 0 < den z := by
  unfold den; nlinarith [sq_nonneg (1 - 2 * ‖z‖)]

/-- The point of the sphere with the given point of the disc. -/
def capVec (z : ℂ) : E3 :=
  vec ((1 - 2 * ‖z‖) / den z) (2 * (1 - ‖z‖) * z.re / den z) (2 * (1 - ‖z‖) * z.im / den z)

/-- The parametrisation lies on the sphere. -/
theorem norm_capVec (z : ℂ) : ‖capVec z‖ = 1 := by
  have h : ‖capVec z‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp only [capVec, vec_apply, div_pow]
    have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 (den_pos z).ne')]
    unfold den
    linear_combination (4 * (1 - ‖z‖) ^ 2) * hz
  nlinarith [norm_nonneg (capVec z)]

/-- The parametrisation as a map into the ball. -/
def capPoint (z : ℂ) : ClosedBall 3 := ClosedBall.mk (capVec z) (norm_capVec z).le

/-- The parametrisation is continuous. -/
theorem continuous_capPoint : Continuous capPoint := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun i => ?_)
  fin_cases i <;>
    exact Continuous.div (by fun_prop) (by unfold den; fun_prop) fun z => (den_pos z).ne'

/-- The boundary circle of the disc goes to one pole. -/
theorem capVec_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : capVec z = vec (-1) 0 0 := by
  simp [capVec, den, hz]
  norm_num

/-- The sign of the first coordinate separates the disc of radius one half from the rest. -/
theorem capVec_zero_nonneg_iff (z : ℂ) : 0 ≤ capVec z 0 ↔ ‖z‖ ≤ 1 / 2 := by
  simp only [capVec, vec_apply, le_div_iff₀ (den_pos z), zero_mul]
  constructor <;> intro h <;> linarith

/-- The same, the other way round. -/
theorem capVec_zero_nonpos_iff (z : ℂ) : capVec z 0 ≤ 0 ↔ 1 / 2 ≤ ‖z‖ := by
  simp only [capVec, vec_apply, div_le_iff₀ (den_pos z), zero_mul]
  constructor <;> intro h <;> linarith

/-- On the closed disc the parametrisation determines the point, up to the boundary circle. -/
theorem eq_or_norm_one_of_capVec_eq {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : capVec z = capVec w) : z = w ∨ ‖z‖ = 1 ∧ ‖w‖ = 1 := by
  have hdz := den_pos z
  have hdw := den_pos w
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [capVec, vec_apply, div_eq_div_iff hdz.ne' hdw.ne'] at h0 h1 h2
  have hn : ‖z‖ = ‖w‖ := by
    have hpos : 0 < 2 * ((1 - ‖z‖) * ‖w‖ + (1 - ‖w‖) * ‖z‖) ∨
        (‖z‖ = 0 ∧ ‖w‖ = 0) ∨ (‖z‖ = 1 ∧ ‖w‖ = 1) := by
      rcases (norm_nonneg z).eq_or_lt with a | a <;> rcases (norm_nonneg w).eq_or_lt with b | b
      · exact Or.inr (Or.inl ⟨a.symm, b.symm⟩)
      · exact Or.inl (by rw [← a]; linarith)
      · exact Or.inl (by rw [← b]; linarith)
      · rcases hz.eq_or_lt with c | c
        · rcases hw.eq_or_lt with d | d
          · exact Or.inr (Or.inr ⟨c, d⟩)
          · exact Or.inl (by rw [c]; nlinarith)
        · exact Or.inl (by nlinarith)
    rcases hpos with hp | ⟨a, b⟩ | ⟨a, b⟩
    · have e : (‖z‖ - ‖w‖) * (2 * ((1 - ‖z‖) * ‖w‖ + (1 - ‖w‖) * ‖z‖)) = 0 := by
        unfold den at h0
        linear_combination -h0
      exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hp.ne')
    · linarith
    · linarith
  rcases hz.eq_or_lt with c | c
  · exact Or.inr ⟨c, hn ▸ c⟩
  · left
    have hd : den w = den z := by unfold den; rw [hn]
    rw [hd, ← hn] at h1 h2
    have hne : 2 * (1 - ‖z‖) * den z ≠ 0 := by
      have : 0 < 1 - ‖z‖ := by linarith
      positivity
    exact Complex.ext (mul_left_cancel₀ hne (by linear_combination h1))
      (mul_left_cancel₀ hne (by linear_combination h2))

/-- Every point of the sphere comes from the closed disc. -/
theorem exists_capVec_eq {v : E3} (hv : ‖v‖ = 1) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ capVec z = v := by
  have hs : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by rw [← norm_sq_eq, hv]; norm_num
  by_cases h0 : v 0 = -1
  · refine ⟨1, by simp, ?_⟩
    rw [capVec_of_norm_one (by simp)]
    have h1 : v 1 = 0 := by nlinarith
    have h2 : v 2 = 0 := by nlinarith
    ext i
    fin_cases i <;> simp [h0, h1, h2, vec]
  · have hp : 0 < 1 + v 0 := by
      rcases lt_or_gt_of_ne h0 with h | h
      · nlinarith
      · linarith
    let w : ℂ := ⟨v 1 / (1 + v 0), v 2 / (1 + v 0)⟩
    have hw2 : ‖w‖ ^ 2 * (1 + v 0) = 1 - v 0 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      field_simp
      linear_combination hs
    have hW : 0 < 1 + ‖w‖ := by positivity
    let z : ℂ := ((1 + ‖w‖)⁻¹ : ℝ) • w
    have hz : ‖z‖ = ‖w‖ / (1 + ‖w‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hW.le), div_eq_inv_mul]
    refine ⟨z, by rw [hz, div_le_one hW]; linarith, ?_⟩
    have hd : den z = (1 + ‖w‖ ^ 2) / (1 + ‖w‖) ^ 2 := by
      rw [den, hz]; field_simp; ring
    have e1 : (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) = v 0 := by
      field_simp; linear_combination -hw2
    have e2 : ∀ x, 2 * (x / (1 + v 0)) / (1 + ‖w‖ ^ 2) = x := fun x => by
      field_simp; linear_combination -x * hw2
    ext i
    fin_cases i
    · change (1 - 2 * ‖z‖) / den z = v 0
      rw [hd, hz, ← e1]; field_simp; ring
    · change 2 * (1 - ‖z‖) * z.re / den z = v 1
      rw [hd, hz, ← e2 (v 1)]
      simp only [z, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, w]
      field_simp; ring
    · change 2 * (1 - ‖z‖) * z.im / den z = v 2
      rw [hd, hz, ← e2 (v 2)]
      simp only [z, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, w]
      field_simp; ring

/-- Near the pole `e₀` the chart is an inversion, whose differential is known. -/
theorem mvfderiv_val_north (v : E3) :
    mvfderiv (𝓡∂ 3) (val : ClosedBall 3 → E3) (capPoint 0) v =
      (2 : ℝ) • (v - (2 * v 0) • EuclideanSpace.single 0 1) := by
  have hy : (capPoint 0).val = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [capPoint, capVec, den, vec]
  have hne : (EuclideanSpace.single 0 1 : E3) ≠ pole 3 := ne_pole_of_nonneg (by simp)
  have hev : ∀ᶠ z in 𝓝 (capPoint 0), extChartAt (𝓡∂ 3) (capPoint 0) z =
      EuclideanGeometry.inversion (pole 3) (Real.sqrt 2) z.val := by
    have hc : chartAt (EuclideanHalfSpace 3) (capPoint 0) = chart (LinearIsometryEquiv.refl ℝ _) :=
      by rw [chartAt_eq, if_neg (hy ▸ hne)]
    filter_upwards [(chart (LinearIsometryEquiv.refl ℝ E3)).open_source.mem_nhds
      (show capPoint 0 ∈ (chart (LinearIsometryEquiv.refl ℝ E3)).source from by
        change (capPoint 0).val ≠ pole 3
        rw [hy]; exact hne)] with z hz
    rw [extChartAt_coe, Function.comp_apply, hc]
    exact val_chart_apply _ hz
  have hd : dist (EuclideanSpace.single 0 1 : E3) (pole 3) = 2 := by
    rw [dist_eq_norm, pole, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    simp
  have hΦ := EuclideanGeometry.hasFDerivAt_inversion (R := Real.sqrt 2) hne
  rw [← hy] at hΦ
  have hcomp := mfderiv_comp (capPoint 0) hΦ.differentiableAt.mdifferentiableAt
    ((contMDiff_val (capPoint 0)).mdifferentiableAt (by simp))
  have h1 := congrArg (fun L : TangentSpace (𝓡∂ 3) (capPoint 0) →L[ℝ] E3 => L v)
    ((Filter.EventuallyEq.mfderiv_eq hev).trans hcomp)
  rw [mfderiv_extChartAt_self, mfderiv_eq_fderiv, hΦ.fderiv, hy, hd] at h1
  have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hspan : ℝ ∙ ((EuclideanSpace.single 0 1 : E3) - pole 3) =
      ℝ ∙ (EuclideanSpace.single 0 1 : E3) := by
    rw [pole, sub_neg_eq_add, ← two_smul ℝ, Submodule.span_singleton_smul_eq]
    exact isUnit_iff_ne_zero.2 two_ne_zero
  set u : E3 := mvfderiv (𝓡∂ 3) (val : ClosedBall 3 → E3) (capPoint 0) v
  have h2 : v = (1 / 2 : ℝ) • (u - (2 * u 0) • EuclideanSpace.single 0 1) := by
    refine h1.trans ?_
    change (Real.sqrt 2 / 2) ^ 2 • Submodule.reflection _ u = _
    rw [hsq]
    congr 1
    simp only [hspan, Submodule.reflection_orthogonal, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.coe_neg, Submodule.reflection_singleton_apply]
    simp [EuclideanSpace.inner_single_left, PiLp.norm_single, two_smul, two_mul, add_smul]
  have h3 : v 0 = -(u 0 / 2) := by rw [h2]; simp; ring
  rw [h3]
  conv_rhs => rw [h2]
  module

/-! ### The open ball -/

/-- The factor shrinking three-space into the ball. -/
def factor (w : E3) : ℝ := (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹

/-- The shrinking of three-space into the open ball. -/
def shrink (w : E3) : E3 := factor w • w

/-- The factor is positive. -/
theorem factor_pos (w : E3) : 0 < factor w := by
  unfold factor; positivity

/-- The image is in the open ball. -/
theorem norm_shrink_lt (w : E3) : ‖shrink w‖ < 1 := by
  rw [shrink, norm_smul, Real.norm_of_nonneg (factor_pos w).le, factor,
    inv_mul_lt_one₀ (by positivity)]
  refine (Real.lt_sqrt (norm_nonneg w)).2 ?_
  linarith

/-- The shrinking is smooth. -/
theorem contDiff_shrink : ContDiff ℝ ∞ shrink := by
  change ContDiff ℝ ∞ fun w : E3 => (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w
  have h : ContDiff ℝ ∞ fun w : E3 => Real.sqrt (1 + ‖w‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => by positivity
  exact (h.inv fun w => by positivity).smul contDiff_id

/-- The point of the open ball with the given point of three-space. -/
def ballPoint (w : E3) : ClosedBall 3 := ClosedBall.mk (shrink w) (norm_shrink_lt w).le

/-- The parametrisation of the open ball is smooth. -/
theorem contMDiff_ballPoint : ContMDiff 𝓘(ℝ, E3) (𝓡∂ 3) ∞ ballPoint :=
  contMDiff_mk (m := ⊤) contDiff_shrink.contMDiff fun w => (norm_shrink_lt w).le

/-- The differential of the shrinking along a line. -/
theorem hasDerivAt_shrink (w v : E3) :
    HasDerivAt (fun t : ℝ => shrink (w + t • v))
      (factor w • (v - (factor w ^ 2 * inner ℝ w v) • w)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have hs : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have hn := ((hl.norm_sq).const_add 1).sqrt (by positivity)
  have hi := hn.inv (by positivity)
  refine HasDerivAt.congr_deriv (hi.smul hl) ?_
  simp only [factor, zero_smul, add_zero, inv_pow, Real.sq_sqrt hs.le, Pi.inv_apply]
  match_scalars
  · ring
  · field_simp

/-- The differential of the parametrisation, read in three-space. -/
theorem mvfderiv_val_mfderiv_ballPoint (w v : E3) :
    mvfderiv (𝓡∂ 3) (val : ClosedBall 3 → E3) (ballPoint w)
        (mfderiv 𝓘(ℝ, E3) (𝓡∂ 3) ballPoint w v) =
      factor w • (v - (factor w ^ 2 * inner ℝ w v) • w) := by
  have hd : DifferentiableAt ℝ shrink w := contDiff_shrink.differentiable (by simp) w
  have hc := mfderiv_comp w ((contMDiff_val (ballPoint w)).mdifferentiableAt (by simp))
    ((contMDiff_ballPoint w).mdifferentiableAt (by simp))
  have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, E3) w →L[ℝ] E3 => L v)
    ((mfderiv_eq_fderiv (f := shrink) (x := w)).symm.trans hc)
  refine h1.symm.trans ?_
  have h2 : HasDerivAt (fun t : ℝ => shrink (w + t • v)) (fderiv ℝ shrink w v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w) (by simp)
  exact h2.unique (hasDerivAt_shrink w v)

/-- A point of the open ball is the image of exactly one point. -/
theorem ballPoint_grow {x : ClosedBall 3} (hx : ‖x.val‖ < 1) :
    ballPoint ((Real.sqrt (1 - ‖x.val‖ ^ 2))⁻¹ • x.val) = x := by
  have hp : 0 < 1 - ‖x.val‖ ^ 2 := by nlinarith [norm_nonneg x.val]
  refine ClosedBall.ext ?_
  have e : factor ((Real.sqrt (1 - ‖x.val‖ ^ 2))⁻¹ • x.val) = Real.sqrt (1 - ‖x.val‖ ^ 2) := by
    rw [factor, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt hp.le]
    rw [show 1 + (1 - ‖x.val‖ ^ 2)⁻¹ * ‖x.val‖ ^ 2 = (1 - ‖x.val‖ ^ 2)⁻¹ by field_simp; ring,
      Real.sqrt_inv, inv_inv]
  change factor _ • _ = _
  rw [e, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- The parametrisation of the open ball has a continuous left inverse. -/
theorem grow_ballPoint (w : E3) :
    (Real.sqrt (1 - ‖(ballPoint w).val‖ ^ 2))⁻¹ • (ballPoint w).val = w := by
  change (Real.sqrt (1 - ‖factor w • w‖ ^ 2))⁻¹ • factor w • w = w
  have hp : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (factor_pos w).le, mul_pow, factor, inv_pow,
    Real.sq_sqrt hp.le, show 1 - (1 + ‖w‖ ^ 2)⁻¹ * ‖w‖ ^ 2 = (1 + ‖w‖ ^ 2)⁻¹ by field_simp; ring,
    Real.sqrt_inv, inv_inv, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- The parametrisation of the open ball is an embedding. -/
theorem isEmbedding_ballPoint : Topology.IsEmbedding ballPoint := by
  refine ⟨⟨?_⟩, Function.LeftInverse.injective
    (g := fun x : ClosedBall 3 => (Real.sqrt (1 - ‖x.val‖ ^ 2))⁻¹ • x.val) grow_ballPoint⟩
  refine le_antisymm contMDiff_ballPoint.continuous.le_induced ?_
  have hg : ContinuousOn (fun x : ClosedBall 3 => (Real.sqrt (1 - ‖x.val‖ ^ 2))⁻¹ • x.val)
      {x | ‖x.val‖ < 1} := by
    have hs : ContinuousOn (fun x : ClosedBall 3 => Real.sqrt (1 - ‖x.val‖ ^ 2))
        {x | ‖x.val‖ < 1} := (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_norm.comp continuous_val).pow 2))).continuousOn
    refine ContinuousOn.smul (hs.inv₀ fun x hx => ?_) continuous_val.continuousOn
    · have : 0 < 1 - ‖x.val‖ ^ 2 := by nlinarith [norm_nonneg x.val, show ‖x.val‖ < 1 from hx]
      positivity
  intro U hU
  obtain ⟨V, hV, hVU⟩ := (continuousOn_iff'.1 hg) U hU
  refine ⟨V ∩ {x | ‖x.val‖ < 1},
    hV.inter (isOpen_lt (continuous_norm.comp continuous_val) continuous_const), ?_⟩
  ext w
  have := Set.ext_iff.1 hVU (ballPoint w)
  have hw : ‖(ballPoint w).val‖ < 1 := norm_shrink_lt w
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hw, and_true, grow_ballPoint] at this ⊢
  exact this.symm

/-! ### The halves of the ball -/

/-- The closed half of the ball on which `σ x₀ ≥ 0`, for a sign `σ`, is a handlebody of genus
zero, bounded by its flat face and its cap. -/
theorem exists_half_homeomorph (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ∃ f : {x : ClosedBall 3 | 0 ≤ σ * x.val 0} ≃ₜ Manifold3.handlebody 0,
      ∀ y : {x : ClosedBall 3 | 0 ≤ σ * x.val 0},
        ((y : ClosedBall 3).val 0 = 0 ∨ ‖(y : ClosedBall 3).val‖ = 1) ↔
          (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 0) := by
  let c : E3 → ℝ := fun v => σ * v 0
  let t : Set E3 := Metric.closedBall 0 1 ∩ {v | 0 ≤ c v}
  have hc : Continuous c := by fun_prop
  have hlin : IsLinearMap ℝ c := ⟨fun a b => by simp [c]; ring, fun r a => by simp [c]; ring⟩
  have hcl : IsClosed {v | 0 ≤ c v} := isClosed_le continuous_const hc
  have hmid : (σ / 2) • (EuclideanSpace.single 0 1 : E3) ∈
      Metric.ball 0 1 ∩ {v | 0 < c v} := by
    refine ⟨?_, ?_⟩
    · have : |σ| = 1 := by nlinarith [abs_nonneg σ, sq_abs σ]
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_div, this]
      norm_num
    · change 0 < σ * ((σ / 2) • (EuclideanSpace.single 0 1 : E3)) 0
      simp
      nlinarith
  have hint : interior t = Metric.ball 0 1 ∩ {v | 0 < c v} := by
    rw [interior_inter, interior_closedBall _ one_ne_zero]
    congr 1
    refine Subset.antisymm (fun v hv => ?_) (interior_maximal (fun v (hv : 0 < c v) => (hv.le : 0 ≤ c v))
      (isOpen_lt continuous_const hc))
    have hv' : 0 ≤ c v := interior_subset (s := {v | 0 ≤ c v}) hv
    refine lt_of_le_of_ne (α := ℝ) hv' fun h0 => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior v hv
    have hmem : v + (-(ε / 2) * σ) • (EuclideanSpace.single 0 1 : E3) ∈ Metric.ball v ε := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (half_pos hε)]
      have : |σ| = 1 := by nlinarith [abs_nonneg σ, sq_abs σ]
      simp [this]
      linarith
    have h' : 0 ≤ σ * (v + (-(ε / 2) * σ) • (EuclideanSpace.single 0 1 : E3)) 0 :=
      interior_subset (s := {v | 0 ≤ c v}) (hball hmem)
    simp at h'
    nlinarith [show σ * v 0 = 0 from h0.symm]
  obtain ⟨e, he⟩ := Manifold3.exists_homeomorph_handlebody_zero_convexBody (F := E3) (by simp)
    (t := t) ((convex_closedBall 0 1).inter (convex_halfSpace_ge hlin 0))
    ((isCompact_closedBall _ _).inter_right hcl) (hint ▸ ⟨_, hmid⟩)
  let g : {x : ClosedBall 3 | 0 ≤ σ * x.val 0} ≃ₜ t :=
    { toFun := fun y => ⟨y.1.val, mem_closedBall_zero_iff.2 y.1.norm_val_le, y.2⟩
      invFun := fun v => ⟨ClosedBall.mk v.1 (mem_closedBall_zero_iff.1 v.2.1), v.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨g.trans e.symm, fun y => ?_⟩
  rw [he, Homeomorph.trans_apply, e.apply_symm_apply,
    ((Metric.isClosed_closedBall).inter hcl).frontier_eq, hint]
  have hy : (g y : E3) = (y : ClosedBall 3).val := rfl
  have hy2 : 0 ≤ σ * (y : ClosedBall 3).val 0 := y.2
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  simp only [mem_sdiff, mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq, hy, c, not_and, not_lt]
  constructor
  · rintro (h | h)
    · exact ⟨(g y).2, fun _ => by rw [h]; simp⟩
    · exact ⟨(g y).2, fun h' => absurd h h'.ne⟩
  · rintro ⟨-, h⟩
    rcases lt_or_eq_of_le (y : ClosedBall 3).norm_val_le with h' | h'
    · exact Or.inl (by simpa [hσ0] using le_antisymm (h h') hy2)
    · exact Or.inr h'

end BorderedFloer.BallModel
