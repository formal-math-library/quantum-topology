/-
The weight and the factor of the change of coordinates at the ends of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Corner
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndCalculus
import Canon.Lemmas.FloerAnalysis.TRI.PunctureRetraction
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The factors of the equation at the ends of the triangle

At the two ends of the strip the weight of the triangle tends to one exponentially with all
derivatives.  At the middle corner the point of the strip and the quotient of the weight by the
derivative of the change of coordinates are smooth functions of `s` and of the exponential
`exp (-i π (s + i t))`, which tends to zero there.  A field with bounded derivatives carries
functions with limit zero to such functions.

## Main results

* `FloerAnalysis.Orientation.EndLimit.clm_apply`, `FloerAnalysis.Orientation.EndLimit.smul`:
  products with limit zero.
* `FarFloer.Signs.endLimit_triangleWeight`: the weight and its inverse at `t → ±∞`.
* `FarFloer.Signs.endLimit_cornerPoint`: the point of the middle corner tends to the origin.
* `FarFloer.Signs.exists_endLimit_cornerFactor`: the weight over the derivative, and its inverse.
-/

open Set Complex HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap endMap_apply endMap_mem_strip halfStrip_subset_strip)
open FarFloer.ContactIndependence
open scoped ContDiff Real Topology

noncomputable section

namespace FloerAnalysis.Orientation.EndLimit

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f : ℝ × ℝ → F} {σ : ℤˣ}

/-- A field with bounded derivatives carries the limit zero to the limit zero. -/
theorem clm_apply {K : ℝ × ℝ → F →L[ℝ] G} {T : ℝ} (hK : HasBoundedDerivs (K ∘ endMap σ) T)
    (h : EndLimit f (fun _ => 0) σ) : EndLimit (fun p => K p (f p)) (fun _ => 0) σ := by
  obtain ⟨T', δ, C, hTT', -, -, hδ, hb, hd⟩ := h.exists_bounds_ge T
  have hK' := Transverse.hasBoundedDerivs_mono hTT' hK
  obtain ⟨C₀, hC₀⟩ := hK'.2 0
  refine ⟨contDiffOn_const, T', δ, |C₀| * C, hδ, hasBoundedDerivs_of_uniformBounds
    ((uniformBounds_of_hasBoundedDerivs hK').clm_apply (uniformBounds_of_hasBoundedDerivs hb)
      (uniqueDiffOn_halfStrip T')), fun p hp => ?_⟩
  have h1 := hC₀ p hp
  rw [norm_iteratedFDerivWithin_zero] at h1
  rw [sub_zero, mul_assoc]
  refine ((K (endMap σ p)).le_opNorm _).trans (mul_le_mul (h1.trans (le_abs_self C₀)) ?_
    (norm_nonneg _) (abs_nonneg C₀))
  simpa using hd p hp

/-- A real factor with a limit carries the limit zero to the limit zero. -/
theorem smul [FiniteDimensional ℝ F] {m : ℝ × ℝ → ℝ} {l : ℝ → ℝ} (hm : EndLimit m l σ)
    (h : EndLimit f (fun _ => 0) σ) : EndLimit (fun p => m p • f p) (fun _ => 0) σ :=
  ((hm.prodMk h).comp_contDiff (Φ := fun a : ℝ × F => a.1 • a.2)
    (contDiff_fst.smul contDiff_snd)).congr_limit fun s _ => by simp

end FloerAnalysis.Orientation.EndLimit

namespace FarFloer.Signs

/-! ### The weight at the two ends of the strip -/

/-- The products of powers and the Gaussian of the line are bounded. -/
theorem norm_pow_mul_gaussian_le (k : ℕ) (t : ℝ) :
    ‖t ^ k * Real.exp (-t ^ 2)‖ ≤ k.factorial * Real.exp 1 := by
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := Real.pow_div_factorial_le_exp |t| (abs_nonneg t) k
  rw [div_le_iff₀' (by positivity)] at h
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith [sq_nonneg (|t| - 1 / 2), sq_abs t]

/-- The derivatives of all orders of the Gaussian of the line are bounded. -/
theorem hasUniformDerivBounds_gaussian :
    HasUniformDerivBounds ⊤ (fun _ : Unit => fun t : ℝ => Real.exp (-t ^ 2)) univ := by
  suffices h : ∀ (n k : ℕ),
      HasUniformDerivBounds n (fun _ : Unit => fun t : ℝ => t ^ k * Real.exp (-t ^ 2)) univ by
    refine HasUniformDerivBounds.congr
      (f := fun _ : Unit => fun t : ℝ => t ^ 0 * Real.exp (-t ^ 2)) ⟨fun i => ?_, fun n _ => ?_⟩
      fun _ t _ => by simp
    · exact contDiffOn_infty.2 fun n => by exact_mod_cast (h n 0).1 i
    · exact (h n 0).2 n le_rfl
  have hu : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  intro n
  induction n with
  | zero =>
    refine fun k => ⟨fun _ => ?_, fun j hj => ?_⟩
    · exact contDiffOn_zero.2 (by fun_prop)
    · obtain rfl : j = 0 := by simpa using hj
      exact ⟨_, fun _ t _ => by
        rw [norm_iteratedFDerivWithin_zero]; exact norm_pow_mul_gaussian_le k t⟩
  | succ n ih =>
    intro k
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ k * Real.exp (-t ^ 2))
        ((k : ℝ) * (t ^ (k - 1) * Real.exp (-t ^ 2)) - 2 * (t ^ (k + 1) * Real.exp (-t ^ 2))) t :=
      fun t => ((hasDerivAt_pow k t).mul ((hasDerivAt_pow 2 t).neg.exp)).congr_deriv
        (by simp only [Pi.neg_apply]; push_cast; ring)
    push_cast
    refine HasUniformDerivBounds.of_fderivWithin hu (fun _ t _ => norm_pow_mul_gaussian_le k t)
      (fun _ => fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    have h1 := (ih (k - 1)).clm_comp ((k : ℝ) • ContinuousLinearMap.toSpanSingleton ℝ
      (1 : ℝ →L[ℝ] ℝ)) hu
    have h2 := (ih (k + 1)).clm_comp ((2 : ℝ) • ContinuousLinearMap.toSpanSingleton ℝ
      (1 : ℝ →L[ℝ] ℝ)) hu
    refine (h1.sub h2 hu).congr fun _ t _ => ?_
    rw [fderivWithin_univ, (hd t).hasFDerivAt.fderiv]
    ext
    simp

/-- The square of the weight differs from one by an exponentially small function. -/
theorem endLimit_gaussian (σ : ℤˣ) :
    EndLimit (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) (fun _ => 0) σ := by
  have hu : UniqueDiffOn ℝ strip := TR.uniqueDiffOn_strip
  have h₁ := Transverse.hasUniformDerivBounds_comp_fst
    (l := fun s : ℝ => Real.exp (-s ^ 2)) (by fun_prop)
  have h₂ : HasUniformDerivBounds ⊤
      (fun _ : Unit => fun p : ℝ × ℝ => Real.exp (-p.2 ^ 2)) strip :=
    hasUniformDerivBounds_gaussian.comp_clm uniqueDiffOn_univ (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (by simp) hu (subset_univ _)
  have h : HasUniformDerivBounds ⊤
      (fun _ : Unit => fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) strip :=
    (h₁.bilinear h₂ (ContinuousLinearMap.mul ℝ ℝ) hu).congr fun _ p _ => by
      simp [← Real.exp_add]; ring_nf
  refine ⟨contDiffOn_const, 0, 1, Real.exp 1, one_pos, Transverse.hasBoundedDerivs_end h σ 0,
    fun p _ => ?_⟩
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : (endMap σ p).2 ^ 2 = p.2 ^ 2 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply]
  rw [this]
  nlinarith [sq_nonneg ((endMap σ p).1), sq_nonneg (p.2 - 1 / 2)]

/-- The weight is positive off the origin. -/
theorem triangleWeight_pos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < triangleWeight p := by
  refine Real.sqrt_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ?_)))
  by_contra h
  exact hp (Prod.ext ((pow_eq_zero_iff two_ne_zero).1 (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))
    ((pow_eq_zero_iff two_ne_zero).1 (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])))

/-- The weight is smooth off the origin. -/
theorem contDiffAt_triangleWeight {p : ℝ × ℝ} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ triangleWeight p :=
  ContDiffAt.sqrt (by fun_prop) (Real.sqrt_pos.1 (triangleWeight_pos hp)).ne'

/-- At the two ends of the strip the weight and its inverse tend to one. -/
theorem endLimit_triangleWeight (σ : ℤˣ) :
    EndLimit triangleWeight (fun _ => 1) σ ∧
      EndLimit (fun p => (triangleWeight p)⁻¹) (fun _ => 1) σ := by
  have hV : IsOpen {a : ℝ × ℝ | a.2 < 1} := isOpen_lt continuous_snd continuous_const
  have hne : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ {a : ℝ × ℝ | a.2 < 1},
      ContDiffAt ℝ ∞ (fun a : ℝ × ℝ => Real.sqrt (1 - a.2)) a := fun a ha =>
    ContDiffAt.sqrt (by fun_prop) (sub_pos.2 ha.2).ne'
  constructor
  · exact ((endLimit_gaussian σ).comp hV (Φ := fun a => Real.sqrt (1 - a.2))
      (fun a ha => (hne a ha).contDiffWithinAt) fun _ _ => by simp).congr_limit
      fun _ _ => by simp
  · exact ((endLimit_gaussian σ).comp hV (Φ := fun a => (Real.sqrt (1 - a.2))⁻¹)
      (fun a ha => ((hne a ha).inv (Real.sqrt_pos.2 (sub_pos.2 ha.2)).ne').contDiffWithinAt)
      fun _ _ => by simp).congr_limit fun _ _ => by simp

/-! ### The middle corner -/

/-- The exponential of a linear map with bounded real part has bounded derivatives. -/
theorem hasUniformDerivBounds_cexp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} (hs : UniqueDiffOn ℝ s) (L : X →L[ℝ] ℂ) {B : ℝ} (hB : ∀ x ∈ s, (L x).re ≤ B) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => fun x => cexp (L x)) s := by
  have hd : ∀ x, HasFDerivAt (fun x => cexp (L x)) (cexp (L x) • L) x := fun x =>
    L.hasFDerivAt.cexp
  have hnorm : ∀ x ∈ s, ‖cexp (L x)‖ ≤ Real.exp B := fun x hx => by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 (hB x hx)
  suffices h : ∀ n : ℕ, HasUniformDerivBounds n (fun _ : Unit => fun x => cexp (L x)) s from
    ⟨fun i => contDiffOn_infty.2 fun n => by exact_mod_cast (h n).1 i,
      fun n _ => (h n).2 n le_rfl⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => contDiffOn_zero.2 (by fun_prop), fun j hj => ?_⟩
    obtain rfl : j = 0 := by simpa using hj
    exact ⟨_, fun _ x hx => by rw [norm_iteratedFDerivWithin_zero]; exact hnorm x hx⟩
  | succ n ih =>
    push_cast
    refine HasUniformDerivBounds.of_fderivWithin hs (fun _ x hx => hnorm x hx)
      (fun _ => fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    refine (ih.clm_comp ((ContinuousLinearMap.lsmul ℝ ℂ).flip L) hs).congr fun _ x hx => ?_
    rw [(hd x).hasFDerivWithinAt.fderivWithin (hs x hx)]
    ext
    simp

/-- The exponential `exp (-i π (s + i t))`, the inverse of the half plane point. -/
theorem inv_halfPlanePoint (q : ℝ × ℝ) :
    (halfPlanePoint q)⁻¹ = (Real.exp (π * q.2) : ℂ) * cexp ((-(π * q.1) : ℝ) * I) := by
  rw [halfPlanePoint_re_im, mul_inv, ← Complex.exp_neg, ← ofReal_inv, ← Real.exp_neg, neg_neg]
  push_cast
  rw [neg_mul]

/-- It tends to zero at the middle corner. -/
theorem endLimit_inv_halfPlanePoint :
    EndLimit (fun q => (halfPlanePoint q)⁻¹) (fun _ => 0) (-1) := by
  set L : ℝ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-(π : ℂ)) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-(π : ℂ) * I) with hL
  have e : ∀ p : ℝ × ℝ, (halfPlanePoint (endMap (-1) p))⁻¹ = cexp (L p) := fun p => by
    rw [inv_halfPlanePoint, ofReal_exp, ← Complex.exp_add]
    congr 1
    simp [hL, endMap_apply]
    ring
  have hre : ∀ p : ℝ × ℝ, (L p).re = -(π * p.2) := fun p => by simp [hL]; ring
  have hb := hasUniformDerivBounds_cexp (uniqueDiffOn_halfStrip 0) L (B := 0) fun p hp => by
    have : (0 : ℝ) ≤ p.2 := hp.2
    rw [hre]
    nlinarith [Real.pi_pos]
  refine ⟨contDiffOn_const, 0, π, 1, Real.pi_pos,
    hasBoundedDerivs_of_uniformBounds (hb.congr fun _ p _ => e p), fun p _ => ?_⟩
  rw [sub_zero, e, Complex.norm_exp, hre, one_mul]
  exact le_of_eq (by rw [neg_mul])

/-- The coordinate of the strip as a function of the exponential at the middle corner. -/
theorem analyticAt_cornerLog {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (fun z => Complex.log ((1 - z) / (1 + z)) / (I * π)) z ∧
      1 + z ≠ 0 ∧ 0 < ((1 - z) / (1 + z)).re := by
  rw [mem_ball_zero_iff] at hz
  have h1 : 1 + z ≠ 0 := fun h => by
    rw [show z = -1 from eq_neg_of_add_eq_zero_right h] at hz
    simp at hz
  have h2 : 0 < ((1 - z) / (1 + z)).re := by
    rw [div_re, ← add_div]
    refine div_pos ?_ (normSq_pos.2 h1)
    have h : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rw [← normSq_eq_norm_sq, normSq_apply] at h
    simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, zero_add, zero_sub]
    linarith
  refine ⟨?_, h1, h2⟩
  exact ((((differentiableAt_const _).sub differentiableAt_id).div
    ((differentiableAt_const _).add differentiableAt_id) h1).clog (Or.inl h2)).div_const _

/-- The smooth functions of `s` and of the exponential that give the point of the middle corner
and the quotient of the weight by the derivative of the change of coordinates. -/
theorem exists_cornerFunctions :
    ∃ (Z : ℂ → ℂ) (M : ℝ → ℂ → ℂ), ContDiffOn ℝ ∞ Z (Metric.ball 0 1) ∧ Z 0 = 0 ∧
      ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => M a.1 a.2) (univ ×ˢ Metric.ball 0 1) ∧
      (∀ s : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, M s z ≠ 0) ∧
      ∀ q : ℝ × ℝ, q.2 < 0 → cornerPoint q = equivRealProd (Z (halfPlanePoint q)⁻¹) ∧
        M q.1 (halfPlanePoint q)⁻¹ = triangleWeight (cornerPoint q) / cornerDerivative q := by
  set Z : ℂ → ℂ := fun z => Complex.log ((1 - z) / (1 + z)) / (I * π) with hZdef
  set g : ℂ → ℂ := fun z => 1 - cexp (-z) with hgdef
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have hIπ : (I * π : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  have hZd : DifferentiableOn ℂ Z (Metric.ball 0 1) := fun z hz =>
    (analyticAt_cornerLog hz).1.differentiableWithinAt
  have hZ0 : Z 0 = 0 := by simp [hZdef]
  have hsd : DifferentiableOn ℂ (dslope Z 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ one_pos)).2 hZd
  have hgd : DifferentiableOn ℂ (dslope g 0) univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).2 (by fun_prop)
  -- the quotient of the exponential does not vanish
  have hdZ0 : dslope Z 0 0 ≠ 0 := by
    have h1 : HasDerivAt (fun z : ℂ => (1 - z) / (1 + z)) (-2) 0 :=
      (((hasDerivAt_id (0 : ℂ)).const_sub 1).div ((hasDerivAt_id (0 : ℂ)).const_add 1)
        (by simp)).congr_deriv (by norm_num)
    have h2 : HasDerivAt Z (-2 / (I * π)) 0 :=
      ((h1.clog (by simp [slitPlane])).div_const _).congr_deriv (by simp)
    rw [dslope_same, h2.deriv]
    exact div_ne_zero (by norm_num) hIπ
  have hdZ : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope Z 0 z ≠ 0 := fun z hz => by
    rcases eq_or_ne z 0 with rfl | h0
    · exact hdZ0
    rw [dslope_of_ne _ h0, slope_def_field, hZ0, sub_zero, sub_zero]
    refine div_ne_zero (div_ne_zero (fun h => ?_) hIπ) h0
    have h1 := (analyticAt_cornerLog hz).2
    have h2 : (1 - z) / (1 + z) = 1 := by
      have := congrArg cexp h
      rwa [exp_log (fun e => by simp [e] at h1), Complex.exp_zero] at this
    rw [div_eq_one_iff_eq h1.1] at h2
    exact h0 (by linear_combination (-1 / 2 : ℂ) * h2)
  -- the quotient of the square of the weight is positive
  have hφ : ∀ x : ℝ, 0 ≤ x → 0 < (dslope g 0 x).re ∧
      x * (dslope g 0 x).re = 1 - Real.exp (-x) := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · have hd : HasDerivAt g 1 0 :=
        (((hasDerivAt_id (0 : ℂ)).neg.cexp).const_sub 1).congr_deriv (by simp)
      rw [ofReal_zero, dslope_same, hd.deriv]
      simp
    have hc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
    have he : (dslope g 0 (x : ℂ)).re = (1 - Real.exp (-x)) / x := by
      rw [dslope_of_ne _ hc, slope_def_field]
      simp only [hgdef, neg_zero, Complex.exp_zero, sub_self, sub_zero]
      rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, ← ofReal_div, ofReal_re]
    rw [he]
    have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    refine ⟨div_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hxp))) hxp, ?_⟩
    rw [mul_div_cancel₀ _ h0]
  set M : ℝ → ℂ → ℂ := fun s z => cexp (I * π * s) *
    ((‖dslope Z 0 z‖ * Real.sqrt (dslope g 0 (normSq (Z z))).re : ℝ) : ℂ) *
      ((1 - z ^ 2) / 2) with hMdef
  refine ⟨Z, M, (hZd.contDiffOn hball).restrict_scalars ℝ, hZ0, ?_, fun s z hz => ?_,
    fun q hq => ?_⟩
  · have hZr : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => Z a.2) (univ ×ˢ Metric.ball 0 1) :=
      ((hZd.contDiffOn hball).restrict_scalars ℝ).comp contDiffOn_snd fun a ha => ha.2
    have hD : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => ‖dslope Z 0 a.2‖) (univ ×ˢ Metric.ball 0 1) :=
      (((hsd.contDiffOn hball).restrict_scalars ℝ).comp contDiffOn_snd fun a ha => ha.2).norm ℝ
        fun a ha => hdZ a.2 ha.2
    have hn : ContDiff ℝ ∞ fun z : ℂ => ((normSq z : ℝ) : ℂ) := by
      simp only [normSq_apply]
      exact ofRealCLM.contDiff.comp ((reCLM.contDiff.mul reCLM.contDiff).add
        (imCLM.contDiff.mul imCLM.contDiff))
    have hG : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => (dslope g 0 (normSq (Z a.2))).re)
        (univ ×ˢ Metric.ball 0 1) :=
      reCLM.contDiff.comp_contDiffOn (((hgd.contDiffOn isOpen_univ).restrict_scalars ℝ).comp
        (hn.comp_contDiffOn hZr) fun a _ => mem_univ _)
    have hS := hG.sqrt fun a _ => (hφ _ (normSq_nonneg _)).1.ne'
    refine ((ContDiff.contDiffOn ?_).mul (ofRealCLM.contDiff.comp_contDiffOn (hD.mul hS))).mul
      (ContDiff.contDiffOn ?_)
    · exact (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_fst)).cexp
    · exact ((contDiff_const.sub (contDiff_snd.pow 2)).div_const 2)
  · refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (ofReal_ne_zero.2 ?_)) ?_
    · exact mul_ne_zero (norm_ne_zero_iff.2 (hdZ z hz))
        (Real.sqrt_pos.2 (hφ _ (normSq_nonneg _)).1).ne'
    · refine div_ne_zero (fun h => ?_) two_ne_zero
      rw [mem_ball_zero_iff] at hz
      have h1 : ‖z ^ 2‖ = 1 := by rw [show z ^ 2 = 1 from (sub_eq_zero.1 h).symm, norm_one]
      rw [norm_pow] at h1
      nlinarith [norm_nonneg z]
  set w := halfPlanePoint q with hw
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hu0 : w⁻¹ ≠ 0 := inv_ne_zero hw0
  have hub : w⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ (one_lt_norm_halfPlanePoint hq)
  have hpt : cornerPoint q = equivRealProd (Z w⁻¹) := by
    show equivRealProd _ = equivRealProd _
    congr 2
    rw [← mul_div_mul_right (1 - w⁻¹) (1 + w⁻¹) hw0]
    simp [sub_mul, add_mul, hw0, ← hw]
  refine ⟨hpt, ?_⟩
  have hweight : triangleWeight (cornerPoint q) =
      ‖Z w⁻¹‖ * Real.sqrt (dslope g 0 (normSq (Z w⁻¹))).re := by
    have h1 : (cornerPoint q).1 ^ 2 + (cornerPoint q).2 ^ 2 = normSq (Z w⁻¹) := by
      rw [hpt, normSq_apply]
      simp [equivRealProd_apply]
      ring
    rw [triangleWeight, h1, ← (hφ _ (normSq_nonneg _)).2, Real.sqrt_mul (normSq_nonneg _),
      normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm : (‖Z w⁻¹‖ : ℂ) = (‖dslope Z 0 w⁻¹‖ : ℂ) * (‖w⁻¹‖ : ℂ) := by
    rw [dslope_of_ne _ hu0, slope_def_field, hZ0, sub_zero, sub_zero, ← ofReal_mul, ← norm_mul,
      div_mul_cancel₀ _ hu0]
  have hphase : cexp (I * π * q.1) * w⁻¹ = (‖w⁻¹‖ : ℂ) := by
    rw [hw, inv_halfPlanePoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_left_comm,
      ← Complex.exp_add]
    rw [show I * π * q.1 + ((-(π * q.1) : ℝ) : ℂ) * I = 0 by push_cast; ring]
    simp
  have hk : cornerDerivative q = 2 * w⁻¹ / (1 - (w⁻¹) ^ 2) := by
    show 2 * w / (w ^ 2 - 1) = _
    rw [← mul_div_mul_right (2 * w⁻¹) (1 - w⁻¹ ^ 2) (pow_ne_zero 2 hw0)]
    congr 1 <;> field_simp
  rw [hweight, hk, hMdef]
  simp only
  push_cast
  rw [hnorm, ← hphase]
  field_simp

/-- The point of the middle corner tends to the origin. -/
theorem endLimit_cornerPoint : EndLimit cornerPoint (fun _ => 0) (-1) := by
  obtain ⟨Z, M, hZ, hZ0, -, -, heq⟩ := exists_cornerFunctions
  refine ((endLimit_inv_halfPlanePoint.comp (Φ := fun a => equivRealProd (Z a.2))
    (isOpen_univ.prod (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)))
    (equivRealProdCLM.contDiff.comp_contDiffOn (hZ.comp contDiffOn_snd fun a ha => ha.2.2))
    fun _ _ => ⟨mem_univ _, Metric.mem_ball_self one_pos⟩).congr_limit fun s _ => ?_).congr
    (T₀ := 1) fun q _ ht => ?_
  · show (0 : ℝ × ℝ) = equivRealProd (Z 0)
    rw [hZ0]
    simp [equivRealProd_apply]
    rfl
  · exact (heq q (by simp at ht; linarith)).1

/-- **The factor at the middle corner.**  The weight over the derivative of the change of
coordinates and its inverse have limits at the middle corner. -/
theorem exists_endLimit_cornerFactor : ∃ l l' : ℝ → ℂ,
    EndLimit (fun q => (triangleWeight (cornerPoint q) : ℂ) / cornerDerivative q) l (-1) ∧
      EndLimit (fun q => cornerDerivative q / (triangleWeight (cornerPoint q) : ℂ)) l' (-1) := by
  obtain ⟨Z, M, -, -, hM, hM0, heq⟩ := exists_cornerFunctions
  have hV : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, (s, (0 : ℂ)) ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 :=
    fun s _ => ⟨mem_univ _, Metric.mem_ball_self one_pos⟩
  refine ⟨_, _, (endLimit_inv_halfPlanePoint.comp (Φ := fun a => M a.1 a.2) hV
    (hM.mono inter_subset_right) hl).congr (T₀ := 1) fun q _ ht => ?_,
    (endLimit_inv_halfPlanePoint.comp (Φ := fun a => (M a.1 a.2)⁻¹) hV
      ((hM.mono inter_subset_right).inv fun a ha => hM0 a.1 a.2 ha.2.2) hl).congr (T₀ := 1)
      fun q _ ht => ?_⟩
  · exact ((heq q (by simp at ht; linarith)).2).symm
  · show _ = (M q.1 (halfPlanePoint q)⁻¹)⁻¹
    rw [(heq q (by simp at ht; linarith)).2, inv_div]

end FarFloer.Signs
