/-
A band about a round circle in which the translates through its top are waves.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.HS.PlaneModel
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A band about a round circle

Polar coordinates about the centre `k` of a round circle of radius `R`, the height `y` being
given by `ρ² - R² = 2 δ ρ y` for the distance `ρ` from the centre.  Then the circle with centre
`k + η` through the top and the bottom of the first is the graph of `(η / δ) cos θ`, so these
translates of the kept and old circles of a handleslide are waves, as are the translates in the
other bands.

## Main results

* `FloerAnalysis.HS.exists_roundPoint_eq`: the coordinates cover the plane minus the centre.
* `FloerAnalysis.HS.range_roundPoint_cos`: the translates as graphs.
* `FloerAnalysis.HS.isBand_roundBand`: under a disc they are band coordinates.
-/

noncomputable section

open Set Function Filter Complex
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.HS

/-- The radius at height `y`. -/
def roundRadius (R δ y : ℝ) : ℝ :=
  δ * y + Real.sqrt (R ^ 2 + (δ * y) ^ 2)

/-- A smooth function, the identity on `[-1, 1]`, with values in `[-2, 2]`. -/
def heightClamp (y : ℝ) : ℝ :=
  y * Real.smoothTransition (4 - y ^ 2)

/-- The point at the angle `θ` and the height `y`. -/
def roundPoint (k R δ : ℝ) (p : ℝ × ℝ) : ℂ :=
  k + roundRadius R δ p.2 * Complex.exp (p.1 * I)

/-- The band about the image of the circle. -/
def roundBand {S : Type*} (ψ : ℂ → S) (k R δ : ℝ) (p : ℝ × ℝ) : S :=
  ψ (roundPoint k R δ (p.1, heightClamp p.2))

/-- The clamp is the identity on the strip. -/
theorem heightClamp_of_abs_le {y : ℝ} (h : |y| ≤ 1) : heightClamp y = y := by
  rw [heightClamp, Real.smoothTransition.one_of_one_le, mul_one]
  nlinarith [(abs_le.1 h).1, (abs_le.1 h).2]

/-- The clamp is bounded by two. -/
theorem abs_heightClamp_le (y : ℝ) : |heightClamp y| ≤ 2 := by
  rcases le_or_gt |y| 2 with h | h
  · rw [heightClamp, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg y) (Real.smoothTransition.le_one _)).trans h
  · rw [heightClamp, Real.smoothTransition.zero_of_nonpos, mul_zero, abs_zero]
    · norm_num
    · nlinarith [sq_abs y, abs_nonneg y]

/-- The clamp is smooth. -/
theorem contDiff_heightClamp : ContDiff ℝ ∞ heightClamp :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))

variable {k R δ : ℝ}

/-- The radius is positive. -/
theorem roundRadius_pos (hR : 0 < R) (y : ℝ) : 0 < roundRadius R δ y := by
  unfold roundRadius
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ R ^ 2 + (δ * y) ^ 2 by positivity),
    Real.sqrt_nonneg (R ^ 2 + (δ * y) ^ 2), pow_pos hR 2]

/-- The equation of the radius. -/
theorem roundRadius_sq (R δ y : ℝ) :
    roundRadius R δ y ^ 2 - R ^ 2 = 2 * roundRadius R δ y * (δ * y) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ R ^ 2 + (δ * y) ^ 2 by positivity)
  unfold roundRadius
  linear_combination h

/-- A positive solution of the equation is the radius. -/
theorem eq_roundRadius (hR : 0 < R) {ρ y : ℝ} (hρ : 0 < ρ)
    (h : ρ ^ 2 - R ^ 2 = 2 * ρ * (δ * y)) : ρ = roundRadius R δ y := by
  have h1 := roundRadius_sq R δ y
  have h2 := roundRadius_pos (δ := δ) hR y
  have : (ρ - roundRadius R δ y) * (ρ * roundRadius R δ y + R ^ 2) = 0 := by
    linear_combination roundRadius R δ y * h - ρ * h1
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · nlinarith [mul_pos hρ h2, pow_pos hR 2]

/-- The radius increases strictly with the height. -/
theorem strictMono_roundRadius (hR : 0 < R) (hδ : 0 < δ) : StrictMono (roundRadius R δ) := by
  intro a b hab
  have hmono : ∀ u v : ℝ, u < v →
      u + Real.sqrt (R ^ 2 + u ^ 2) < v + Real.sqrt (R ^ 2 + v ^ 2) := by
    intro u v huv
    have hu := Real.sq_sqrt (show (0 : ℝ) ≤ R ^ 2 + u ^ 2 by positivity)
    have hv := Real.sq_sqrt (show (0 : ℝ) ≤ R ^ 2 + v ^ 2 by positivity)
    set p := Real.sqrt (R ^ 2 + u ^ 2)
    set q := Real.sqrt (R ^ 2 + v ^ 2)
    have hp : |u| < p := (Real.sqrt_sq_eq_abs u).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg u) (by nlinarith [pow_pos hR 2]))
    have hq : |v| < q := (Real.sqrt_sq_eq_abs v).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg v) (by nlinarith [pow_pos hR 2]))
    have := neg_abs_le u
    have := neg_abs_le v
    have hpq : (p + q) * ((v + q) - (u + p)) = (v - u) * (p + q + u + v) := by
      linear_combination hv - hu
    have h0 : 0 < (v - u) * (p + q + u + v) := mul_pos (by linarith) (by linarith)
    rw [← hpq] at h0
    have := (pos_iff_pos_of_mul_pos h0).1 (by linarith [abs_nonneg u, abs_nonneg v])
    linarith
  exact hmono _ _ (mul_lt_mul_of_pos_left hab hδ)

/-- The distance from the centre. -/
theorem norm_roundPoint_sub (hR : 0 < R) (p : ℝ × ℝ) :
    ‖roundPoint k R δ p - (k : ℂ)‖ = roundRadius R δ p.2 := by
  rw [roundPoint, add_sub_cancel_left, norm_mul, norm_real, norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (roundRadius_pos hR _).le]

/-- The values of the forms at a point of the coordinates. -/
theorem roundForm_roundPoint (a b : ℝ) (p : ℝ × ℝ) :
    roundForm a b (roundPoint k R δ p) = roundRadius R δ p.2 ^ 2 +
      2 * roundRadius R δ p.2 * Real.cos p.1 * (k - (a + b) / 2) + (k - (a + b) / 2) ^ 2 -
        ((b - a) / 2) ^ 2 := by
  rw [roundForm_eq_norm, roundPoint, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, add_re, ofReal_re, mul_re, exp_ofReal_mul_I_re, ofReal_im,
    exp_ofReal_mul_I_im, sub_im, add_im, mul_im, zero_mul, sub_zero, zero_add, add_zero]
  linear_combination roundRadius R δ p.2 ^ 2 * Real.sin_sq_add_cos_sq p.1

/-- The coordinates cover the plane minus the centre. -/
theorem exists_roundPoint_eq (hR : 0 < R) (hδ : 0 < δ) {z : ℂ} (hz : z ≠ k) :
    ∃ θ y : ℝ, roundPoint k R δ (θ, y) = z ∧
      ‖z - (k : ℂ)‖ ^ 2 - R ^ 2 = 2 * ‖z - (k : ℂ)‖ * (δ * y) := by
  have hρ : 0 < ‖z - (k : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  refine ⟨(z - k).arg, (‖z - (k : ℂ)‖ ^ 2 - R ^ 2) / (2 * ‖z - (k : ℂ)‖ * δ), ?_, by field_simp⟩
  rw [roundPoint, ← eq_roundRadius hR hρ (by field_simp)]
  rw [Complex.norm_mul_exp_arg_mul_I]
  ring

/-- **Translates through the top are waves.**  For `|η| ≤ δ` the circle with centre `k + η` and
radius `√(R² + η²)` is the graph of `(η / δ) cos θ`. -/
theorem range_roundPoint_cos (hR : 0 < R) (hδ : 0 < δ) {η : ℝ} :
    range (fun θ => roundPoint k R δ (θ, η / δ * Real.cos θ)) =
      roundCircle (k + η - Real.sqrt (R ^ 2 + η ^ 2)) (k + η + Real.sqrt (R ^ 2 + η ^ 2)) := by
  have hval : ∀ p : ℝ × ℝ, roundForm (k + η - Real.sqrt (R ^ 2 + η ^ 2))
      (k + η + Real.sqrt (R ^ 2 + η ^ 2)) (roundPoint k R δ p) =
        2 * roundRadius R δ p.2 * (δ * p.2 - η * Real.cos p.1) := fun p => by
    rw [roundForm_roundPoint]
    have h := roundRadius_sq R δ p.2
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ R ^ 2 + η ^ 2 by positivity)
    linear_combination h - hs
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨θ, rfl⟩
    simp only [roundCircle, mem_ofPred_eq]
    rw [hval]
    field_simp
    ring
  · have hzk : z ≠ k := by
      rintro rfl
      simp only [roundCircle, mem_ofPred_eq, roundForm_eq, ofReal_re, ofReal_im] at hz
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ R ^ 2 + η ^ 2 by positivity), pow_pos hR 2]
    obtain ⟨θ, y, rfl, -⟩ := exists_roundPoint_eq (k := k) hR hδ hzk
    simp only [roundCircle, mem_ofPred_eq, hval] at hz
    have hy : δ * y = η * Real.cos θ :=
      sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left (by
        have := roundRadius_pos (δ := δ) hR y
        positivity))
    refine ⟨θ, ?_⟩
    show roundPoint k R δ (θ, η / δ * Real.cos θ) = _
    congr 2
    field_simp
    linarith

/-- Equal points have equal heights and angles up to the period. -/
theorem roundPoint_inj (hR : 0 < R) (hδ : 0 < δ) {p q : ℝ × ℝ}
    (h : roundPoint k R δ p = roundPoint k R δ q) :
    p.2 = q.2 ∧ ∃ m : ℤ, p.1 - q.1 = m * (2 * Real.pi) := by
  have hr : roundRadius R δ p.2 = roundRadius R δ q.2 := by
    rw [← norm_roundPoint_sub (k := k) hR, h, norm_roundPoint_sub hR]
  have hy := (strictMono_roundRadius hR hδ).injective hr
  refine ⟨hy, ?_⟩
  simp only [roundPoint, hr, add_right_inj] at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (ofReal_ne_zero.2 (roundRadius_pos hR _).ne') h)
  refine ⟨m, ?_⟩
  have := congrArg Complex.im hm
  simp at this
  linarith

/-- The point at a height is the same after a period. -/
theorem roundPoint_add_period (θ y : ℝ) :
    roundPoint k R δ (θ + 2 * Real.pi, y) = roundPoint k R δ (θ, y) := by
  simp [roundPoint, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]

/-- The coordinates are smooth. -/
theorem contDiff_roundPoint (hR : 0 < R) : ContDiff ℝ ∞ (roundPoint k R δ) := by
  have hρ : ContDiff ℝ ∞ fun p : ℝ × ℝ => roundRadius R δ p.2 :=
    (contDiff_const.mul contDiff_snd).add ((contDiff_const.add
      ((contDiff_const.mul contDiff_snd).pow 2)).sqrt fun p => by positivity)
  exact contDiff_const.add ((ofRealCLM.contDiff.comp hρ).mul
    ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp)

/-- The derivative of the coordinates is bijective. -/
theorem bijective_fderiv_roundPoint (hR : 0 < R) (hδ : 0 < δ) (p : ℝ × ℝ) :
    Bijective (fderiv ℝ (roundPoint k R δ) p) := by
  have hpos : 0 < R ^ 2 + (δ * p.2) ^ 2 := by positivity
  have hs : HasDerivAt (fun y : ℝ => roundRadius R δ y)
      (δ + 2 * (δ * p.2) * δ / (2 * Real.sqrt (R ^ 2 + (δ * p.2) ^ 2))) p.2 := by
    have h1 : HasDerivAt (fun y : ℝ => δ * y) δ p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul δ
    have h2 := (((h1.pow 2).const_add (R ^ 2)).sqrt hpos.ne')
    exact h1.add (h2.congr_deriv (by simp))
  set d := δ + 2 * (δ * p.2) * δ / (2 * Real.sqrt (R ^ 2 + (δ * p.2) ^ 2)) with hd
  have hdpos : 0 < d := by
    have hq : |δ * p.2| < Real.sqrt (R ^ 2 + (δ * p.2) ^ 2) :=
      (Real.sqrt_sq_eq_abs _).symm.trans_lt
        (Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [pow_pos hR 2]))
    have hq0 : 0 < Real.sqrt (R ^ 2 + (δ * p.2) ^ 2) := Real.sqrt_pos.2 hpos
    rw [hd, mul_assoc, mul_div_mul_left _ _ (two_ne_zero' ℝ)]
    have : -δ < δ * p.2 * δ / Real.sqrt (R ^ 2 + (δ * p.2) ^ 2) := by
      rw [lt_div_iff₀ hq0]
      nlinarith [neg_abs_le (δ * p.2)]
    linarith
  set ρ := roundRadius R δ p.2
  set E := Complex.exp (p.1 * I)
  have hρd : HasFDerivAt (fun q : ℝ × ℝ => roundRadius R δ q.2)
      (d • ContinuousLinearMap.snd ℝ ℝ ℝ) p := hs.comp_hasFDerivAt p hasFDerivAt_snd
  have hE : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp (q.1 * I))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (E * I)) p := by
    have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (θ * I)) (E * I) p.1 := by
      simpa using ((hasDerivAt_id p.1).ofReal_comp.mul_const I).cexp
    have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_fst
    refine (h1.hasFDerivAt.comp p hfst).congr_fderiv ?_
    ext <;> simp
  have hmap : HasFDerivAt (roundPoint k R δ) ((ρ : ℂ) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (E * I) +
        E • (ofRealCLM.comp (d • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    ((ofRealCLM.hasFDerivAt.comp p hρd).mul hE).const_add (k : ℂ)
  rw [hmap.fderiv]
  set A : ℝ × ℝ →L[ℝ] ℂ := (ρ : ℂ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (E * I) +
    E • (ofRealCLM.comp (d • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hA : ∀ v : ℝ × ℝ, A v = E * (((d * v.2 : ℝ) : ℂ) + ((ρ * v.1 : ℝ) : ℂ) * I) := fun v => by
    simp [A, Complex.real_smul]
    ring
  have hinj : Injective A := by
    intro v w h
    rw [hA, hA] at h
    have h' := mul_left_cancel₀ (Complex.exp_ne_zero _) h
    have hre := congrArg Complex.re h'
    have him := congrArg Complex.im h'
    simp at hre him
    exact Prod.ext (by simpa [(roundRadius_pos (δ := δ) hR p.2).ne', ρ] using him)
      (by simpa [hdpos.ne'] using hre)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {ψ : ℂ → S} {O : Set ℂ}

/-- **Shifted coordinates give bands.**  Composed with a disc that holds them, the coordinates
with the height shifted by a periodic function of the angle are band coordinates. -/
theorem isBand_roundPoint_add (h : BP.IsDisc ψ O) (hR : 0 < R) (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgp : Periodic g (2 * Real.pi))
    (hO : ∀ θ y, |y| ≤ 2 → roundPoint k R δ (θ, y + g θ) ∈ O) :
    Isotopy.IsBand fun p : ℝ × ℝ => ψ (roundPoint k R δ (p.1, heightClamp p.2 + g p.1)) := by
  set P : ℝ × ℝ → ℂ := fun p => roundPoint k R δ (p.1, heightClamp p.2 + g p.1) with hP
  have hin : ∀ p, P p ∈ O := fun p => hO _ _ (abs_heightClamp_le _)
  have hinner : ContDiff ℝ ∞ P := (contDiff_roundPoint hR).comp
    (contDiff_fst.prodMk ((contDiff_heightClamp.comp contDiff_snd).add (hg.comp contDiff_fst)))
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ fun p => ψ (P p) :=
    contMDiffOn_univ.1 (h.contMDiffOn.comp hinner.contMDiff.contMDiffOn fun p _ => hin p)
  refine ⟨hsm, fun s t => ?_, fun p hp => ?_, fun p q hp hq he => ?_⟩
  · simp only [hgp s, roundPoint_add_period]
  · have hev : P =ᶠ[𝓝 p] fun q : ℝ × ℝ => roundPoint k R δ (q.1, q.2 + g q.1) := by
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (show p ∈ {q : ℝ × ℝ | |q.2| < 1} from hp)] with q hq
      rw [hP]
      simp only [heightClamp_of_abs_le (le_of_lt hq)]
    set c := deriv g p.1
    have hshear : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 + g q.1))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ + c • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add
        ((hg.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst))
    have hbij : Bijective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + c • ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
      refine ⟨fun v w hvw => ?_, fun v => ⟨(v.1, v.2 - c * v.1), by simp⟩⟩
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Prod.mk.injEq] at hvw
      exact Prod.ext hvw.1 (by rw [hvw.1] at hvw; linarith [hvw.2])
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hsm q) ?_
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun p => ψ (P p)) p =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (P p)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) P p) :=
      mfderiv_comp p (h.mdifferentiableAt (hin p))
        (hinner.differentiable (by simp) p).mdifferentiableAt
    have hd : fderiv ℝ (fun q : ℝ × ℝ => roundPoint k R δ (q.1, q.2 + g q.1)) p =
        (fderiv ℝ (roundPoint k R δ) (p.1, p.2 + g p.1)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ + c • ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
      (((contDiff_roundPoint hR).differentiable (by simp) _).hasFDerivAt.comp p hshear).fderiv
    rw [hcomp, mfderiv_eq_fderiv, hev.fderiv_eq, hd]
    exact (BP.bijective_of_det_ne_zero (h.det_pos _ (hin p)).ne').comp
      ((bijective_fderiv_roundPoint hR hδ _).comp hbij)
  · obtain ⟨hy, m, hm⟩ := roundPoint_inj hR hδ (h.injOn (hin p) (hin q) he)
    simp only [heightClamp_of_abs_le hp.le, heightClamp_of_abs_le hq.le] at hy hm
    refine ⟨?_, m, hm⟩
    have : g p.1 = g q.1 := by
      rw [show p.1 = q.1 + m * (2 * Real.pi) by linarith, hgp.int_mul m]
    linarith

/-- **The band.**  When the circles of heights at most two lie in the disc, the coordinates
composed with it are band coordinates. -/
theorem isBand_roundBand (h : BP.IsDisc ψ O) (hR : 0 < R) (hδ : 0 < δ)
    (hO : ∀ θ y, |y| ≤ 2 → roundPoint k R δ (θ, y) ∈ O) :
    Isotopy.IsBand (roundBand ψ k R δ) := by
  have := isBand_roundPoint_add h hR hδ (g := fun _ => 0) contDiff_const (fun _ => rfl)
    (fun θ y hy => by simpa using hO θ y hy)
  simp only [add_zero] at this
  exact this

end FloerAnalysis.HS
