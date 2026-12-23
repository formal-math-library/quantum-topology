/-
The band about the two circles of a sphere pair.
-/
import Canon.Lemmas.FloerAnalysis.INV.SpherePair
import Canon.Lemmas.FloerAnalysis.ISO.BandPair
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A sphere pair is a band pair

In polar coordinates about the centre of the disc the circles about `± 1 / 2` have the radii
`√(1 - sin θ ^ 2 / 4) ± cos θ / 2`.  So in the band of radii `√(1 - sin θ ^ 2 / 4) + 4 t / 5`
they are the graphs of two waves, and the band misses both basepoints.

## Main results

* `FloerAnalysis.INV.isBand_sphereBand`: the band.
* `FloerAnalysis.INV.range_sphereBand_wave`: the circles as graphs.
* `FloerAnalysis.INV.IsSpherePair.exists_isBandPair`: a sphere pair is a band pair.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.INV

/-- Half the sum of the radii of the two circles in the direction `θ`. -/
def middleRadius (θ : ℝ) : ℝ :=
  √(1 - Real.sin θ ^ 2 / 4)

/-- A cut off with the value one on `[-1, 1]` and zero outside `(-11 / 10, 11 / 10)`. -/
def bandBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 11 / 10, one_pos, by norm_num⟩

/-- The band coordinates in the plane. -/
def planeBand (p : ℝ × ℝ) : ℂ :=
  ((middleRadius p.1 + 4 / 5 * (p.2 * bandBump p.2) : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I)

/-- The band in the surface. -/
def sphereBand {S : Type*} (ψ : ℂ → S) (p : ℝ × ℝ) : S :=
  ψ (planeBand p)

/-- The middle radius is between `4 / 5` and one. -/
theorem middleRadius_mem (θ : ℝ) : 4 / 5 < middleRadius θ ∧ middleRadius θ ≤ 1 := by
  have h := Real.sin_sq_le_one θ
  refine ⟨(Real.lt_sqrt (by norm_num)).2 (by nlinarith), Real.sqrt_le_one.2 ?_⟩
  nlinarith [sq_nonneg (Real.sin θ)]

/-- The middle radius has period `2π`. -/
theorem middleRadius_periodic : Periodic middleRadius (2 * π) := fun θ => by
  simp [middleRadius]

/-- The middle radius is smooth. -/
theorem contDiff_middleRadius : ContDiff ℝ ∞ middleRadius :=
  (contDiff_const.sub ((Real.contDiff_sin.pow 2).div_const 4)).sqrt fun θ => by
    nlinarith [Real.sin_sq_le_one θ]

/-- In the strip the cut off does nothing. -/
theorem bandBump_eq_one {t : ℝ} (ht : |t| ≤ 1) : (bandBump : ℝ → ℝ) t = 1 :=
  bandBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by rwa [Real.norm_eq_abs]))

/-- The coordinates in the strip. -/
theorem planeBand_eq {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    planeBand p =
      ((middleRadius p.1 + 4 / 5 * p.2 : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I) := by
  rw [planeBand, bandBump_eq_one hp, mul_one]

/-- The radius in the strip is positive. -/
theorem radius_pos {θ t : ℝ} (ht : |t| ≤ 1) : 0 < middleRadius θ + 4 / 5 * t := by
  linarith [(middleRadius_mem θ).1, (abs_le.1 ht).1]

/-- The norm of the coordinates in the strip. -/
theorem norm_planeBand {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    ‖planeBand p‖ = middleRadius p.1 + 4 / 5 * p.2 := by
  rw [planeBand_eq hp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (radius_pos hp).le]

/-- The band lies in the disc of radius two. -/
theorem planeBand_mem (p : ℝ × ℝ) : planeBand p ∈ closedBall (0 : ℂ) 2 := by
  rw [mem_closedBall_zero_iff, planeBand, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have h1 : |p.2 * bandBump p.2| ≤ 11 / 10 := by
    by_cases h : |p.2| < 11 / 10
    · rw [abs_mul, abs_of_nonneg bandBump.nonneg]
      nlinarith [bandBump.le_one (x := p.2), abs_nonneg p.2]
    · rw [bandBump.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs]; exact not_lt.1 h), mul_zero, abs_zero]
      norm_num
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  obtain ⟨h4, h5⟩ := middleRadius_mem p.1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The band in the plane is smooth. -/
theorem contDiff_planeBand : ContDiff ℝ ∞ planeBand :=
  (Complex.ofRealCLM.contDiff.comp ((contDiff_middleRadius.comp contDiff_fst).add
    (contDiff_const.mul (contDiff_snd.mul (bandBump.contDiff.comp contDiff_snd))))).mul
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp

/-- In the strip the derivative of the band is injective. -/
theorem injective_fderiv_planeBand {p : ℝ × ℝ} (hp : |p.2| < 1) :
    Injective (fderiv ℝ planeBand p) := by
  set a := deriv middleRadius p.1
  set r := middleRadius p.1 + 4 / 5 * p.2
  have hr : HasFDerivAt (fun q : ℝ × ℝ => middleRadius q.1 + 4 / 5 * q.2)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + (4 / 5 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((contDiff_middleRadius.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
      hasFDerivAt_fst).add (hasFDerivAt_snd.const_mul (4 / 5))
  have he : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp (q.1 * Complex.I))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (Complex.exp (p.1 * Complex.I) * Complex.I)) p := by
    have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I))
        (Complex.exp (p.1 * Complex.I) * Complex.I) p.1 := by
      simpa using ((hasDerivAt_id p.1).ofReal_comp.mul_const Complex.I).cexp
    refine (h1.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv ?_
    ext <;> simp
  have hev : planeBand =ᶠ[𝓝 p] fun q => ((middleRadius q.1 + 4 / 5 * q.2 : ℝ) : ℂ) *
      Complex.exp (q.1 * Complex.I) := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ => |q.2|)
      continuous_const).mem_nhds hp] with q hq
    exact planeBand_eq hq.le
  rw [(((Complex.ofRealCLM.hasFDerivAt.comp p hr).mul he).congr_of_eventuallyEq hev).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h2 : ((((a * v.1 + 4 / 5 * v.2 : ℝ) : ℂ)) + (r * v.1 : ℝ) * Complex.I) *
      Complex.exp (p.1 * Complex.I) = 0 := by
    refine Eq.trans ?_ hv
    simp [r]
    ring
  have h3 := (mul_eq_zero.1 h2).resolve_right (Complex.exp_ne_zero _)
  have hre := congrArg Complex.re h3
  have him := congrArg Complex.im h3
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
    zero_add, Complex.zero_re, Complex.zero_im] at hre him
  have hv1 : v.1 = 0 := (mul_eq_zero.1 him).resolve_left (radius_pos hp.le).ne'
  exact Prod.ext hv1 (by simp only [hv1, mul_zero, zero_add] at hre; show v.2 = (0 : ℝ); linarith)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {ψ : ℂ → S} {O : Set ℂ}

/-- **The band** of a disc that contains the disc of radius two. -/
theorem isBand_sphereBand (hψ : BP.IsDisc ψ O) (hO : closedBall (0 : ℂ) 2 ⊆ O) :
    Isotopy.IsBand (sphereBand ψ) where
  contMDiff := hψ.contMDiffOn.comp_contMDiff contDiff_planeBand.contMDiff
    fun p => hO (planeBand_mem p)
  periodic θ t := by
    simp only [sphereBand, planeBand, middleRadius_periodic θ, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul (θ : ℂ)]
    rw [Complex.exp_periodic (θ * Complex.I)]
  isLocalDiffeomorphAt p hp := by
    have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) planeBand p) := by
      rw [mfderiv_eq_fderiv]
      exact ⟨injective_fderiv_planeBand hp,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ planeBand p : ℝ × ℝ →ₗ[ℝ] ℂ))
        (by simp [Complex.finrank_real_complex])).1 (injective_fderiv_planeBand hp)⟩
    exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ)))
        (Eventually.of_forall fun q => contDiff_planeBand.contMDiff.contMDiffAt) hbij)
      (hψ.isLocalDiffeomorphAt (hO (planeBand_mem p)))
  injective p q hp hq he := by
    have h := hψ.injOn (hO (planeBand_mem p)) (hO (planeBand_mem q)) he
    have hn : middleRadius p.1 + 4 / 5 * p.2 = middleRadius q.1 + 4 / 5 * q.2 := by
      rw [← norm_planeBand hp.le, ← norm_planeBand hq.le, h]
    rw [planeBand_eq hp.le, planeBand_eq hq.le, hn] at h
    have hexp := mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (radius_pos (θ := q.1) hq.le).ne') h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have hθ : p.1 - q.1 = k * (2 * π) := by
      have := congrArg Complex.im hk
      simp at this
      linarith
    refine ⟨?_, k, hθ⟩
    rw [show p.1 = q.1 + k * (2 * π) by linarith, middleRadius_periodic.int_mul k q.1] at hn
    linarith

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- **The circles as graphs** of waves in the band. -/
theorem range_sphereBand_wave (ψ : ℂ → S) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (range fun θ => sphereBand ψ (θ, Isotopy.wave (0, σ * (5 / 8)) θ)) =
      range (BP.discCircle ψ ((σ / 2 : ℝ) : ℂ)) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [BP.range_discCircle, show (fun θ => sphereBand ψ (θ, Isotopy.wave (0, σ * (5 / 8)) θ)) =
      ψ ∘ fun θ => planeBand (θ, Isotopy.wave (0, σ * (5 / 8)) θ) from rfl, range_comp]
  congr 1
  have hw : ∀ θ, |Isotopy.wave (0, σ * (5 / 8)) θ| ≤ 1 := fun θ => by
    simp only [Isotopy.wave, zero_mul, zero_add, abs_mul]
    rw [show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 5 / 8)]
    linarith [Real.abs_cos_le_one θ]
  have hr : ∀ θ, middleRadius θ + 4 / 5 * Isotopy.wave (0, σ * (5 / 8)) θ =
      middleRadius θ + σ * Real.cos θ / 2 := fun θ => by
    simp only [Isotopy.wave, zero_mul, zero_add]
    ring
  have hs : ∀ θ, middleRadius θ ^ 2 = 1 - Real.sin θ ^ 2 / 4 := fun θ =>
    Real.sq_sqrt (by nlinarith [Real.sin_sq_le_one θ])
  have key : ∀ (r θ : ℝ), (r : ℂ) * Complex.exp (θ * Complex.I) ∈ sphere ((σ / 2 : ℝ) : ℂ) 1 ↔
      (r - σ * Real.cos θ / 2) ^ 2 = middleRadius θ ^ 2 := fun r θ => by
    rw [mem_sphere_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      Complex.sq_norm, Complex.normSq_apply, hs θ, Real.sin_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero]
    have hc := Real.sin_sq_add_cos_sq θ
    constructor <;> intro h
    · linear_combination h + (-r ^ 2) * hc + ((Real.cos θ ^ 2 - 1) / 4) * hσ2
    · linear_combination h + r ^ 2 * hc + (-(Real.cos θ ^ 2 - 1) / 4) * hσ2
  refine subset_antisymm ?_ fun z hz => ⟨z.arg, ?_⟩
  · rintro _ ⟨θ, rfl⟩
    show planeBand (θ, _) ∈ _
    rw [planeBand_eq (p := (θ, Isotopy.wave (0, σ * (5 / 8)) θ)) (hw θ), hr θ, key]
    ring
  · show planeBand (z.arg, _) = z
    rw [planeBand_eq (p := (z.arg, Isotopy.wave (0, σ * (5 / 8)) z.arg)) (hw z.arg), hr]
    rw [← Complex.norm_mul_exp_arg_mul_I z, key, sq_eq_sq_iff_eq_or_eq_neg] at hz
    have h : ‖z‖ = middleRadius z.arg + σ * Real.cos z.arg / 2 := by
      rcases hz with h | h
      · linarith
      · exfalso
        have := Real.abs_cos_le_one z.arg
        have hc : σ * Real.cos z.arg ≤ 1 := by
          rcases hσ with rfl | rfl <;> linarith [(abs_le.1 this).1, (abs_le.1 this).2]
        linarith [norm_nonneg z, (middleRadius_mem z.arg).1]
    rw [← h]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- **A sphere pair is a band pair.** -/
theorem IsSpherePair.exists_isBandPair {D : PointedDiagram} (h : IsSpherePair D) :
    ∃ G, Isotopy.IsBandPair D G := by
  obtain ⟨ψ, O, q, hψ, hO, hl, hu, hw, hq⟩ := h.exists_disc
  have : Subsingleton (Fin D.d) := by rw [h.d_eq_one]; infer_instance
  have hband : Isotopy.IsBandFamily (range D.w) fun _ : Fin D.d => sphereBand ψ := by
    refine ⟨fun _ => isBand_sphereBand hψ hO, fun i j _ _ _ _ _ => Subsingleton.elim i j,
      fun _ p hp => ?_⟩
    rw [hw]
    rintro (h0 | h0)
    · have h1 := hψ.injOn (hO (planeBand_mem p)) (hO (mem_closedBall_self zero_le_two)) h0
      have := norm_planeBand hp.le
      rw [h1, norm_zero] at this
      linarith [radius_pos (θ := p.1) hp.le]
    · exact hq ⟨_, planeBand_mem p, h0⟩
  obtain ⟨G, hG, -⟩ := Isotopy.exists_isBandPair_wave hband
    (v := (0, -1 * (5 / 8))) (v' := (0, 1 * (5 / 8))) (by norm_num) (by norm_num) (by norm_num)
    (fun i => by
      rw [hl i, hband.range_bandCurve, range_sphereBand_wave ψ (Or.inr rfl)]
      norm_num)
    (fun i => by
      rw [hu i, hband.range_bandCurve, range_sphereBand_wave ψ (Or.inl rfl)]
      norm_num)
  exact ⟨G, hG⟩

end FloerAnalysis.INV
