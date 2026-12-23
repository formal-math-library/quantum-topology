import Canon.Bridge.Proofs.CGP.State.Johnson.PairBand
import Canon.Other.Proofs.Lemmas.Manifold.CylinderTwist

/-!
# The model of a cylinder round a point of a level

A copy of space with a small bounded image, whose vertical axis alone lies on the vertical axis and
whose cylinder of radius one half goes to the plane: the circle at height `z` goes to the circle of
radius `ρ exp (-z)`, and the inside of the cylinder goes below the plane. The circles round the
centre of a disc make the band of the disc.

## Main definitions

* `Canon.discBand`: the band round the centre of a disc.

## Main results

* `Canon.isAnnularBand_discBand`
* `Canon.exists_discModel`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Band

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The band round the centre of a disc: `(x, s)` is the point of angle `2πx` on the circle of
radius `ρ exp (-2s)`. -/
def discBand (c : ℂ → S) (ρ : ℝ) (q : ℝ × ℝ) : S :=
  c ((ρ * exp (-(2 * q.2)) : ℝ) * Complex.exp ((2 * π * q.1 : ℝ) * Complex.I))

/-- The band round the centre of an embedded disc is an annular band. -/
theorem isAnnularBand_discBand {c : ℂ → S}
    (hc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ c) (hinj : Injective c)
    (hd : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z)) {ρ : ℝ} (hρ : 0 < ρ) :
    IsAnnularBand (𝓡 2) (discBand c ρ) := by
  have key : ∀ L : ℝ × ℝ →L[ℝ] ℂ, Injective L → Bijective L := fun L h =>
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 h⟩
  set p : ℝ × ℝ → ℂ := fun q =>
    (ρ : ℂ) * Complex.exp ((-(2 * q.2) : ℝ) + Complex.I * (2 * π * q.1 : ℝ)) with hp
  have hband : discBand c ρ = c ∘ p := funext fun q => by
    simp only [discBand, p, comp_apply]
    congr 1
    rw [Complex.exp_add]
    push_cast
    ring_nf
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hd' : ∀ q, HasFDerivAt p
      ((ρ : ℂ) • (Complex.exp ((-(2 * q.2) : ℝ) + Complex.I * (2 * π * q.1 : ℝ)) •
        (Complex.ofRealCLM.comp (-((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
          Complex.I • Complex.ofRealCLM.comp ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ)))) q := by
    intro q
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => ((-(2 * q.2) : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (-((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
      Complex.ofRealCLM.hasFDerivAt.comp q ((hasFDerivAt_snd.const_mul 2).neg)
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((2 * π * q.1 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
      Complex.ofRealCLM.hasFDerivAt.comp q (hasFDerivAt_fst.const_mul (2 * π))
    exact ((h1.fun_add (h2.const_mul Complex.I)).cexp).const_mul (ρ : ℂ)
  have hps : ContDiff ℝ ∞ p :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd).neg).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_fst)))).cexp
  refine ⟨?_, fun x s => ?_, fun q q' h => ?_, fun q => ?_⟩
  · rw [hband]
    exact hc.comp hps.contMDiff
  · simp only [hband, comp_apply, p]
    congr 2
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    push_cast
    ring
  · rw [hband] at h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hρ0 (hinj h))
    have hre := congrArg Complex.re hm
    have him := congrArg Complex.im hm
    simp at hre him
    refine ⟨hre, -m, ?_⟩
    push_cast
    nlinarith [pi_pos]
  · rw [hband, mfderiv_comp q ((hc _).mdifferentiableAt (by simp))
      ((hd' q).differentiableAt.mdifferentiableAt), mfderiv_eq_fderiv, (hd' q).fderiv]
    refine (hd _).comp ?_
    have hi : Injective ((ρ : ℂ) •
        (Complex.exp ((-(2 * q.2) : ℝ) + Complex.I * (2 * π * q.1 : ℝ)) •
        (Complex.ofRealCLM.comp (-((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
          Complex.I • Complex.ofRealCLM.comp ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ)))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv' : Complex.ofRealCLM (-(2 * v.2)) + Complex.I * Complex.ofRealCLM (2 * π * v.1) = 0 :=
        ((mul_eq_zero.1 ((mul_eq_zero.1 hv).resolve_left hρ0)).resolve_left
          (Complex.exp_ne_zero _))
      have hre := congrArg Complex.re hv'
      have him := congrArg Complex.im hv'
      simp [pi_ne_zero] at hre him
      exact Prod.ext him hre
    exact key _ hi

end Band

/-- **The model cylinder.** For a positive radius a positive copy of space, with image near the
origin, whose axis alone lies on the axis, sends the cylinder of radius one half to the plane, the
circle at height `z` to the circle of radius `ρ exp (-z)`, and its inside below the plane. The axis
is run upwards. -/
theorem exists_discModel {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ ∈ Ioo (0 : ℝ) δ, ∃ g : E3 → E3, ContDiff ℝ ∞ g ∧ Injective g ∧
      (∀ p, Bijective (fderiv ℝ g p)) ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) g ∧
      (∀ p i, |g p i| < ε) ∧
      (∀ p, g p 0 = 0 ∧ g p 1 = 0 ↔ p 0 = 0 ∧ p 1 = 0) ∧
      (∀ p ∈ twistCylinder, (g p 2 ≤ 0 ↔ p 0 ^ 2 + p 1 ^ 2 ≤ (1 / 2) ^ 2) ∧
        (g p 2 = 0 ↔ p 0 ^ 2 + p 1 ^ 2 = (1 / 2) ^ 2)) ∧
      (∀ θ z : ℝ, |z| ≤ 1 → g !₂[1 / 2 * cos θ, 1 / 2 * sin θ, z] =
        !₂[ρ * exp (-z) * cos θ, ρ * exp (-z) * sin θ, 0]) ∧
      StrictMono fun z : ℝ => g !₂[0, 0, z] 2 := by
  obtain ⟨σ₀, hσ₀, hσ₀d, hσ₀I, hσ₀e⟩ := Surface.exists_height
  set σ : ℝ → ℝ := fun t => 3 * (2 * σ₀ (t / 2) - 1)
  have hσs : ContDiff ℝ ∞ σ := contDiff_const.mul
    ((contDiff_const.mul (hσ₀.comp (contDiff_id.div_const 2))).sub contDiff_const)
  have hσd : ∀ t, HasDerivAt σ (3 * deriv σ₀ (t / 2)) t := fun t =>
    ((((((hσ₀.differentiable (by simp)) (t / 2)).hasDerivAt).comp t
      ((hasDerivAt_id' t).div_const 2)).const_mul 2).sub_const 1).const_mul 3 |>.congr_deriv
        (by ring)
  have hσm : StrictMono σ := strictMono_of_deriv_pos fun t => by
    rw [(hσd t).deriv]; exact mul_pos three_pos (hσ₀d _)
  have hσb : ∀ t, |σ t| < 3 := fun t => by
    have := hσ₀I (t / 2)
    exact abs_lt.2 ⟨by simp only [σ]; linarith [this.1], by simp only [σ]; linarith [this.2]⟩
  have hσe : ∀ t, |t| ≤ 1 → σ t = t := fun t ht => by
    simp only [σ]
    rw [hσ₀e _ ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩]
    ring
  have hσ0 : σ 0 = 0 := hσe 0 (by simp)
  set e : E3 → ℝ := fun p => exp (-σ (p 2))
  have he0 : ∀ p, 0 < e p := fun p => exp_pos _
  have heb : ∀ p, e p < exp 3 := fun p => exp_lt_exp.2 (by linarith [(abs_lt.1 (hσb (p 2))).1])
  refine ⟨min 1 (min (ε / (6 * exp 3)) (ε / (73 * exp 3 ^ 2))), by positivity, fun ρ hρ => ?_⟩
  obtain ⟨hρ0, hρ'⟩ := hρ
  simp only [lt_min_iff] at hρ'
  obtain ⟨hρ1, hρa, hρb⟩ := hρ'
  set X : E3 → ℝ := fun p => 2 * ρ * e p * σ (p 0)
  set Y : E3 → ℝ := fun p => 2 * ρ * e p * σ (p 1)
  set Z : E3 → ℝ := fun p => X p ^ 2 + Y p ^ 2 - ρ ^ 2 * e p ^ 2
  set g : E3 → E3 := fun p => !₂[X p, Y p, Z p]
  have hg0 : ∀ p, g p 0 = X p := fun p => rfl
  have hg1 : ∀ p, g p 1 = Y p := fun p => rfl
  have hg2 : ∀ p, g p 2 = Z p := fun p => rfl
  have hgs : ContDiff ℝ ∞ g := by
    have hp : ∀ i, ContDiff ℝ ∞ fun x : E3 => x i := contDiff_euclidean.1 contDiff_id
    have hes : ContDiff ℝ ∞ e := (hσs.comp (hp 2)).neg.exp
    have hX : ContDiff ℝ ∞ X := (contDiff_const.mul hes).mul (hσs.comp (hp 0))
    have hY : ContDiff ℝ ∞ Y := (contDiff_const.mul hes).mul (hσs.comp (hp 1))
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [g]
    exacts [hX, hY, ((hX.pow 2).add (hY.pow 2)).sub (contDiff_const.mul (hes.pow 2))]
  -- the differential
  have hfd : ∀ p a, fderiv ℝ g p a =
      !₂[2 * ρ * e p * (deriv σ (p 0) * a 0 - σ (p 0) * deriv σ (p 2) * a 2),
        2 * ρ * e p * (deriv σ (p 1) * a 1 - σ (p 1) * deriv σ (p 2) * a 2),
        2 * X p * (2 * ρ * e p * (deriv σ (p 0) * a 0 - σ (p 0) * deriv σ (p 2) * a 2)) +
          2 * Y p * (2 * ρ * e p * (deriv σ (p 1) * a 1 - σ (p 1) * deriv σ (p 2) * a 2)) +
          2 * ρ ^ 2 * e p ^ 2 * deriv σ (p 2) * a 2] := by
    intro p a
    have hg := (hgs.differentiable (by simp) p).hasFDerivAt
    have key : ∀ (i : Fin 3) (l : E3 →L[ℝ] ℝ),
        HasFDerivAt (fun y => g y i) l p → fderiv ℝ g p a i = l a := fun i l h' =>
      DFunLike.congr_fun
        (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hg).unique h') a
    have hi : ∀ i, HasFDerivAt (fun y : E3 => σ (y i))
        (deriv σ (p i) • EuclideanSpace.proj i) p := fun i =>
      ((hσs.differentiable (by simp) (p i)).hasDerivAt).comp_hasFDerivAt
        (f := fun y : E3 => y i) p (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have he : HasFDerivAt e (e p • -(deriv σ (p 2) •
        (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ))) p :=
      (hi 2).fun_neg.exp
    have hX := (he.const_mul (2 * ρ)).fun_mul (hi 0)
    have hY := (he.const_mul (2 * ρ)).fun_mul (hi 1)
    ext i
    fin_cases i
    · refine (key 0 _ hX).trans ?_
      simp [e]; ring
    · refine (key 1 _ hY).trans ?_
      simp [e]; ring
    · refine (key 2 _ (((HasFDerivAt.pow hX 2).fun_add (HasFDerivAt.pow hY 2)).fun_sub
        ((HasFDerivAt.pow he 2).const_mul (ρ ^ 2)))).trans ?_
      simp [e, X, Y]; ring
  have hσd0 : ∀ t, deriv σ t ≠ 0 := fun t => by
    rw [(hσd t).deriv]; exact (mul_pos three_pos (hσ₀d _)).ne'
  have hinj : ∀ p, Injective (fderiv ℝ g p) := fun p =>
    (injective_iff_map_eq_zero _).2 fun a ha => by
      rw [hfd] at ha
      have h0 := congrArg (fun z : E3 => z 0) ha
      have h1 := congrArg (fun z : E3 => z 1) ha
      have h2 := congrArg (fun z : E3 => z 2) ha
      simp [hρ0.ne', (he0 p).ne'] at h0 h1 h2
      rw [h0, h1] at h2
      simp [hρ0.ne', (he0 p).ne', hσd0] at h2
      simp [h2, hσd0] at h0 h1
      ext i; fin_cases i <;> simp [h0, h1, h2]
  have hbij : ∀ p, Bijective (fderiv ℝ g p) := fun p =>
    ⟨hinj p, (LinearMap.injective_iff_surjective (f := (fderiv ℝ g p).toLinearMap)).1 (hinj p)⟩
  refine ⟨g, hgs, fun p q h => ?_, hbij, fun p => ?_, fun p i => ?_, fun p => ?_, fun p hp => ?_,
    fun θ z hz => ?_, fun z z' h => ?_⟩
  · have h0 : X p = X q := congrArg (fun z : E3 => z 0) h
    have h1 : Y p = Y q := congrArg (fun z : E3 => z 1) h
    have h2 : Z p = Z q := congrArg (fun z : E3 => z 2) h
    simp only [Z, h0, h1, sub_right_inj] at h2
    have hep : e p = e q := (pow_left_inj₀ (he0 p).le (he0 q).le two_ne_zero).1
      (mul_left_cancel₀ (pow_ne_zero 2 hρ0.ne') h2)
    have hp2 : σ (p 2) = σ (q 2) := neg_injective (exp_injective hep)
    have hne : 2 * ρ * e q ≠ 0 := by positivity
    simp only [X, Y, hep] at h0 h1
    ext i; fin_cases i
    exacts [hσm.injective (mul_left_cancel₀ hne h0), hσm.injective (mul_left_cancel₀ hne h1),
      hσm.injective hp2]
  · refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => hgs.contMDiff.contMDiffAt.of_le (by simp))
      (fun y _ => by rw [differential, mfderiv_eq_fderiv]; exact hbij y)
      (mem_univ 0) ?_ (mem_univ p)
    show PreservesOrientation (differential (𝓡 3) (𝓡 3) g 0).toLinearMap
      (euclideanOrientation 3) (euclideanOrientation 3)
    rw [differential, mfderiv_eq_fderiv, preservesOrientation_self_iff_det_pos,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hfd, hσ0, e, X, Y]
    have hd0 : 0 < deriv σ 0 := by rw [(hσd 0).deriv]; exact mul_pos three_pos (hσ₀d _)
    positivity
  · have hXY : ∀ t, |2 * ρ * e p * σ t| < ρ * (6 * exp 3) := fun t => by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ρ * e p)]
      calc 2 * ρ * e p * |σ t| ≤ 2 * ρ * e p * 3 :=
            mul_le_mul_of_nonneg_left (hσb t).le (by positivity)
        _ < ρ * (6 * exp 3) := by nlinarith [heb p]
    have hε6 : ρ * (6 * exp 3) < ε := (lt_div_iff₀ (by positivity)).1 hρa
    fin_cases i
    · exact (hXY _).trans hε6
    · exact (hXY _).trans hε6
    · show |Z p| < ε
      have hε2 : ρ * (73 * exp 3 ^ 2) < ε := (lt_div_iff₀ (by positivity)).1 hρb
      have hρρ : ρ ^ 2 * exp 3 ^ 2 ≤ ρ * exp 3 ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have hX2 : X p ^ 2 ≤ 36 * (ρ ^ 2 * exp 3 ^ 2) := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hXY (p 0)).le 2
        rw [sq_abs] at this
        simp only [X]; linarith
      have hY2 : Y p ^ 2 ≤ 36 * (ρ ^ 2 * exp 3 ^ 2) := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hXY (p 1)).le 2
        rw [sq_abs] at this
        simp only [Y]; linarith
      have he2 : ρ ^ 2 * e p ^ 2 ≤ ρ ^ 2 * exp 3 ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (he0 p).le (heb p).le 2) (sq_nonneg _)
      have hpos : (0 : ℝ) < ρ * exp 3 ^ 2 := by positivity
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg (X p), sq_nonneg (Y p), sq_nonneg (ρ * e p)]
  · rw [hg0, hg1]
    simp only [X, Y, mul_eq_zero, hρ0.ne', (he0 p).ne', OfNat.ofNat_ne_zero, false_or]
    exact ⟨fun h => ⟨hσm.injective (h.1.trans hσ0.symm), hσm.injective (h.2.trans hσ0.symm)⟩,
      fun h => ⟨by rw [h.1, hσ0], by rw [h.2, hσ0]⟩⟩
  · have hxy : |p 0| ≤ 1 ∧ |p 1| ≤ 1 :=
      ⟨(sq_le_one_iff_abs_le_one _).1 (by nlinarith [hp.1]),
        (sq_le_one_iff_abs_le_one _).1 (by nlinarith [hp.1])⟩
    have hZ : Z p = (2 * ρ * e p) ^ 2 * (p 0 ^ 2 + p 1 ^ 2 - (1 / 2) ^ 2) := by
      simp only [Z, X, Y, hσe _ hxy.1, hσe _ hxy.2]
      ring
    have hpos : 0 < (2 * ρ * e p) ^ 2 := by positivity
    rw [hg2, hZ]
    exact ⟨⟨fun h => sub_nonpos.1 (nonpos_of_mul_nonpos_right h hpos), fun h =>
      mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.2 h)⟩,
      (mul_eq_zero_iff_left hpos.ne').trans sub_eq_zero⟩
  · have hc : |(2 : ℝ)⁻¹ * cos θ| ≤ 1 ∧ |(2 : ℝ)⁻¹ * sin θ| ≤ 1 := by
      constructor <;> rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] <;>
        linarith [abs_cos_le_one θ, abs_sin_le_one θ]
    ext i
    fin_cases i <;> simp [g, X, Y, Z, e, hσe _ hz, hσe _ hc.1, hσe _ hc.2] <;>
      nlinarith [sin_sq_add_cos_sq θ]
  · show Z !₂[0, 0, z] < Z !₂[0, 0, z']
    have := hσm h
    simp [Z, X, Y, e, hσ0]
    exact mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (exp_lt_exp.2 (by linarith)) (exp_pos _).le two_ne_zero) (by positivity)

end Canon

end
