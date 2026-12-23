import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.Meridian
import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.Transition
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Pipes along a sheet

In a chart let the circles of all radii between `r / e` and `r e` about a segment of the first
line lie in `O`; the sheet itself may wander inside them.  A pipe of such circles joins a small
normal circle over one end to one over the other end, turning about on the way: a dual disc at
one end gives a meridian disc of the same radius at the other, and a meridian disc a dual one.

## Main definitions

* `DiscEmbedding.pipeMap`: the thickened pipe, in exponential polar coordinates.

## Main results

* `DiscEmbedding.exists_pipe_meridian`: dual discs are piped to meridian discs.
* `DiscEmbedding.exists_pipe_dual`: meridian discs are piped to dual discs.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The place of the pipe over the segment from `a` to `b`, as a function of the height `s`. -/
def pipePlace (a b : ℝ) (s : ℝ) : ℝ :=
  b + (a - b) * Real.smoothTransition (1 / 2 - (s + 1))

/-- The exponent of the radius of the pipe. -/
def pipeBend (s : ℝ) : ℝ := smoothAbs (s + 1) - 1

/-- The radius of the pipe. -/
def pipeRadius (r κ : ℝ) (s : ℝ) : ℝ := r * Real.exp (κ * pipeBend s)

/-- The thickened pipe in exponential polar coordinates `ζ = s + i θ`. -/
def pipeMap (a b r κ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (⟨pipePlace a b p.1.re + r * deriv pipeBend p.1.re * p.2.re, r * p.2.im⟩,
    ((pipeRadius r κ p.1.re + -κ * deriv (pipePlace a b) p.1.re * p.2.re : ℝ) : ℂ) *
      Complex.exp (p.1.im * Complex.I))

variable {a b r κ : ℝ}

theorem contDiff_pipePlace (a b : ℝ) : ContDiff ℝ ∞ (pipePlace a b) :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.add contDiff_const))))

theorem contDiff_pipeBend : ContDiff ℝ ∞ pipeBend :=
  (contDiff_smoothAbs.comp (contDiff_id.add contDiff_const)).sub contDiff_const

theorem contDiff_pipeRadius (r κ : ℝ) : ContDiff ℝ ∞ (pipeRadius r κ) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_pipeBend))

theorem contDiff_pipeMap (a b r κ : ℝ) : ContDiff ℝ ∞ (pipeMap a b r κ) := by
  have hb : ContDiff ℝ ∞ (deriv pipeBend) :=
    (contDiff_infty_iff_deriv.1 contDiff_pipeBend).2
  have hp : ContDiff ℝ ∞ (deriv (pipePlace a b)) :=
    (contDiff_infty_iff_deriv.1 (contDiff_pipePlace a b)).2
  have hs : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have hu : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hv : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hθ : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  refine ContDiff.prodMk ?_ ?_
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((((contDiff_pipePlace a b).comp hs).add ((contDiff_const.mul (hb.comp hs)).mul hu)).prodMk
        (contDiff_const.mul hv))
  · exact (Complex.ofRealCLM.contDiff.comp (((contDiff_pipeRadius r κ).comp hs).add
      ((contDiff_const.mul (hp.comp hs)).mul hu))).mul
        ((Complex.contDiff_exp (𝕜 := ℝ)).comp
          ((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const))

theorem pipePlace_of_ge {s : ℝ} (h : -(1 / 2) ≤ s) : pipePlace a b s = b := by
  rw [pipePlace, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem pipePlace_of_le {s : ℝ} (h : s ≤ -(3 / 2)) : pipePlace a b s = a := by
  rw [pipePlace, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem pipePlace_mem_uIcc (a b s : ℝ) : pipePlace a b s ∈ uIcc a b := by
  set t := Real.smoothTransition (1 / 2 - (s + 1))
  have h0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have h1 : t ≤ 1 := Real.smoothTransition.le_one _
  rw [mem_uIcc]
  rcases le_total a b with h | h
  · left
    constructor <;> simp only [pipePlace] <;> nlinarith
  · right
    constructor <;> simp only [pipePlace] <;> nlinarith

theorem deriv_pipePlace_neg_one (a b : ℝ) : deriv (pipePlace a b) (-1) = -2 * (a - b) := by
  have h : HasDerivAt (pipePlace a b) (-2 * (a - b)) (-1) := by
    have h1 : HasDerivAt (fun s : ℝ => 1 / 2 - (s + 1)) (-1) (-1) :=
      ((hasDerivAt_id (-1 : ℝ)).add_const 1).const_sub (1 / 2)
    have h2 := ((HasDerivAt.comp (-1 : ℝ)
      (by norm_num; exact hasDerivAt_smoothTransition_half) h1).const_mul (a - b)).const_add b
    exact (h2.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  exact h.deriv

theorem pipeBend_of_ge {s : ℝ} (h : -(1 / 2) ≤ s) : pipeBend s = s := by
  rw [pipeBend, smoothAbs_of_ge (by linarith)]
  ring

theorem pipeBend_of_le {s : ℝ} (h : s ≤ -(3 / 2)) : pipeBend s = -s - 2 := by
  rw [pipeBend, smoothAbs_of_le (by linarith)]
  ring

theorem deriv_pipeBend_of_gt {s : ℝ} (h : -(1 / 2) < s) : deriv pipeBend s = 1 := by
  rw [(show pipeBend =ᶠ[𝓝 s] fun t => t from
    Filter.eventually_of_mem (Ioi_mem_nhds h) fun t ht =>
    pipeBend_of_ge (le_of_lt ht)).deriv_eq, deriv_id'']

theorem deriv_pipeBend_of_lt {s : ℝ} (h : s < -(3 / 2)) : deriv pipeBend s = -1 := by
  rw [(show pipeBend =ᶠ[𝓝 s] fun t => -t - 2 from
    Filter.eventually_of_mem (Iio_mem_nhds h) fun t ht =>
    pipeBend_of_le (le_of_lt ht)).deriv_eq]
  simp

theorem deriv_pipePlace_of_gt {s : ℝ} (h : -(1 / 2) < s) : deriv (pipePlace a b) s = 0 := by
  rw [(show pipePlace a b =ᶠ[𝓝 s] fun _ => b from
    Filter.eventually_of_mem (Ioi_mem_nhds h) fun t ht =>
    pipePlace_of_ge (le_of_lt ht)).deriv_eq, deriv_const]

theorem deriv_pipePlace_of_lt {s : ℝ} (h : s < -(3 / 2)) : deriv (pipePlace a b) s = 0 := by
  rw [(show pipePlace a b =ᶠ[𝓝 s] fun _ => a from
    Filter.eventually_of_mem (Iio_mem_nhds h) fun t ht =>
    pipePlace_of_le (le_of_lt ht)).deriv_eq, deriv_const]

/-- The exponent stays within `[-1, 1]` on the heights in use. -/
theorem abs_pipeBend_le {s : ℝ} (h1 : -2 ≤ s) (h2 : s < 1) : |pipeBend s| ≤ 1 := by
  rcases le_or_gt (-(1 / 2)) s with h | h
  · rw [pipeBend_of_ge h, abs_le]
    constructor <;> linarith
  · rw [pipeBend, abs_le]
    have := smoothAbs_nonneg (s + 1)
    have := smoothAbs_le_abs (s + 1)
    have : |s + 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    constructor <;> linarith

theorem pipeRadius_mem (hr : 0 < r) (hκ : |κ| = 1) {s : ℝ} (h1 : -2 ≤ s) (h2 : s < 1) :
    pipeRadius r κ s ∈ Icc (r * Real.exp (-1)) (r * Real.exp 1) := by
  have h : |κ * pipeBend s| ≤ 1 := by rw [abs_mul, hκ, one_mul]; exact abs_pipeBend_le h1 h2
  obtain ⟨ha, hb⟩ := abs_le.1 h
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ha) hr.le,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hb) hr.le⟩

theorem norm_pipeMap_snd (hr : 0 < r) (ζ : ℂ) :
    ‖(pipeMap a b r κ (ζ, 0)).2‖ = pipeRadius r κ ζ.re := by
  simp [pipeMap, Complex.norm_exp_ofReal_mul_I,
    abs_of_pos (show 0 < pipeRadius r κ ζ.re from mul_pos hr (Real.exp_pos _))]

theorem pipeMap_fst (ζ : ℂ) :
    (pipeMap a b r κ (ζ, 0)).1 = ((pipePlace a b ζ.re : ℝ) : ℂ) :=
  Complex.ext (by simp [pipeMap]) (by simp [pipeMap])

/-- **The pipe is immersed along its core.** -/
theorem bijective_fderiv_pipeMap (hr : 0 < r) (hab : a ≠ b) (hκ : κ = 1 ∨ κ = -1) (ζ : ℂ) :
    Bijective (fderiv ℝ (pipeMap a b r κ) (ζ, 0)) := by
  set s := ζ.re
  set σ := pipeRadius r κ s
  have hσ : 0 < σ := mul_pos hr (Real.exp_pos _)
  set t' := deriv (pipePlace a b) s
  set f' := deriv pipeBend s
  set e := Complex.exp (ζ.im * Complex.I)
  let reF := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let reS := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let imF := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let imS := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  set L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((t' • reF + (r * f') • reS).prod (r • imS))).prod
      (((σ * κ * f') • reF + (-κ * t') • reS).smulRight e + (σ • imF).smulRight (e * Complex.I))
    with hL
  have hd : HasFDerivAt (pipeMap a b r κ) L (ζ, 0) := by
    have hs : HasFDerivAt (fun p : ℂ × ℂ => p.1.re) reF (ζ, 0) := reF.hasFDerivAt
    have hu : HasFDerivAt (fun p : ℂ × ℂ => p.2.re) reS (ζ, 0) := reS.hasFDerivAt
    have hv : HasFDerivAt (fun p : ℂ × ℂ => p.2.im) imS (ζ, 0) := imS.hasFDerivAt
    have hθ : HasFDerivAt (fun p : ℂ × ℂ => p.1.im) imF (ζ, 0) := imF.hasFDerivAt
    have hdiff : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasDerivAt f (deriv f s) s := fun f hf =>
      (hf.differentiable (by simp) s).hasDerivAt
    have hp1 : HasFDerivAt (fun p : ℂ × ℂ => pipePlace a b p.1.re) (t' • reF) (ζ, 0) :=
      HasDerivAt.comp_hasFDerivAt (f := fun p : ℂ × ℂ => p.1.re) (ζ, (0 : ℂ))
        (hdiff _ (contDiff_pipePlace a b)) hs
    have hp2 : HasFDerivAt (fun p : ℂ × ℂ => deriv (pipePlace a b) p.1.re)
        (deriv (deriv (pipePlace a b)) s • reF) (ζ, 0) :=
      HasDerivAt.comp_hasFDerivAt (f := fun p : ℂ × ℂ => p.1.re) (ζ, (0 : ℂ))
        (hdiff _ (contDiff_infty_iff_deriv.1 (contDiff_pipePlace a b)).2) hs
    have hb1 : HasFDerivAt (fun p : ℂ × ℂ => deriv pipeBend p.1.re)
        (deriv (deriv pipeBend) s • reF) (ζ, 0) :=
      HasDerivAt.comp_hasFDerivAt (f := fun p : ℂ × ℂ => p.1.re) (ζ, (0 : ℂ))
        (hdiff _ (contDiff_infty_iff_deriv.1 contDiff_pipeBend).2) hs
    have hσd : HasDerivAt (pipeRadius r κ) (σ * κ * f') s :=
      (((hdiff _ contDiff_pipeBend).const_mul κ).exp.const_mul r).congr_deriv (by
        simp only [σ, f', pipeRadius]; ring)
    have hp3 : HasFDerivAt (fun p : ℂ × ℂ => pipeRadius r κ p.1.re) ((σ * κ * f') • reF) (ζ, 0) :=
      HasDerivAt.comp_hasFDerivAt (f := fun p : ℂ × ℂ => p.1.re) (ζ, (0 : ℂ)) hσd hs
    have h1 := Complex.equivRealProdCLM.symm.hasFDerivAt.comp (ζ, (0 : ℂ))
      ((hp1.add ((hb1.const_mul r).mul hu)).prodMk (hv.const_mul r))
    have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp (ζ, (0 : ℂ))
      (hp3.add ((hp2.const_mul (-κ)).mul hu))).mul
        (((Complex.ofRealCLM.hasFDerivAt.comp (ζ, (0 : ℂ)) hθ).mul_const Complex.I).cexp))
    refine ((h1.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)).prodMk
      (h2.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_))).congr_fderiv ?_
    · exact Complex.ext (by simp) (by simp)
    · simp
    refine ContinuousLinearMap.ext fun u => Prod.ext (Complex.ext ?_ ?_) ?_
    · simp [hL, reF, reS, imS, t', f', s]
    · simp [hL, imS]
    · simp [hL, reF, reS, imF, σ, t', e, s, Complex.real_smul]
      ring
  rw [hd.fderiv]
  have hi : Injective L := (injective_iff_map_eq_zero L).2 fun u hu => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hu
    have h1r : t' * u.1.re + r * f' * u.2.re = 0 := by
      simpa [hL, reF, reS] using congrArg Complex.re h1
    have h1i : r * u.2.im = 0 := by simpa [hL, imS] using congrArg Complex.im h1
    have he0 : e ≠ 0 := Complex.exp_ne_zero _
    have h2' : ((σ * κ * f' * u.1.re + -κ * t' * u.2.re : ℝ) : ℂ) +
        ((σ * u.1.im : ℝ) : ℂ) * Complex.I = 0 := by
      refine mul_right_cancel₀ he0 ?_
      rw [zero_mul]
      refine Eq.trans ?_ h2
      simp [hL, reF, reS, imF, Complex.real_smul]
      ring
    have h2r : σ * κ * f' * u.1.re + -κ * t' * u.2.re = 0 := by
      simpa using congrArg Complex.re h2'
    have h2i : σ * u.1.im = 0 := by simpa using congrArg Complex.im h2'
    have hdet : t' ^ 2 + r * σ * f' ^ 2 ≠ 0 := by
      intro h0
      have hf : f' = 0 := by
        by_contra hf
        nlinarith [mul_pos (mul_pos hr hσ) (sq_pos_iff.2 hf), sq_nonneg t']
      have ht : t' = 0 := by simpa [hf] using h0
      have hs1 : s + 1 = 0 := by
        by_contra hne
        refine deriv_smoothAbs_ne_zero hne ?_
        rw [← hf]
        show _ = deriv (fun x => smoothAbs (x + 1) - 1) s
        rw [deriv_sub_const, deriv_comp_add_const]
      rw [show t' = deriv (pipePlace a b) s from rfl, show s = -1 by linarith,
        deriv_pipePlace_neg_one] at ht
      exact hab (by linarith)
    have hκ2 : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
    have hu1 : u.1.re = 0 := (mul_eq_zero.1 (show (t' ^ 2 + r * σ * f' ^ 2) * u.1.re = 0 by
      linear_combination t' * h1r + κ * r * f' * h2r -
        (r * σ * f' ^ 2 * u.1.re - r * f' * t' * u.2.re) * hκ2)).resolve_left hdet
    have hu2 : u.2.re = 0 := (mul_eq_zero.1 (show (t' ^ 2 + r * σ * f' ^ 2) * u.2.re = 0 by
      linear_combination σ * f' * h1r - κ * t' * h2r +
        (σ * f' * t' * u.1.re - t' ^ 2 * u.2.re) * hκ2)).resolve_left hdet
    exact Prod.ext (Complex.ext hu1 ((mul_eq_zero.1 h2i).resolve_left hσ.ne'))
      (Complex.ext hu2 ((mul_eq_zero.1 h1i).resolve_left hr.ne'))
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {O : Set M} {G g δ : ℂ × ℂ → M}

/-- **A piped disc.**  The disc `δ`, its factors flipped, is continued by the pipe. -/
theorem exists_pipe (hr : 0 < r) (hab : a ≠ b) (hκ : κ = 1 ∨ κ = -1) (fy : Bool)
    (hreg : ∀ t ∈ uIcc a b, ∀ w : ℂ, r * Real.exp (-1) ≤ ‖w‖ → ‖w‖ ≤ r * Real.exp 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ G ((t : ℂ), w) ∧ G ((t : ℂ), w) ∈ O)
    (hδ : IsRimDisc J O g δ)
    (hg : ∀ y v : ℂ, y ≠ 0 → g (flipCLM fy y, v) =
      G ((a : ℂ) + r • v, r • (‖y‖ ^ (-(κ + 1)) : ℝ) • y)) :
    ∃ δ', IsRimDisc J O (fun p => G ((b : ℂ) + r • p.2, r • (‖p.1‖ ^ (κ - 1) : ℝ) • p.1)) δ' := by
  classical
  obtain ⟨η, hη, hδg⟩ := hδ.germ
  set l := Real.exp (-2) with hl
  have hl0 : 0 < l := Real.exp_pos _
  have hl1 : l < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  set fl : ℂ × ℂ → ℂ × ℂ := fun q => (flipCLM fy (l⁻¹ • q.1), -flipCLM false q.2) with hfl
  have hfld : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fl q := fun q => by
    let L : ℂ × ℂ →L[ℝ] ℂ × ℂ := (l⁻¹ • flipCLM fy).prodMap (-flipCLM false)
    have hLe : fl = L := funext fun q => by
      simp only [fl, L, ContinuousLinearMap.coe_prodMap', Prod.map, smul_apply, neg_apply,
        map_smul]
    have hi : Injective L := (injective_iff_map_eq_zero L).2 fun u hu => by
      rw [← hLe] at hu
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hu
      have h1' := congrArg (flipCLM fy) h1
      have h2' := congrArg (flipCLM false) h2
      simp only [fl, flipCLM_flipCLM_apply, map_neg, neg_eq_zero, Prod.fst_zero, Prod.snd_zero,
        map_zero, smul_eq_zero, inv_eq_zero] at h1' h2'
      exact Prod.ext (h1'.resolve_left hl0.ne') h2'
    rw [hLe]
    have hb : Bijective L := ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun _ => L.contDiff.contMDiff.contMDiffAt)
      (by rw [mfderiv_eq_fderiv, L.fderiv]; exact hb)
  set Q : ℂ × ℂ → M := fun q => G (pipeMap a b r κ (Complex.log q.1, q.2))
  have hQeq : ∀ y v : ℂ, y ≠ 0 → pipeMap a b r κ (Complex.log y, v) =
      (⟨pipePlace a b (Real.log ‖y‖) + r * deriv pipeBend (Real.log ‖y‖) * v.re, r * v.im⟩,
        ((pipeRadius r κ (Real.log ‖y‖) + -κ * deriv (pipePlace a b) (Real.log ‖y‖) * v.re : ℝ)
          : ℂ) * (y / (‖y‖ : ℝ))) := fun y v hy => by
    simp only [pipeMap, Complex.log_re, Complex.log_im]
    refine Prod.ext rfl (congrArg (_ * ·) ?_)
    rw [eq_div_iff (by simpa using hy), mul_comm, Complex.norm_mul_exp_arg_mul_I]
  -- the pipe near its two ends
  have hends : ∀ y v : ℂ, y ≠ 0 →
      (-(1 / 2) < Real.log ‖y‖ → Q (y, v) = G ((b : ℂ) + r • v, r • (‖y‖ ^ (κ - 1) : ℝ) • y)) ∧
      (Real.log ‖y‖ < -(3 / 2) → Q (y, v) = g (flipCLM fy (l⁻¹ • y), -flipCLM false v)) := by
    intro y v hy
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · simp only [Q, hQeq y v hy, pipePlace_of_ge hs.le, deriv_pipeBend_of_gt hs,
        deriv_pipePlace_of_gt hs]
      refine congrArg G (Prod.ext (Complex.ext ?_ ?_) ?_)
      · simp
      · simp
      · rw [pipeRadius, pipeBend_of_ge hs.le, mul_comm κ, ← Real.rpow_def_of_pos hn,
          Real.rpow_sub_one hn.ne']
        simp [Complex.real_smul]
        ring
    · rw [hg _ _ (smul_ne_zero (inv_ne_zero hl0.ne') hy)]
      simp only [Q, hQeq y v hy, pipePlace_of_le hs.le, deriv_pipeBend_of_lt hs,
        deriv_pipePlace_of_lt hs]
      refine congrArg G (Prod.ext (Complex.ext ?_ ?_) ?_)
      · simp [flipCLM_apply, sheetFlip]
      · simp [flipCLM_apply, sheetFlip]
      · rw [pipeRadius, pipeBend_of_le hs.le, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl0).le,
          Real.rpow_def_of_pos (by positivity), Real.log_mul (inv_pos.2 hl0).ne' hn.ne',
          Real.log_inv, hl, Real.log_exp, smul_smul, smul_smul, ← Real.exp_neg]
        have key : r * Real.exp ((- -2 + Real.log ‖y‖) * -(κ + 1)) * Real.exp (- -2) =
            r * Real.exp (κ * (-Real.log ‖y‖ - 2)) * ‖y‖⁻¹ := by
          conv_rhs => rw [show ‖y‖⁻¹ = Real.exp (-Real.log ‖y‖) by
            rw [Real.exp_neg, Real.exp_log hn]]
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          ring_nf
        rw [key]
        simp [Complex.real_smul]
        ring
  have hQd : ∀ y : ℂ, l ≤ ‖y‖ → ‖y‖ < 2 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ Q (y, 0) ∧ Q (y, 0) ∈ O := by
    intro y hy1 hy2
    have hy : y ≠ 0 := norm_pos_iff.1 (hl0.trans_le hy1)
    have hs1 : -2 ≤ Real.log ‖y‖ := by
      simpa [hl] using Real.log_le_log hl0 hy1
    have hs2 : Real.log ‖y‖ < 1 := by
      refine (Real.log_lt_iff_lt_exp (hl0.trans_le hy1)).2 (hy2.trans ?_)
      linarith [Real.exp_one_gt_d9]
    obtain ⟨hσ1, hσ2⟩ := pipeRadius_mem (κ := κ) hr (by rcases hκ with h | h <;> simp [h]) hs1 hs2
    set ζ := Complex.log y
    have hζ : ζ.re = Real.log ‖y‖ := Complex.log_re y
    obtain ⟨hd, hmem⟩ := hreg _ (pipePlace_mem_uIcc a b ζ.re) (pipeMap a b r κ (ζ, 0)).2
      (by rwa [norm_pipeMap_snd hr, hζ]) (by rwa [norm_pipeMap_snd hr, hζ])
    rw [← pipeMap_fst (a := a) (b := b) (r := r) (κ := κ) ζ] at hd hmem
    refine ⟨?_, hmem⟩
    -- a branch of the logarithm near `y`
    set Lg : ℂ × ℂ → ℂ × ℂ := fun q => (Complex.log (q.1 / y) + ζ, q.2)
    have hLg0 : Lg (y, 0) = (ζ, 0) := by simp [Lg, div_self hy]
    have hLs : ∀ᶠ q in 𝓝 (y, (0 : ℂ)), ContDiffAt ℝ ∞ Lg q := by
      have h1 : ∀ᶠ q in 𝓝 (y, (0 : ℂ)), q.1 / y ∈ Complex.slitPlane :=
        (continuous_fst.div_const y).continuousAt.eventually_mem
          (Complex.isOpen_slitPlane.mem_nhds (by simp [div_self hy]))
      filter_upwards [h1] with q hq
      exact ((((Complex.contDiffAt_log hq).restrict_scalars ℝ).comp q
        (contDiffAt_fst.div_const y)).add contDiffAt_const).prodMk contDiffAt_snd
    have hLd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Lg (y, 0) := by
      refine isLocalDiffeomorphAt_of_leftInverse (g := fun q => (y * Complex.exp (q.1 - ζ), q.2))
        hLs (by fun_prop) ?_
      filter_upwards [continuous_fst.continuousAt.eventually_ne (x := (y, (0 : ℂ))) hy] with q hq
      simp [Lg, Complex.exp_log (div_ne_zero hq hy), mul_div_cancel₀ _ hy]
    have hPd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (pipeMap a b r κ) (ζ, 0) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun _ => (contDiff_pipeMap a b r κ).contMDiff.contMDiffAt)
        (by rw [mfderiv_eq_fderiv]; exact bijective_fderiv_pipeMap hr hab hκ ζ)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (f := fun q => pipeMap a b r κ (Lg q)) (g := G) _ _
        (IsLocalDiffeomorphAt.comp (f := Lg) (g := pipeMap a b r κ) _ _ hLd (by rwa [hLg0]))
        (by rw [hLg0]; exact hd)) ?_
    filter_upwards [continuous_fst.continuousAt.eventually_ne (x := (y, (0 : ℂ))) hy] with q hq
    show G _ = G _
    refine congrArg G ?_
    have hex : Complex.exp (Complex.log (q.1 / y) + ζ) = q.1 := by
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero hq hy), Complex.exp_log hy,
        div_mul_cancel₀ _ hy]
    have hre : (Complex.log (q.1 / y) + ζ).re = (Complex.log q.1).re := by
      rw [Complex.log_re, ← Real.log_exp (Complex.log (q.1 / y) + ζ).re, ← Complex.norm_exp, hex]
    simp only [Lg, pipeMap, hre]
    refine Prod.ext rfl (congrArg (_ * ·) ?_)
    refine mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero (Complex.log q.1).re)) ?_
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, Complex.re_add_im,
      ← hre, Complex.re_add_im, hex, Complex.exp_log hq]
  have hjoin : ∀ y : ℂ, ‖y‖ = l → (fun q => if ‖q.1‖ ≤ l then δ (fl q) else Q q) =ᶠ[𝓝 (y, 0)]
      fun q => δ (fl q) := by
    intro y hy
    have hev : ∀ᶠ q in 𝓝 (y, (0 : ℂ)), |‖l⁻¹ • q.1‖ - 1| < η ∧ ‖q.2‖ < η ∧ q.1 ≠ 0 ∧
        Real.log ‖q.1‖ < -(3 / 2) := by
      refine ((continuous_fst.const_smul l⁻¹).norm.sub continuous_const).abs.continuousAt
        |>.eventually_lt_const ?_ |>.and (continuous_snd.norm.continuousAt
          |>.eventually_lt_const ?_ |>.and ((continuous_fst.continuousAt.eventually_ne
            (norm_pos_iff.1 (by rw [hy]; exact hl0))).and ?_))
      · simpa [norm_smul, hy, abs_of_pos hl0, hl0.ne'] using hη
      · simpa using hη
      · refine ((Real.continuousAt_log (by simp [hy, hl0.ne'])).comp
          (f := fun q : ℂ × ℂ => ‖q.1‖) continuous_fst.norm.continuousAt).eventually_lt_const ?_
        rw [comp_apply, hy, hl, Real.log_exp]
        norm_num
    filter_upwards [hev] with q ⟨h1, h2, h3, h4⟩
    split_ifs
    · rfl
    · rw [(hends q.1 q.2 h3).2 h4, hfl]
      exact (hδg _ _ (by rwa [norm_flipCLM_apply])
        (by rwa [norm_neg, norm_flipCLM_apply])).symm
  have hinner : ∀ y : ℂ, ‖y‖ ≤ l →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (fun q => δ (fl q)) (y, 0) := fun y hy =>
    IsLocalDiffeomorphAt.comp (f := fl) (g := δ) _ _ (hfld _) (by
      simp only [hfl, map_zero, neg_zero]
      refine hδ.isLocalDiffeomorphAt _ ?_
      rw [norm_flipCLM_apply, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl0).le]
      exact ((inv_mul_le_one₀ hl0).2 hy).trans_lt one_lt_two)
  refine ⟨fun q => if ‖q.1‖ ≤ l then δ (fl q) else Q q, fun y hy => ?_,
    ⟨min (1 - Real.exp (-(1 / 2))) 1, lt_min (by
      linarith [Real.exp_lt_one_iff.2 (show (-(1 / 2) : ℝ) < 0 by norm_num)]) one_pos,
      fun y v hy' _ => ?_⟩, fun y hy => ?_⟩
  · rcases lt_trichotomy ‖y‖ l with hyl | hyl | hyl
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hinner y hyl.le) ?_
      filter_upwards [(continuous_fst.norm.continuousAt
        (x := (y, (0 : ℂ)))).eventually_lt_const hyl] with q hq
      exact (if_pos hq.le).symm
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hinner y hyl.le) (hjoin y hyl).symm
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hQd y hyl.le hy).1 ?_
      filter_upwards [(continuous_fst.norm.continuousAt
        (x := (y, (0 : ℂ)))).eventually_const_lt hyl] with q hq
      exact (if_neg hq.not_ge).symm
  · obtain ⟨h1, -⟩ := abs_lt.1 (hy'.trans_le (min_le_left _ _))
    have hylt : Real.exp (-(1 / 2)) < ‖y‖ := by linarith
    have hly : l < ‖y‖ := lt_trans (Real.exp_lt_exp.2 (by norm_num)) hylt
    dsimp only
    rw [if_neg hly.not_ge]
    exact (hends y v (norm_pos_iff.1 (hl0.trans hly))).1
      ((Real.lt_log_iff_exp_lt (hl0.trans hly)).2 hylt)
  · dsimp only
    split_ifs with hyl
    · simp only [hfl, map_zero, neg_zero]
      rcases hyl.lt_or_eq with h1 | h1
      · refine hδ.mem _ ?_
        rw [norm_flipCLM_apply, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl0).le]
        exact (inv_mul_lt_one₀ hl0).2 h1
      · have hy0 : y ≠ 0 := norm_pos_iff.1 (h1 ▸ hl0)
        have hs : Real.log ‖y‖ < -(3 / 2) := by rw [h1, hl, Real.log_exp]; norm_num
        rw [hδg _ _ (by simp [norm_flipCLM_apply, h1, abs_of_pos hl0, hl0.ne', hη])
          (by simpa using hη)]
        have he := (hends y 0 hy0).2 hs
        rw [map_zero, neg_zero] at he
        rw [← he]
        exact (hQd y h1.ge (by linarith)).2
    · exact (hQd y (le_of_lt (not_le.1 hyl)) (hy.trans one_lt_two)).2

/-- **Dual discs are piped to meridian discs.** -/
theorem exists_pipe_meridian (hr : 0 < r) (hab : a ≠ b)
    (hreg : ∀ t ∈ uIcc a b, ∀ w : ℂ, r * Real.exp (-1) ≤ ‖w‖ → ‖w‖ ≤ r * Real.exp 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ G ((t : ℂ), w) ∧ G ((t : ℂ), w) ∈ O)
    (hδ : IsRimDisc J O (dualGerm G a r) δ) :
    ∃ δ', IsRimDisc J O (meridianGerm G b r) δ' := by
  obtain ⟨δ', hδ'⟩ := exists_pipe (κ := 1) hr hab (Or.inl rfl) false hreg hδ fun y v hy => by
    refine congrArg G (Prod.ext rfl ?_)
    rw [show (-((1 : ℝ) + 1)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, flipCLM_apply]
    simp only [sheetFlip, Bool.false_eq_true, if_false, Complex.real_smul]
    congr 1
    rw [inv_eq_one_div, div_eq_iff (by simpa using hy), Complex.ofReal_zpow, mul_assoc,
      Complex.mul_conj', zpow_neg, zpow_ofNat, inv_mul_cancel₀]
    exact pow_ne_zero 2 (by simpa using hy)
  exact ⟨δ', hδ'.congr ⟨1, one_pos, fun y v _ _ => by simp [meridianGerm]⟩⟩

/-- **Meridian discs are piped to dual discs.** -/
theorem exists_pipe_dual (hr : 0 < r) (hab : a ≠ b)
    (hreg : ∀ t ∈ uIcc a b, ∀ w : ℂ, r * Real.exp (-1) ≤ ‖w‖ → ‖w‖ ≤ r * Real.exp 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ G ((t : ℂ), w) ∧ G ((t : ℂ), w) ∈ O)
    (hδ : IsRimDisc J O (meridianGerm G a r) δ) :
    ∃ δ', IsRimDisc J O (dualGerm G b r) δ' := by
  obtain ⟨δ', hδ'⟩ := exists_pipe (κ := -1) hr hab (Or.inr rfl) true hreg hδ fun y v _ => by
    simp [meridianGerm, flipCLM_apply, sheetFlip]
  refine ⟨_, (hδ'.comp (Diffeomorph.refl J M ∞) (mapsTo_id _) false true).congr
    ⟨1 / 2, by norm_num, fun y v hy _ => ?_⟩⟩
  have hn : ‖y‖ ≠ 0 := fun h => by rw [h] at hy; norm_num at hy
  refine congrArg G (Prod.ext (by simp [flipCLM_apply, sheetFlip]) ?_)
  simp only [norm_flipCLM_apply]
  rw [show ((-1 : ℝ) - 1) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, flipCLM_apply]
  simp only [sheetFlip, Bool.false_eq_true, if_false, Complex.real_smul]
  congr 1
  rw [inv_eq_one_div, eq_div_iff (norm_ne_zero_iff.1 hn), Complex.ofReal_zpow, mul_assoc,
    Complex.conj_mul', zpow_neg, zpow_ofNat, inv_mul_cancel₀]
  exact pow_ne_zero 2 (by exact_mod_cast hn)

end DiscEmbedding
