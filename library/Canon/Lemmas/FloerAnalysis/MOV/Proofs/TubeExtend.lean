/-
A tube about a closed curve which extends a given one on part of it.
-/
import Canon.Bridge.Proofs.Manifold.KnotTube
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.RoundDisc

/-!
# A tube about a closed curve that extends a given one on part of it

A local diffeomorphism of space which carries the upper two thirds of the unit circle onto a part
of a closed curve in an oriented three-manifold agrees near a smaller part with a tube about the
whole curve.

## Main results

* `FloerAnalysis.MOV.exists_tube_extending`.
-/

noncomputable section

open Set Filter Topology Metric Function Bundle Module Canon Canon.Skein
open scoped Manifold ContDiff Real

namespace FloerAnalysis.MOV

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev T3 := ℝ × (Fin 2 → ℝ)

private theorem contDiff_snd_apply (i : Fin 2) : ContDiff ℝ ∞ fun z : T3 => z.2 i :=
  (contDiff_apply ℝ ℝ i).comp contDiff_snd

private theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun p : E3 => p i :=
  contDiff_piLp_apply 2

/-! ### The standard tube about the unit circle -/

/-- Standard coordinates about the unit circle: the turn, the depth inside and the depth below. -/
private def tubeMap (z : T3) : E3 :=
  !₂[(1 - z.2 0) * Real.cos (2 * π * z.1), (1 - z.2 0) * Real.sin (2 * π * z.1), -z.2 1]

/-- The point over the horizontal plane, turned back by `a` turns. -/
private def turnedBack (a : ℝ) (p : E3) : ℂ :=
  (⟨p 0, p 1⟩ : ℂ) * Complex.exp ((-(2 * π * a) : ℝ) * Complex.I)

/-- The standard coordinates whose turn is nearest to `a`. -/
private def tubeBack (a : ℝ) (p : E3) : T3 :=
  (a + Complex.arg (turnedBack a p) / (2 * π), ![1 - Real.sqrt (p 0 ^ 2 + p 1 ^ 2), -p 2])

private theorem contDiff_tubeMap : ContDiff ℝ ∞ tubeMap := by
  have h0 := contDiff_snd_apply 0
  have h1 := contDiff_snd_apply 1
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i <;> simp [tubeMap] <;> fun_prop

private theorem tubeMap_add_int (t : ℝ) (k : ℤ) (w : Fin 2 → ℝ) :
    tubeMap (t + k, w) = tubeMap (t, w) := by
  unfold tubeMap
  rw [show 2 * π * (t + k) = 2 * π * t + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

private theorem sqrt_tubeMap {z : T3} (hz : z.2 0 ≤ 1) :
    Real.sqrt (tubeMap z 0 ^ 2 + tubeMap z 1 ^ 2) = 1 - z.2 0 := by
  have h : tubeMap z 0 ^ 2 + tubeMap z 1 ^ 2 = (1 - z.2 0) ^ 2 := by
    simp only [tubeMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 - z.2 0) ^ 2 * Real.sin_sq_add_cos_sq (2 * π * z.1)
  rw [h, Real.sqrt_sq (by linarith)]

private theorem turnedBack_tubeMap (a : ℝ) (z : T3) :
    turnedBack a (tubeMap z) = ((1 - z.2 0 : ℝ) : ℂ) *
      (Complex.cos ((2 * π * (z.1 - a) : ℝ) : ℂ) +
        Complex.sin ((2 * π * (z.1 - a) : ℝ) : ℂ) * Complex.I) := by
  have h : (⟨tubeMap z 0, tubeMap z 1⟩ : ℂ) = ((1 - z.2 0 : ℝ) : ℂ) *
      Complex.exp ((2 * π * z.1 : ℝ) * Complex.I) := by
    apply Complex.ext <;>
      simp only [tubeMap, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> rfl
  rw [turnedBack, h, mul_assoc, ← Complex.exp_add, ← Complex.exp_mul_I]
  congr 2
  push_cast
  ring

private theorem arg_turnedBack_tubeMap {a : ℝ} {z : T3} (h : |z.1 - a| < 1 / 2) (hz : z.2 0 < 1) :
    Complex.arg (turnedBack a (tubeMap z)) = 2 * π * (z.1 - a) := by
  rw [turnedBack_tubeMap]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact Complex.arg_mul_cos_add_sin_mul_I (by linarith)
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private theorem turnedBack_tubeMap_mem {a : ℝ} {z : T3} (h : |z.1 - a| < 1 / 2) (hz : z.2 0 < 1) :
    turnedBack a (tubeMap z) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩
  · rw [arg_turnedBack_tubeMap h hz]
    nlinarith [Real.pi_pos, (abs_lt.1 h).2]
  · rw [turnedBack_tubeMap, ← Complex.exp_mul_I]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)) (Complex.exp_ne_zero _)

private theorem tubeBack_tubeMap {a : ℝ} {z : T3} (h : |z.1 - a| < 1 / 2) (hz : z.2 0 < 1) :
    tubeBack a (tubeMap z) = z := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [tubeBack, arg_turnedBack_tubeMap h hz]
    field_simp
    ring
  · fin_cases i
    · simp [tubeBack, sqrt_tubeMap hz.le]
    · simp [tubeBack, tubeMap]

private theorem tubeMap_tubeBack (a : ℝ) (p : E3) : tubeMap (tubeBack a p) = p := by
  set θ := Complex.arg (turnedBack a p)
  have hn : ‖turnedBack a p‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
    rw [turnedBack, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_def,
      Complex.normSq_apply]
    congr 1
    show p 0 * p 0 + p 1 * p 1 = _
    ring
  have h : (⟨p 0, p 1⟩ : ℂ) = (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) : ℂ) *
      Complex.exp ((2 * π * (a + θ / (2 * π)) : ℝ) * Complex.I) := by
    have e : (2 * π * (a + θ / (2 * π)) : ℝ) = θ + 2 * π * a := by field_simp; ring
    rw [e, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, ← hn,
      Complex.norm_mul_exp_arg_mul_I, turnedBack, mul_assoc, ← Complex.exp_add]
    simp
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h0 h1
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [tubeMap, tubeBack]
  exacts [h0.symm, h1.symm]

private theorem norm_tubeVec_tubeMap {z : T3} (hz : z.2 0 ≤ 1) :
    ‖tubeVec (tubeMap z)‖ = ‖(⟨z.2 0, z.2 1⟩ : ℂ)‖ := by
  rw [tubeVec, sqrt_tubeMap hz]
  simp [tubeMap]

private theorem abs_le_of_tubeVec_lt {τ : ℝ} {p : E3} (h : ‖tubeVec p‖ < τ) (a : ℝ) :
    |(tubeBack a p).2 0| < τ ∧ ‖(tubeBack a p).2‖ < τ := by
  have h0 : |1 - Real.sqrt (p 0 ^ 2 + p 1 ^ 2)| < τ :=
    (Complex.abs_re_le_norm (tubeVec p)).trans_lt h
  have h1 : |-p 2| < τ := (Complex.abs_im_le_norm (tubeVec p)).trans_lt h
  refine ⟨by simpa [tubeBack] using h0,
    (pi_norm_lt_iff ((norm_nonneg _).trans_lt h)).2 fun i => ?_⟩
  fin_cases i
  · simpa [tubeBack] using h0
  · simpa [tubeBack] using h1

private theorem contDiffAt_tubeBack {a : ℝ} {p : E3} (h : turnedBack a p ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (tubeBack a) p := by
  have hc : ContDiff ℝ ∞ fun q : E3 => turnedBack a q :=
    ((Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_coord 0).prodMk (contDiff_coord 1)))).mul contDiff_const
  have hlog : ContDiffAt ℝ ∞ Complex.log (turnedBack a p) :=
    (Complex.contDiffAt_log h).restrict_scalars ℝ
  have harg : ContDiffAt ℝ ∞ (fun q => Complex.arg (turnedBack a q)) p :=
    ((Complex.imCLM.contDiff.contDiffAt.comp p (hlog.comp p hc.contDiffAt))).congr_of_eventuallyEq
      (Eventually.of_forall fun q => (Complex.log_im _).symm)
  have hne : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := fun e => by
    obtain ⟨e0, e1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 e
    apply Complex.slitPlane_ne_zero h
    rw [turnedBack, show (⟨p 0, p 1⟩ : ℂ) = 0 from Complex.ext (pow_eq_zero_iff two_ne_zero |>.1 e0)
      (pow_eq_zero_iff two_ne_zero |>.1 e1), zero_mul]
  refine (contDiffAt_const.add (harg.div_const _)).prodMk (contDiffAt_pi.2 fun i => ?_)
  have h0 := contDiff_coord 0
  have h1 := contDiff_coord 1
  fin_cases i
  · exact contDiffAt_const.sub (((h0.pow 2).add (h1.pow 2)).contDiffAt.sqrt hne)
  · exact (contDiff_coord 2).neg.contDiffAt

/-- The standard coordinates near the turn `a`, as a partial diffeomorphism. -/
private def tubePart (a : ℝ) : PartialDiffeomorph 𝓘(ℝ, T3) (𝓡 3) T3 E3 ∞ where
  toFun := tubeMap
  invFun := tubeBack a
  source := {z | |z.1 - a| < 1 / 2 ∧ z.2 0 < 1}
  target := turnedBack a ⁻¹' Complex.slitPlane
  map_source' z hz := turnedBack_tubeMap_mem hz.1 hz.2
  map_target' p hp := by
    obtain ⟨harg, hne⟩ := Complex.mem_slitPlane_iff_arg.1 hp
    refine ⟨?_, ?_⟩
    · have h1 := Complex.neg_pi_lt_arg (turnedBack a p)
      have h2 := lt_of_le_of_ne (Complex.arg_le_pi (turnedBack a p)) harg
      simp only [tubeBack, add_sub_cancel_left]
      rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
      linarith [abs_lt.2 ⟨h1, h2⟩]
    · have : 0 < Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
        refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun e => hne ?_
        have h := (Real.sqrt_eq_zero (by positivity)).1 e.symm
        obtain ⟨e0, e1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
        rw [turnedBack, show (⟨p 0, p 1⟩ : ℂ) = 0 from
          Complex.ext (pow_eq_zero_iff two_ne_zero |>.1 e0) (pow_eq_zero_iff two_ne_zero |>.1 e1),
          zero_mul]
      show (tubeBack a p).2 0 < 1
      simp only [tubeBack, Matrix.cons_val_zero]
      linarith
  left_inv' z hz := tubeBack_tubeMap hz.1 hz.2
  right_inv' p _ := tubeMap_tubeBack a p
  open_source := (isOpen_lt (f := fun z : T3 => |z.1 - a|) (by fun_prop) continuous_const).inter
    (isOpen_lt (contDiff_snd_apply 0).continuous continuous_const)
  open_target := Complex.isOpen_slitPlane.preimage
    ((Complex.equivRealProdCLM.symm.continuous.comp
      ((contDiff_coord 0).continuous.prodMk (contDiff_coord 1).continuous)).mul continuous_const)
  contMDiffOn_toFun := contDiff_tubeMap.contMDiff.contMDiffOn
  contMDiffOn_invFun p hp := (contDiffAt_tubeBack hp).contMDiffAt.contMDiffWithinAt

private theorem exists_int_of_tubeMap_eq {z z' : T3} (hz : z.2 0 < 1) (hz' : z'.2 0 < 1)
    (h : tubeMap z = tubeMap z') : z.2 = z'.2 ∧ ∃ k : ℤ, z.1 = z'.1 + k := by
  have hr := congrArg (fun p : E3 => Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) h
  simp only [sqrt_tubeMap hz.le, sqrt_tubeMap hz'.le] at hr
  have hw : z.2 = z'.2 := funext fun i => by
    fin_cases i
    · show z.2 0 = z'.2 0
      linarith
    · have := congrArg (fun p : E3 => p 2) h
      simpa [tubeMap] using this
  refine ⟨hw, ?_⟩
  have hne : 1 - z'.2 0 ≠ 0 := by linarith
  have hc := congrArg (fun p : E3 => p 0) h
  have hs := congrArg (fun p : E3 => p 1) h
  simp [tubeMap, hw] at hc hs
  have hc' := hc.resolve_right hne
  have hs' := hs.resolve_right hne
  have h1 : Real.cos (2 * π * (z.1 - z'.1)) = 1 := by
    rw [show 2 * π * (z.1 - z'.1) = 2 * π * z.1 - 2 * π * z'.1 by ring, Real.cos_sub, hc', hs']
    linear_combination Real.sin_sq_add_cos_sq (2 * π * z'.1)
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h1
  exact ⟨k, by nlinarith [Real.pi_pos]⟩

private theorem planePoint_exp (s : ℝ) :
    planePoint (Complex.exp (s * Complex.I)) = tubeMap (s / (2 * π), 0) := by
  simp only [planePoint, tubeMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Pi.zero_apply, sub_zero, one_mul, neg_zero]
  rw [show 2 * π * (s / (2 * π)) = s by field_simp]

/-! ### The parameters of the given part -/

/-- The differential of a map which is periodic in the turn is periodic. -/
private theorem differential_shift {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N] {f : T3 → N} (hf : ∀ t (k : ℤ) w, f (t + k, w) = f (t, w)) {t : ℝ}
    (k : ℤ) {w : Fin 2 → ℝ} (hd : MDifferentiableAt 𝓘(ℝ, T3) (𝓡 3) f (t, w)) :
    differential 𝓘(ℝ, T3) (𝓡 3) f (t + k, w) = differential 𝓘(ℝ, T3) (𝓡 3) f (t, w) := by
  have hsh := ((hasFDerivAt_id (𝕜 := ℝ) (t + k, w)).add_const
    ((-k : ℝ), (0 : Fin 2 → ℝ))).hasMFDerivAt
  have e : id (t + k, w) + ((-k : ℝ), (0 : Fin 2 → ℝ)) = (t, w) := by simp
  rw [← e] at hd
  have h := hd.hasMFDerivAt.comp (f := fun x : T3 => id x + ((-k : ℝ), (0 : Fin 2 → ℝ))) _ hsh
  rw [e] at h
  have heq : (f ∘ fun x : T3 => id x + ((-k : ℝ), (0 : Fin 2 → ℝ))) = f := funext fun x => by
    show f (x.1 + (-k : ℝ), x.2 + 0) = f x
    simpa using hf x.1 (-k) x.2
  rw [heq] at h
  exact h.mfderiv.trans (ContinuousLinearMap.comp_id _)

/-- The turns where the sine is more than `-1 / 2` are those less than a third away from the
quarter, up to whole turns. -/
private theorem exists_int_abs_lt_third {t : ℝ} (h : -1 / 2 < Real.sin (2 * π * t)) :
    ∃ k : ℤ, |t - k - 1 / 4| < 1 / 3 := by
  refine ⟨round (t - 1 / 4), ?_⟩
  have hr : |t - round (t - 1 / 4) - 1 / 4| ≤ 1 / 2 := by
    rw [show t - round (t - 1 / 4) - 1 / 4 = t - 1 / 4 - round (t - 1 / 4) by ring]
    exact abs_sub_round _
  by_contra! hb
  have hc : Real.cos (2 * π * |t - round (t - 1 / 4) - 1 / 4|) ≤ Real.cos (2 * π * (1 / 3)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  rw [show 2 * π * (1 / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three,
    ← abs_of_pos Real.two_pi_pos, ← abs_mul, Real.cos_abs,
    show 2 * π * (t - round (t - 1 / 4) - 1 / 4) =
      2 * π * t - π / 2 - (round (t - 1 / 4) : ℤ) * (2 * π) by ring,
    Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi_div_two] at hc
  linarith

private theorem sin_gt_of_abs_lt_third {t : ℝ} (h : |t - 1 / 4| < 1 / 3) :
    -1 / 2 < Real.sin (2 * π * t) := by
  have hc : Real.cos (2 * π * (1 / 3)) < Real.cos (2 * π * |t - 1 / 4|) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  rw [show 2 * π * (1 / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three,
    ← abs_of_pos Real.two_pi_pos, ← abs_mul, Real.cos_abs,
    show 2 * π * (t - 1 / 4) = 2 * π * t - π / 2 by ring, Real.cos_sub_pi_div_two] at hc
  linarith

/-- A periodic cut off which is one where the sine is at least `a` and whose support lies where
it is at least `b`. -/
private theorem exists_sinCutoff {a b : ℝ} (h : b < a) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Periodic β 1 ∧ (∀ t, β t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, a ≤ Real.sin (2 * π * t) → β t = 1) ∧
      ∀ t ∈ tsupport β, b ≤ Real.sin (2 * π * t) := by
  refine ⟨fun t => Real.smoothTransition ((Real.sin (2 * π * t) - b) / (a - b)),
    Real.smoothTransition.contDiff.comp (((Real.contDiff_sin.comp
      (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _), fun t => ?_,
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t ht => ?_,
    fun t ht => ?_⟩
  · simp [mul_add, Real.sin_add_two_pi]
  · exact Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 h)).2 (by linarith))
  · refine closure_minimal (fun u hu => ?_) (isClosed_le continuous_const
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))) ht
    by_contra hlt
    simp only [mem_ofPred_eq, not_le] at hlt
    change Real.sin (2 * π * u) < b at hlt
    exact hu (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

/-! ### The tube -/

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- A tube in the turn and two normal coordinates about a closed curve which agrees with `θ`
where the sine of the turn is at least `-1 / 3`, when `θ` is given where it is more than
`-1 / 2`. -/
private theorem exists_turnTube (o₁ : Canon.ManifoldOrientation (𝓡 3) M) {g : ℝ → M}
    (hg : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ g) (hgper : Periodic g 1)
    (hgi : ∀ t t', g t = g t' → ∃ k : ℤ, t = t' + k)
    (hgd : ∀ t, curveVelocity (𝓡 3) g t ≠ 0) {θ : T3 → M} {Θ : Set T3} (hΘ : IsOpen Θ)
    (hθper : ∀ t (k : ℤ) w, θ (t + k, w) = θ (t, w))
    (hθ : ∀ z ∈ Θ, IsLocalDiffeomorphAt 𝓘(ℝ, T3) (𝓡 3) ∞ θ z)
    (hΘ0 : ∀ t, -1 / 2 < Real.sin (2 * π * t) → (t, 0) ∈ Θ)
    (hθ0 : ∀ t, (t, 0) ∈ Θ → θ (t, 0) = g t) :
    ∃ (ψ : T3 → M) (ε : ℝ), 0 < ε ∧ (∀ t (k : ℤ) w, ψ (t + k, w) = ψ (t, w)) ∧
      (∀ t, ψ (t, 0) = g t) ∧
      (∀ t w, -1 / 3 ≤ Real.sin (2 * π * t) → ‖w‖ < ε → ψ (t, w) = θ (t, w)) ∧
      (∀ t w, ‖w‖ < ε → IsLocalDiffeomorphAt 𝓘(ℝ, T3) (𝓡 3) ∞ ψ (t, w)) ∧
      ∀ z z' : T3, ‖z.2‖ < ε → ‖z'.2‖ < ε → ψ z = ψ z' →
        z.2 = z'.2 ∧ ∃ k : ℤ, z.1 = z'.1 + k := by
  classical
  have hE : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hT : finrank ℝ T3 = 3 := by simp
  set U : Set ℝ := {t | -1 / 2 < Real.sin (2 * π * t)}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hθs : ContMDiffOn 𝓘(ℝ, T3) (𝓡 3) ∞ θ Θ := fun z hz => (hθ z hz).contMDiffAt.contMDiffWithinAt
  have hθd : ∀ z ∈ Θ, MDifferentiableAt 𝓘(ℝ, T3) (𝓡 3) θ z := fun z hz =>
    (hθ z hz).contMDiffAt.mdifferentiableAt (by simp)
  let Dp : ℝ → T3 →L[ℝ] E3 := fun t => differential 𝓘(ℝ, T3) (𝓡 3) θ (t, 0)
  -- an orientation for which the frame of the given part is positive
  obtain ⟨oT, hoT⟩ : ∃ oT : Orientation ℝ T3 (Fin (finrank ℝ T3)),
      IsPositiveFrame oT (triple hT ((1 : ℝ), (0 : Fin 2 → ℝ)) (0, ![1, 0]) (0, ![0, 1])) := by
    have : Nonempty (Fin (finrank ℝ T3)) := ⟨Fin.cast hT.symm 0⟩
    have hli : LinearIndependent ℝ
        (triple hT ((1 : ℝ), (0 : Fin 2 → ℝ)) (0, ![1, 0]) (0, ![0, 1])) := by
      refine (linearIndependent_triple_iff hT).2 (Fintype.linearIndependent_iff.2 fun c hc i => ?_)
      simp [Fin.sum_univ_three, Prod.ext_iff, funext_iff, Fin.forall_fin_two] at hc
      fin_cases i <;> simp [hc]
    let B := basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)
    refine ⟨B.orientation, ?_⟩
    have h := isPositiveFrame_orientation_self B
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at h
  set J : Set T3 := (fun t : ℝ => (t, (0 : Fin 2 → ℝ))) '' Ioo (-1 / 12) (7 / 12)
  have hJ : IsPreconnected J := isPreconnected_Ioo.image _ (Continuous.continuousOn (by fun_prop))
  have hJU : ∀ t ∈ Ioo (-1 / 12 : ℝ) (7 / 12), t ∈ U := fun t ht =>
    sin_gt_of_abs_lt_third (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hJΘ : ∀ z ∈ J, z ∈ Θ := fun z ⟨t, ht, hz⟩ => hz ▸ hΘ0 t (hJU t ht)
  have hJq : ((1 / 4 : ℝ), (0 : Fin 2 → ℝ)) ∈ J := ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : Canon.ManifoldOrientation (𝓡 3) M,
      PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace oT) o θ (1 / 4, 0) :=
    (preservesOrientationAt_or_neg (bijective_differential (hθ _ (hJΘ _ hJq)) (by simp))).elim
      (fun h => ⟨o₁, h⟩) fun h => ⟨-o₁, h⟩
  have hframe : ∀ t ∈ U, IsPositiveFrame (o.orient (g t))
      (triple hE (Dp t (1, 0)) (Dp t (0, ![1, 0])) (Dp t (0, ![0, 1]))) := by
    intro t ht
    obtain ⟨k, hk⟩ := exists_int_abs_lt_third ht
    obtain ⟨h1, h2⟩ := abs_lt.1 hk
    have hm : t - k ∈ Ioo (-1 / 12 : ℝ) (7 / 12) := ⟨by linarith, by linarith⟩
    have hmJ : ((t - k, 0) : T3) ∈ J := ⟨_, hm, rfl⟩
    have hpres := ho.of_isPreconnected hJ
      (fun z hz => (hθ z (hJΘ z hz)).contMDiffAt.of_le (by simp))
      (fun z hz => bijective_differential (hθ z (hJΘ z hz)) (by simp)) hJq hmJ
    have h : IsPositiveFrame (o.orient (θ (t - k, 0))) (triple hE
        (differential 𝓘(ℝ, T3) (𝓡 3) θ (t - k, 0) (1, 0))
        (differential 𝓘(ℝ, T3) (𝓡 3) θ (t - k, 0) (0, ![1, 0]))
        (differential 𝓘(ℝ, T3) (𝓡 3) θ (t - k, 0) (0, ![0, 1]))) := by
      obtain ⟨hdim, hiff⟩ := hpres
      refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun i => ?_)) ((hiff _).1 hoT)
      obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast hE.symm j = i := ⟨Fin.cast hE i, by simp⟩
      fin_cases j <;> simp [frameMap, triple]
    rw [hθ0 _ (hJΘ _ hmJ), show g (t - k) = g t by
      simpa using hgper.sub_int_mul_eq (x := t) k] at h
    have e : Dp t = differential 𝓘(ℝ, T3) (𝓡 3) θ (t - k, 0) := by
      have := differential_shift hθper (t := t - k) k (hθd _ (hJΘ _ hmJ))
      rwa [sub_add_cancel] at this
    rw [e]
    exact h
  have hvel : ∀ t ∈ U, (curveVelocity (𝓡 3) g t : E3) = Dp t (1, 0) := fun t ht => by
    have h := (hθd _ (hΘ0 t ht)).hasMFDerivAt.comp (f := fun u : ℝ => (id u, (0 : Fin 2 → ℝ))) t
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : Fin 2 → ℝ) t)).hasMFDerivAt
    have he : g =ᶠ[𝓝 t] θ ∘ fun u : ℝ => (id u, (0 : Fin 2 → ℝ)) := by
      filter_upwards [hU.mem_nhds ht] with u hu using (hθ0 u (hΘ0 u hu)).symm
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t (1 : ℝ) = _
    rw [he.mfderiv_eq, h.mfderiv]
    rfl
  have hacross : ∀ t ∈ U, ∀ v,
      differential 𝓘(ℝ, Fin 2 → ℝ) (𝓡 3) (fun w => θ (t, w)) 0 v = Dp t (0, v) := fun t ht v => by
    have h := (hθd _ (hΘ0 t ht)).hasMFDerivAt.comp (f := fun w : Fin 2 → ℝ => (t, id w)) 0
      ((hasFDerivAt_const t (0 : Fin 2 → ℝ)).prodMk (hasFDerivAt_id 0)).hasMFDerivAt
    change mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 3) (θ ∘ fun w : Fin 2 → ℝ => (t, id w)) 0 v = _
    rw [h.mfderiv]
    rfl
  -- a framing which follows the given part
  obtain ⟨β', hβ', hβ'per, -, hβ'1, hβ's⟩ :=
    exists_sinCutoff (show (-7 / 16 : ℝ) < -3 / 8 by norm_num)
  obtain ⟨β, hβ, hβper, hβ01, hβ1, hβs⟩ :=
    exists_sinCutoff (show (-3 / 8 : ℝ) < -1 / 3 by norm_num)
  have hsuppU : ∀ t ∈ tsupport β', t ∈ U := fun t ht => by
    show -1 / 2 < Real.sin (2 * π * t)
    linarith [hβ's t ht]
  let zb : ℝ × ℝ → TangentBundle (𝓡 3) M := fun p => ⟨g p.2, 0⟩
  let sect : ℝ × ℝ → TangentBundle 𝓘(ℝ, T3) T3 := fun p =>
    ⟨(p.2, 0), (0, β' p.2 • ![1, 0])⟩
  let b₀ : ℝ × ℝ → TangentBundle (𝓡 3) M := fun p =>
    if β' p.2 = 0 then zb p else tangentMap 𝓘(ℝ, T3) (𝓡 3) θ (sect p)
  have hne0 : ∀ {t}, β' t ≠ 0 → t ∈ U := fun {t} h => hsuppU t (subset_tsupport _ h)
  have hb₀p : ∀ p, (b₀ p).proj = g p.2 := fun p => by
    simp only [b₀]
    split_ifs with h
    exacts [rfl, hθ0 _ (hΘ0 _ (hne0 h))]
  have hb₀U : ∀ p : ℝ × ℝ, p.2 ∈ U →
      b₀ p = tangentMap 𝓘(ℝ, T3) (𝓡 3) θ (sect p) := fun p hp => by
    by_cases h : β' p.2 = 0
    · simp only [b₀, if_pos h]
      refine TotalSpace.ext (hθ0 _ (hΘ0 _ hp)).symm (heq_of_eq ?_)
      change (0 : E3) = Dp p.2 (0, β' p.2 • ![1, 0])
      rw [h, zero_smul, Prod.mk_zero_zero, map_zero]
    · exact if_neg h
  have hb₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ b₀ := fun p => by
    by_cases hp : p.2 ∈ tsupport β'
    · have hUo : IsOpen (Prod.snd ⁻¹' U : Set (ℝ × ℝ)) := hU.preimage continuous_snd
      have hTm := (hθs.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hΘ.uniqueMDiffOn).congr
        fun q hq => (tangentMapWithin_eq_tangentMap (hΘ.uniqueMDiffWithinAt hq)
          (hθd _ hq)).symm
      have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.2, (0 : Fin 2 → ℝ)),
          ((0 : ℝ), β' q.2 • (![1, 0] : Fin 2 → ℝ))) :=
        (contDiff_snd.prodMk contDiff_const).prodMk
          (contDiff_const.prodMk ((hβ'.comp contDiff_snd).smul contDiff_const))
      have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, T3)).tangent ∞ sect :=
        (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, T3))
          (n := ∞)).comp hc.contMDiff
      exact ((hTm.comp hs.contMDiffOn fun q hq => hΘ0 _ hq).congr fun q hq => hb₀U q hq
        ).contMDiffAt (hUo.mem_nhds (hsuppU _ hp))
    · refine (((contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)).comp
        (hg.comp contDiff_snd.contMDiff)) p).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport β').isOpen_compl.preimage continuous_snd).mem_nhds hp]
        with q hq
      exact if_pos (image_eq_zero_of_notMem_tsupport hq)
  have hb₀per : ∀ s, Periodic (fun t => b₀ (s, t)) 1 := fun s t => by
    simp only [b₀, hβ'per t]
    split_ifs with h
    · exact congrArg (fun x : M => (⟨x, 0⟩ : TangentBundle (𝓡 3) M)) (hgper t)
    · refine TotalSpace.ext (by simpa using hθper t 1 0) (heq_of_eq ?_)
      change Dp (t + 1) (0, β' (t + 1) • ![1, 0]) = Dp t (0, β' t • ![1, 0])
      have := differential_shift hθper (1 : ℤ) (hθd _ (hΘ0 t (hne0 h)))
      simp only [Int.cast_one] at this
      simp only [Dp, this, hβ'per t]
  have hDU : ∀ t, β' t = 1 → t ∈ U := fun t h => hne0 (by simp [h])
  have hb₀D : ∀ t, β' t = 1 → ((b₀ (0, t)).2 : E3) = Dp t (0, ![1, 0]) := fun t h => by
    rw [hb₀U (0, t) (hDU t h)]
    change Dp t (0, β' t • ![1, 0]) = _
    rw [h, one_smul]
  have hcur : (fun u => (b₀ (0, u)).proj) = g := funext fun u => hb₀p _
  obtain ⟨b', hb', hb'per, hb'p, hb'D, hb'ind⟩ := exists_framing_extend hE hb₀ hb₀per (s₀ := 0)
    (by rw [hcur]; exact hgd) (D := {t | β' t = 1})
    (isClosed_eq hβ'.continuous continuous_const)
    (fun t k ht => ((by simpa using (hβ'per.int_mul k) t : β' (t + k) = β' t)).trans ht)
    fun t ht => by
      rw [hcur]
      change LinearIndependent ℝ (M := E3) ![(curveVelocity (𝓡 3) g t : E3), ((b₀ (0, t)).2 : E3)]
      rw [hvel t (hDU t ht), hb₀D t ht]
      obtain ⟨f, -, -, hf⟩ := hframe t (hDU t ht)
      have hli := (linearIndependent_triple_iff hE).1
        (by_contra fun hn => hf.ne' (f.map_linearDependent _ hn))
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      have h := Fintype.linearIndependent_iff.1 hli ![x, y, 0] (by
        simp only [Fin.sum_univ_three]
        simpa using hxy)
      exact ⟨h 0, h 1⟩
  let b : ℝ → TangentBundle (𝓡 3) M := fun t => b' (0, t)
  have hb : ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞ b :=
    hb'.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hbp : ∀ t, (b t).proj = g t := fun t => (hb'p _).trans (hb₀p _)
  have hbcur : (fun u => (b u).proj) = g := funext hbp
  have hbind : ∀ t, LinearIndependent ℝ
      ![curveVelocity (𝓡 3) (fun u => (b u).proj) t, (b t).2] := fun t => by
    have hi := hb'ind _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [show (fun u => (b' (0, u)).proj) = g from hbcur] at hi
    have hb2 : b t = b' (0, Int.fract t) := by
      change b' (0, t) = _
      conv_lhs => rw [← Int.fract_add_floor t]
      simpa using ((hb'per 0).int_mul ⌊t⌋) (Int.fract t)
    have hv : (curveVelocity (𝓡 3) g t : E3) = curveVelocity (𝓡 3) g (Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      exact curveVelocity_add_intCast hg hgper _ _
    rw [hbcur]
    change LinearIndependent ℝ (M := E3) ![(curveVelocity (𝓡 3) g t : E3), ((b t).2 : E3)]
    rw [hv, congrArg (fun z : TangentBundle (𝓡 3) M => (z.2 : E3)) hb2]
    exact hi
  have hβU : ∀ t ∈ tsupport β, β' t = 1 ∧ t ∈ U := fun t ht =>
    ⟨hβ'1 t (hβs t ht), hDU t (hβ'1 t (hβs t ht))⟩
  have hb2 : ∀ t ∈ tsupport β, ((b t).2 : E3) = Dp t (0, ![1, 0]) := fun t ht => by
    change ((b' (0, t)).2 : E3) = _
    rw [hb'D (0, t) (hβU t ht).1]
    exact hb₀D t (hβU t ht).1
  obtain ⟨ψ, hψ, hψper, hψ0, hψ1, hψpos, η, hη, hψe⟩ := exists_tube hE o hb
    (hb'per 0) hbind hβ hβper hβ01 hΘ (fun t ht => hΘ0 t (hβU t ht).2) hθs
    (fun t w => by simpa using hθper t 1 w)
    (fun t h => (hθ0 t h).trans (hbp t).symm)
    (fun t ht => by rw [hacross t (hβU t ht).2, hb2 t ht])
    (fun t ht => by
      rw [hbp, hbcur, hvel t (hβU t ht).2, hb2 t ht, hacross t (hβU t ht).2]
      exact hframe t (hβU t ht).2)
  let K : Canon.FramedLink (𝓡 3) M :=
    { numComponents := 1
      band := fun _ => b
      isFramedLinkBand := ⟨fun _ => hb, fun _ => hb'per 0, fun i j s t h => by
        rw [hbp, hbp] at h
        obtain ⟨k, hk⟩ := hgi t s h.symm
        exact ⟨Subsingleton.elim (α := Fin 1) i j, k, hk⟩, fun _ => hbind⟩ }
  obtain ⟨ε₀, hε₀, hεd, hεi⟩ := exists_tube_radius hE o K (ψ := fun _ => ψ) (fun _ => hψ)
    (fun _ => hψper) (fun _ => hψ0) fun c t => by
      rw [tubeFrame_middle hE hψ, hψ1, show (fun t => ψ (t, 0)) = fun u => (b u).proj from
        funext hψ0]
      exact hψpos t
  have hinj : ∀ z z' : T3, ‖z.2‖ ≤ ε₀ → ‖z'.2‖ ≤ ε₀ → ψ z = ψ z' →
      z.2 = z'.2 ∧ ∃ k : ℤ, z.1 = z'.1 + k := fun z z' hw hw' h => by
    obtain ⟨-, hww, k, hk⟩ := hεi ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ z.1 z'.1 z.2 z'.2 hw hw' h
    exact ⟨hww, -k, by rw [hk]; push_cast; ring⟩
  refine ⟨ψ, min ε₀ η, lt_min hε₀ hη, fun t k w => ?_, fun t => (hψ0 t).trans (hbp t),
    fun t w ht hw => hψe t w (hw.trans_le (min_le_right _ _)) (hβ1 t ht), fun t w hw => ?_,
    fun z z' hw hw' => hinj z z' (hw.le.trans (min_le_left _ _)) (hw'.le.trans (min_le_left _ _))⟩
  · simpa using (show Periodic (fun t => ψ (t, w)) 1 from fun t => hψper t w).int_mul k t
  · refine isLocalDiffeomorphAt_of_injOn
      (U := {z : T3 | |z.1 - t| < 1 / 2 ∧ ‖z.2‖ < ε₀})
      ((isOpen_lt (f := fun z : T3 => |z.1 - t|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun z : T3 => ‖z.2‖) (by fun_prop) continuous_const))
      hψ.contMDiffOn (fun z hz z' hz' h => ?_) (fun z hz => ?_)
      ⟨by simp, hw.trans_le (min_le_left _ _)⟩
    · obtain ⟨hww, k, hk⟩ := hinj z z' hz.2.le hz'.2.le h
      refine Prod.ext ?_ hww
      have h1 := abs_lt.1 hz.1
      have h2 := abs_lt.1 hz'.1
      have h3 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
      rw [hk, this, Int.cast_zero, add_zero]
    · have hi : Injective (differential 𝓘(ℝ, T3) (𝓡 3) ψ z) :=
        (hεd ⟨0, Nat.one_pos⟩ z.1 z.2 hz.2.le).2
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (differential 𝓘(ℝ, T3) (𝓡 3) ψ z).toLinearMap) (hT.trans hE.symm)).1 hi⟩

/-- **A tube which extends a given part.** A closed curve in an oriented three-manifold and a
parametrisation about the arc of the unit circle over height `-1 / 2` which carries it to the
curve give a tube about the curve which is the given parametrisation over height `-1 / 4`. -/
theorem exists_tube_extending (o : Manifold.Orientation (𝓡 3) M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ (2 * π))
    (hinj : InjOn γ (Ico 0 (2 * π))) (hd : ∀ t, mfderiv 𝓘(ℝ) (𝓡 3) γ t ≠ 0)
    {g₀ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (hg₀ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g₀ g₀.source)
    (hg₀' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g₀.symm g₀.target)
    (h₀ : ∀ t : ℝ, -1 / 2 ≤ Real.sin t → planePoint (Complex.exp (t * Complex.I)) ∈ g₀.source ∧
      g₀ (planePoint (Complex.exp (t * Complex.I))) = γ t) :
    ∃ (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M) (τ : ℝ), 0 < τ ∧ τ < 1 ∧
      (∀ p, ‖tubeVec p‖ < τ → p ∈ g.source) ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ g g.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ g.symm g.target ∧
      (∀ t : ℝ, g (planePoint (Complex.exp (t * Complex.I))) = γ t) ∧
      ∀ p, ‖tubeVec p‖ < τ → -1 / 4 ≤ p 1 → g p = g₀ p := by
  have h2π := Real.two_pi_pos
  set c : ℝ → M := fun t => γ (2 * π * t)
  have hlin : ContDiff ℝ ∞ fun t : ℝ => 2 * π * t := contDiff_const.mul contDiff_id
  have hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c := hγ.comp hlin.contMDiff
  have hcper : Periodic c 1 := fun t => by simpa [c, mul_add] using hper (2 * π * t)
  have hci : ∀ t t', c t = c t' → ∃ k : ℤ, t = t' + k := fun t t' h => by
    have hfr : ∀ u, c (Int.fract u) = c u := fun u => by
      show c (u - ⌊u⌋) = c u
      simpa using hcper.sub_int_mul_eq (x := u) ⌊u⌋
    have hm : ∀ u : ℝ, 2 * π * Int.fract u ∈ Ico 0 (2 * π) := fun u =>
      ⟨mul_nonneg h2π.le (Int.fract_nonneg u), by nlinarith [Int.fract_lt_one u]⟩
    have := mul_left_cancel₀ h2π.ne'
      (hinj (hm t) (hm t') ((hfr t).trans (h.trans (hfr t').symm)))
    exact ⟨⌊t⌋ - ⌊t'⌋, by rw [Int.fract, Int.fract] at this; push_cast; linarith⟩
  have hcd : ∀ t, curveVelocity (𝓡 3) c t ≠ 0 := fun t h => by
    have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hcomp := (hγ.mdifferentiableAt (by simp) (x := 2 * π * t)).hasMFDerivAt.comp t
      hl.hasFDerivAt.hasMFDerivAt
    let D : ℝ →L[ℝ] E3 := mfderiv 𝓘(ℝ) (𝓡 3) γ (2 * π * t)
    have h' : (mfderiv 𝓘(ℝ) (𝓡 3) c t) (1 : ℝ) = (0 : E3) := h
    rw [show c = γ ∘ fun u : ℝ => 2 * π * u from rfl, hcomp.mfderiv] at h'
    replace h' : D ((1 : ℝ) • (2 * π)) = 0 := h'
    refine hd (2 * π * t) (show D = 0 from ContinuousLinearMap.ext_ring ?_)
    rw [one_smul, show (2 * π : ℝ) = (2 * π) • (1 : ℝ) by simp, map_smul, smul_eq_zero] at h'
    simpa using h'.resolve_left h2π.ne'
  have h₁ : ∀ t, -1 / 2 ≤ Real.sin (2 * π * t) →
      tubeMap (t, 0) ∈ g₀.source ∧ g₀ (tubeMap (t, 0)) = c t := fun t ht => by
    have h := h₀ (2 * π * t) ht
    rwa [planePoint_exp, show 2 * π * t / (2 * π) = t by field_simp] at h
  let Φ₀ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞ :=
    ⟨g₀.toPartialEquiv, g₀.open_source, g₀.open_target, hg₀, hg₀'⟩
  set Θ : Set T3 := tubeMap ⁻¹' g₀.source ∩
    {z | z.2 0 < 1 ∧ -1 / 2 < Real.sin (2 * π * z.1)}
  have hΘ : IsOpen Θ := (g₀.open_source.preimage contDiff_tubeMap.continuous).inter
    ((isOpen_lt (contDiff_snd_apply 0).continuous continuous_const).inter
      (isOpen_lt continuous_const
      (Real.continuous_sin.comp (continuous_const.mul continuous_fst))))
  have hθ : ∀ z ∈ Θ, IsLocalDiffeomorphAt 𝓘(ℝ, T3) (𝓡 3) ∞ (g₀ ∘ tubeMap) z := fun z hz => by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, T3) (𝓡 3) ∞ tubeMap z :=
      ⟨tubePart z.1, ⟨by simp, hz.2.1⟩, fun _ _ => rfl⟩
    have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g₀ (tubeMap z) :=
      ⟨Φ₀, hz.1, fun _ _ => rfl⟩
    exact h1.comp (K := 𝓡 3) (P := M) h2
  obtain ⟨ψ, ε, hε, hψper, hψ0, hψθ, hψd, hψi⟩ := exists_turnTube o.toOther hc hcper hci hcd hΘ
    (fun t k w => congrArg g₀ (tubeMap_add_int t k w)) hθ
    (fun t ht => ⟨(h₁ t ht.le).1, by simp, ht⟩)
    fun t ht => (h₁ t ht.2.2.le).2
  set τ := min ε (1 / 4)
  have hτ : 0 < τ := lt_min hε (by norm_num)
  set U : Set E3 := {p | ‖tubeVec p‖ < τ}
  have hU : IsOpen U := isOpen_lt continuous_tubeVec.norm continuous_const
  set F : E3 → M := fun p => ψ (tubeBack 0 p)
  have hw1 : ∀ {p}, p ∈ U → ∀ a, (tubeBack a p).2 0 < 1 / 4 ∧ ‖(tubeBack a p).2‖ < ε :=
    fun {p} hp a => ⟨((le_abs_self _).trans_lt (abs_le_of_tubeVec_lt hp a).1).trans_le
      (min_le_right _ _), (abs_le_of_tubeVec_lt hp a).2.trans_le (min_le_left _ _)⟩
  have hF : ∀ {p}, p ∈ U → ∀ a, F p = ψ (tubeBack a p) := fun {p} hp a => by
    obtain ⟨hw, k, hk⟩ := exists_int_of_tubeMap_eq ((hw1 hp 0).1.trans (by norm_num))
      ((hw1 hp a).1.trans (by norm_num)) ((tubeMap_tubeBack 0 p).trans (tubeMap_tubeBack a p).symm)
    show ψ (tubeBack 0 p) = _
    rw [show tubeBack 0 p = ((tubeBack a p).1 + k, (tubeBack a p).2) from Prod.ext hk hw, hψper]
  have hFd : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ F U := fun ⟨p, hp⟩ => by
    set a := (tubeBack 0 p).1
    have hz : |(tubeBack 0 p).1 - a| < 1 / 2 := by simp [a]
    have hz0 : (tubeBack 0 p).2 0 < 1 := (hw1 hp 0).1.trans (by norm_num)
    have hmem : p ∈ (tubePart a).target := by
      have h := turnedBack_tubeMap_mem hz hz0
      rwa [tubeMap_tubeBack] at h
    have h1 : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, T3) ∞ (tubeBack a) p :=
      ⟨(tubePart a).symm, hmem, fun _ _ => rfl⟩
    have h2 := hψd (tubeBack a p).1 (tubeBack a p).2 (hw1 hp a).2
    obtain ⟨Φ, hΦ, hΦe⟩ := h1.comp (K := 𝓡 3) (P := M) h2
    exact ⟨{ toPartialEquiv := (Φ.toOpenPartialHomeomorph.restrOpen U hU).toPartialEquiv
             open_source := Φ.open_source.inter hU
             open_target := (Φ.toOpenPartialHomeomorph.restrOpen U hU).open_target
             contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
             contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left },
      ⟨hΦ, hp⟩, fun q hq => (hF hq.2 a).trans (hΦe hq.1)⟩
  have hFi : InjOn F U := fun p hp q hq h => by
    obtain ⟨hw, k, hk⟩ := hψi _ _ (hw1 hp 0).2 (hw1 hq 0).2 h
    rw [← tubeMap_tubeBack 0 p, ← tubeMap_tubeBack 0 q,
      show tubeBack 0 p = ((tubeBack 0 q).1 + k, (tubeBack 0 q).2) from Prod.ext hk hw,
      tubeMap_add_int]
  let e : PartialEquiv E3 M := hFi.toPartialEquiv F U
  have hloc : ∀ p (hp : p ∈ U), ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞, p ∈ Φ.source ∧
      F '' U ∈ 𝓝 (F p) ∧ e.symm =ᶠ[𝓝 (F p)] Φ.symm ∧ F p ∈ Φ.target := fun p hp => by
    obtain ⟨Φ, hpΦ, he⟩ := hFd ⟨p, hp⟩
    have hW : Φ.toOpenPartialHomeomorph '' (Φ.source ∩ U) ∈ 𝓝 (F p) :=
      (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hU)
        inter_subset_left).mem_nhds ⟨p, ⟨hpΦ, hp⟩, (he hpΦ).symm⟩
    refine ⟨Φ, hpΦ, mem_of_superset hW ?_, mem_of_superset hW ?_, he hpΦ ▸ Φ.map_source hpΦ⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, hq.2, he hq.1⟩
    · rintro _ ⟨q, hq, rfl⟩
      show e.symm (Φ q) = Φ.symm (Φ q)
      rw [← he hq.1]
      exact (e.left_inv hq.2).trans ((Φ.left_inv hq.1).symm.trans (congrArg _ (he hq.1).symm))
  let G : OpenPartialHomeomorph E3 M :=
    { toPartialEquiv := e
      open_source := hU
      open_target := isOpen_iff_mem_nhds.2 fun _ ⟨p, hp, hy⟩ => by
        obtain ⟨Φ, -, h, -⟩ := hloc p hp
        exact hy ▸ h
      continuousOn_toFun := hFd.contMDiffOn.continuousOn
      continuousOn_invFun := fun _ ⟨p, hp, hy⟩ => by
        obtain ⟨Φ, -, -, h, hm⟩ := hloc p hp
        subst hy
        exact ((Φ.contMDiffOn_invFun.continuousOn.continuousAt
          (Φ.open_target.mem_nhds hm)).congr h.symm).continuousWithinAt }
  refine ⟨G, τ, hτ, (min_le_right _ _).trans_lt (by norm_num), fun p hp => hp, hFd.contMDiffOn,
    fun y hy' => ?_, fun t => ?_, fun p hp hp1 => ?_⟩
  · obtain ⟨p, hp, hy⟩ := hy'
    obtain ⟨Φ, -, -, h, hm⟩ := hloc p hp
    subst hy
    exact ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hm)).congr_of_eventuallyEq
      h).contMDiffWithinAt
  · have hU0 : tubeMap (t / (2 * π), 0) ∈ U := by
      show ‖tubeVec (tubeMap (t / (2 * π), 0))‖ < τ
      rw [norm_tubeVec_tubeMap (by simp)]
      rw [show (⟨((t / (2 * π), 0) : T3).2 0, ((t / (2 * π), 0) : T3).2 1⟩ : ℂ) = 0 from rfl,
        norm_zero]
      exact hτ
    show F (planePoint (Complex.exp (t * Complex.I))) = γ t
    rw [planePoint_exp, hF hU0 (t / (2 * π)), tubeBack_tubeMap (by simp) (by simp), hψ0]
    show γ (2 * π * (t / (2 * π))) = γ t
    congr 1
    field_simp
  · show F p = g₀ p
    set z := tubeBack 0 p
    have he : tubeMap z = p := tubeMap_tubeBack 0 p
    have hs : -1 / 3 ≤ Real.sin (2 * π * z.1) := by
      have h1 : p 1 = (1 - z.2 0) * Real.sin (2 * π * z.1) := by
        conv_lhs => rw [← he]
        simp [tubeMap]
      have h2 := (hw1 hp 0).1
      change z.2 0 < 1 / 4 at h2
      by_contra! h3
      nlinarith
    show ψ z = g₀ p
    conv_rhs => rw [← he]
    exact hψθ z.1 z.2 hs (hw1 hp 0).2

end FloerAnalysis.MOV

end
