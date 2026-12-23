/-
Coordinates of the cotangent bundle of three-space near a knot.
-/
import Canon.Lemmas.BareCurves.Phase
import Canon.Lemmas.BareCurves.SpaceTube
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The cotangent bundle of three-space near a knot

The map `tubePoint K N N' ρ` gives coordinates of the cotangent bundle of a thin tube around the
knot `K`.  The point of the tube is `K θ + x₀ N θ + x₁ N' θ`, and the covector has the values
`log |z₀|` and `-ρ im zⱼ` on the derivatives of this map.  So the canonical one-form is
`log |z₀| d (arg z₀) - ρ ∑ im zⱼ d (re zⱼ)`, and its derivative is the form of the model.

## Main results

* `BareCurves.phaseForm_fderiv`: the symplectic form in terms of the canonical one-form.
* `BareCurves.tubeForm_pos`: the form of the model is positive on complex lines.
* `BareCurves.exists_tubePoint`: the map is smooth, injective and open, the symplectic form is that
  of the model, and the zero section and the conormals of the knot are as expected.
-/

open Filter KnotContact Set Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate

noncomputable section

namespace BareCurves

variable {K : SpaceKnot} {N N' : ℝ → Space} {ρ : ℝ}

/-- The coordinates as point and covector of the tube. -/
theorem tubePoint_eq (z : Fin 3 → ℂ) : tubePoint K N N' ρ z =
    (tubeBase K N N' ((z 0).arg, fun j => (z j.succ).re),
      tubeCovector K N N' ((z 0).arg, fun j => (z j.succ).re) (Real.log ‖z 0‖)
        fun j => -(ρ * (z j.succ).im)) := by
  simp [tubePoint, tubeBase, tubeCovector, tubeSpeed, sub_eq_add_neg]

variable (hN : IsSpaceFrame K N N')
include hN

/-- The coordinates with another choice of the angle. -/
private theorem tubePoint_eq_angle {c : ℂ} (hc : c ≠ 0) {z : Fin 3 → ℂ} (hz : z 0 ≠ 0) :
    tubePoint K N N' ρ z =
      (tubeBase K N N' ((Complex.log (z 0 / c)).im + c.arg, fun j => (z j.succ).re),
        tubeCovector K N N' ((Complex.log (z 0 / c)).im + c.arg, fun j => (z j.succ).re)
          (Real.log ‖z 0‖) fun j => -(ρ * (z j.succ).im)) := by
  have h1 : (((z 0 / c).arg + c.arg : ℝ) : Real.Angle) = (z 0).arg := by
    rw [Real.Angle.coe_add, ← Complex.arg_mul_coe_angle (div_ne_zero hz hc) hc,
      div_mul_cancel₀ _ hc]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
  have h2 : (Complex.log (z 0 / c)).im + c.arg = (z 0).arg + k * (2 * Real.pi) := by
    rw [Complex.log_im]
    linarith
  rw [tubePoint_eq, h2, (tube_add_int_mul hN _ _ _).1, (tube_add_int_mul hN _ _ _).2.2]

omit hN in
/-- The pull-back of the symplectic form in terms of that of the canonical one-form. -/
theorem phaseForm_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : E → Phase}
    {z : E} (hQ : ContDiffAt ℝ ∞ Q z) {lam : E → E → ℝ} {lam' : E → E →L[ℝ] ℝ}
    (hlam : ∀ w, HasFDerivAt (fun z' => lam z' w) (lam' w) z)
    (h : ∀ᶠ z' in 𝓝 z, ∀ w, ⟪(Q z').2, (fderiv ℝ Q z' w).1⟫ = lam z' w) (v w : E) :
    phaseForm ![fderiv ℝ Q z v, fderiv ℝ Q z w] = lam' w v - lam' v w := by
  have h1 : HasFDerivAt Q (fderiv ℝ Q z) z := (hQ.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ Q) (fderiv ℝ (fderiv ℝ Q) z) z :=
    ((hQ.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h3 := (hQ.of_le (m := 2) ENat.LEInfty.out).isSymmSndFDerivAt (by simp)
  have h4 (v w : E) : lam' w v = ⟪(fderiv ℝ Q z v).2, (fderiv ℝ Q z w).1⟫ +
      ⟪(Q z).2, (fderiv ℝ (fderiv ℝ Q) z v w).1⟫ := by
    have h5 := (hasFDerivAt_snd.comp z h1).inner ℝ
      (hasFDerivAt_fst.comp z ((ContinuousLinearMap.apply ℝ Phase w).hasFDerivAt.comp z h2))
    have h6 := (h5.congr_of_eventuallyEq (h.mono fun z' h => (h w).symm)).unique (hlam w)
    rw [← h6]
    simp [fderivInnerCLM_apply, add_comm]
  rw [phaseForm_apply, liouvillePairing, h4, h4, h3.eq]
  ring

omit hN in
private theorem hasFDerivAt_apply (z : Fin 3 → ℂ) (j : Fin 3) :
    HasFDerivAt (fun z : Fin 3 → ℂ => z j) (ContinuousLinearMap.proj (R := ℝ) j) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j).hasFDerivAt

omit hN in
/-- The derivative of the logarithm of the first coordinate. -/
private theorem hasFDerivAt_log {z : Fin 3 → ℂ} (hz : z 0 ≠ 0) : ∃ L : (Fin 3 → ℂ) →L[ℝ] ℂ,
    HasFDerivAt (fun z' : Fin 3 → ℂ => Complex.log (z' 0 / z 0)) L z ∧ ∀ v, L v = v 0 / z 0 := by
  have hs : z 0 / z 0 ∈ Complex.slitPlane := by rw [div_self hz]; exact Complex.one_mem_slitPlane
  have h1 : HasDerivAt (fun w => Complex.log (w / z 0)) (1 / z 0 / (z 0 / z 0)) (z 0) :=
    HasDerivAt.clog ((hasDerivAt_id (z 0)).div_const (z 0)) hs
  refine ⟨_, HasFDerivAt.comp (f := fun z : Fin 3 → ℂ => z 0) z (h1.hasFDerivAt.restrictScalars ℝ)
    (hasFDerivAt_apply z 0), fun v => ?_⟩
  simp [div_self hz, div_eq_mul_inv]

/-- Smooth coordinates of the point of the tube near any `z`. -/
private theorem exists_angle {z : Fin 3 → ℂ} (hz : z 0 ≠ 0) :
    ∃ q : (Fin 3 → ℂ) → ℝ × (Fin 2 → ℝ), q z = ((z 0).arg, fun j => (z j.succ).re) ∧
      ContDiffAt ℝ ∞ q z ∧ (∀ w, fderiv ℝ q z w = ((w 0 / z 0).im, fun j => (w j.succ).re)) ∧
      ∀ᶠ z' in 𝓝 z, tubePoint K N N' ρ z' = (tubeBase K N N' (q z'),
        tubeCovector K N N' (q z') (Real.log ‖z' 0‖) fun j => -(ρ * (z' j.succ).im)) := by
  have hs : z 0 / z 0 ∈ Complex.slitPlane := by rw [div_self hz]; exact Complex.one_mem_slitPlane
  have hlogc : ContDiffAt ℝ ∞ (fun z' : Fin 3 → ℂ => Complex.log (z' 0 / z 0)) z :=
    ContDiffAt.comp z (f := fun z' : Fin 3 → ℂ => z' 0 / z 0)
      ((Complex.contDiffAt_log hs).restrict_scalars ℝ)
      ((contDiff_apply ℝ ℂ (0 : Fin 3)).contDiffAt.div_const (z 0))
  refine ⟨fun z' => ((Complex.log (z' 0 / z 0)).im + (z 0).arg, fun j => (z' j.succ).re),
    by simp [div_self hz],
    ((Complex.imCLM.contDiff.contDiffAt.comp z hlogc).add contDiffAt_const).prodMk
      (contDiffAt_pi.2 fun j => Complex.reCLM.contDiff.contDiffAt.comp z (by fun_prop)),
    fun w => ?_, ((continuous_apply 0).continuousAt.eventually_ne hz).mono fun z' hz' =>
      tubePoint_eq_angle (ρ := ρ) hN hz hz'⟩
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_log hz
  have h6 := ((Complex.imCLM.hasFDerivAt.comp z hL).add_const (z 0).arg).prodMk
    (hasFDerivAt_pi.2 fun j : Fin 2 =>
      Complex.reCLM.hasFDerivAt.comp z (hasFDerivAt_apply z j.succ))
  refine (DFunLike.congr_fun (HasFDerivAt.fderiv h6) w).trans ?_
  exact Prod.ext (congrArg Complex.im (hLv w)) (funext fun j => rfl)

/-- The coordinates are smooth, and the canonical one-form is that of the model. -/
private theorem contDiffAt_tubePoint {z : Fin 3 → ℂ} (hz : z 0 ≠ 0)
    (h : ⟪deriv (K 0) (z 0).arg, tubeSpeed K N N' ((z 0).arg, fun j => (z j.succ).re)⟫ ≠ 0) :
    ContDiffAt ℝ ∞ (tubePoint K N N' ρ) z ∧ ∀ w : Fin 3 → ℂ,
      ⟪(tubePoint K N N' ρ z).2, (fderiv ℝ (tubePoint K N N' ρ) z w).1⟫ =
        Real.log ‖z 0‖ * (w 0 / z 0).im - ρ * ((z 1).im * (w 1).re + (z 2).im * (w 2).re) := by
  obtain ⟨q, hqz, hq, hq', h1⟩ := exists_angle (ρ := ρ) hN hz
  have hp : ContDiffAt ℝ ∞ (fun z' : Fin 3 → ℂ => Real.log ‖z' 0‖) z :=
    ContDiffAt.log ((contDiff_apply ℝ ℂ (0 : Fin 3)).contDiffAt.norm ℝ hz) (norm_ne_zero_iff.2 hz)
  have hy : ContDiffAt ℝ ∞ (fun (z' : Fin 3 → ℂ) (j : Fin 2) => -(ρ * (z' j.succ).im)) z :=
    contDiffAt_pi.2 fun j => (contDiffAt_const.mul
      (Complex.imCLM.contDiff.contDiffAt.comp z (by fun_prop))).neg
  have h0 : ⟪deriv (K 0) (q z).1, tubeSpeed K N N' (q z)⟫ ≠ 0 := by rwa [hqz]
  have h2 := (contDiffAt_tubeCovector hN hq hp hy h0).congr_of_eventuallyEq h1
  refine ⟨h2, fun w => ?_⟩
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_tubeBase hN (q z)
  have h3 : HasFDerivAt (fun z' => (tubePoint K N N' ρ z').1) (L.comp (fderiv ℝ q z)) z :=
    (hL.comp z (hq.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      (h1.mono fun z' h => congrArg Prod.fst h)
  have h4 : (fderiv ℝ (tubePoint K N N' ρ) z w).1 = L (fderiv ℝ q z w) :=
    DFunLike.congr_fun (((ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp z
      (h2.differentiableAt (by simp)).hasFDerivAt).unique h3) w
  rw [h4, hLv, h1.self_of_nhds, inner_tubeCovector hN (q z) h0, hq']
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

omit hN in
private theorem hasFDerivAt_log_norm {z : Fin 3 → ℂ} (hz : z 0 ≠ 0) :
    ∃ L : (Fin 3 → ℂ) →L[ℝ] ℝ,
      HasFDerivAt (fun z' : Fin 3 → ℂ => Real.log ‖z' 0‖) L z ∧ ∀ v, L v = (v 0 / z 0).re := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_log hz
  refine ⟨_, ((Complex.reCLM.hasFDerivAt.comp z hL).add_const
    (Real.log ‖z 0‖)).congr_of_eventuallyEq ?_, fun v => congrArg Complex.re (hLv v)⟩
  filter_upwards [(continuous_apply 0).continuousAt.eventually_ne hz] with z' hz'
  simp [Complex.log_re, Real.log_div (norm_ne_zero_iff.2 hz') (norm_ne_zero_iff.2 hz)]

/-- The symplectic form is that of the model. -/
private theorem phaseForm_fderiv_tubePoint {z : Fin 3 → ℂ} (hz : z 0 ≠ 0)
    (h : ∀ᶠ z' : Fin 3 → ℂ in 𝓝 z, ⟪deriv (K 0) (z' 0).arg,
      tubeSpeed K N N' ((z' 0).arg, fun j => (z' j.succ).re)⟫ ≠ 0) (v w : Fin 3 → ℂ) :
    phaseForm ![fderiv ℝ (tubePoint K N N' ρ) z v, fderiv ℝ (tubePoint K N N' ρ) z w] =
      (conj (v 0) * w 0).im / ‖z 0‖ ^ 2 +
        ρ * ((conj (v 1) * w 1).im + (conj (v 2) * w 2).im) := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_log_norm hz
  have h1 (w : Fin 3 → ℂ) : ∃ M : (Fin 3 → ℂ) →L[ℝ] ℝ,
      HasFDerivAt (fun z' : Fin 3 → ℂ => Real.log ‖z' 0‖ * (w 0 / z' 0).im -
        ρ * ((z' 1).im * (w 1).re + (z' 2).im * (w 2).re)) M z ∧
        ∀ v, M v = (v 0 / z 0).re * (w 0 / z 0).im - Real.log ‖z 0‖ * (v 0 * w 0 / z 0 ^ 2).im -
          ρ * ((v 1).im * (w 1).re + (v 2).im * (w 2).re) := by
    have h1 := HasFDerivAt.comp (f := fun z : Fin 3 → ℂ => z 0) z
      (((hasDerivAt_inv hz).const_mul (w 0)).hasFDerivAt.restrictScalars ℝ) (hasFDerivAt_apply z 0)
    have h2 (j : Fin 3) : HasFDerivAt (fun z' : Fin 3 → ℂ => (z' j).im) _ z :=
      Complex.imCLM.hasFDerivAt.comp z (hasFDerivAt_apply z j)
    refine ⟨_, ((hL.mul (Complex.imCLM.hasFDerivAt.comp z h1)).sub
      ((((h2 1).mul_const (w 1).re).add ((h2 2).mul_const (w 2).re)).const_mul
        ρ)).congr_of_eventuallyEq (.of_forall fun z' => ?_), fun v => ?_⟩
    · simp [div_eq_mul_inv]
    · simp [hLv, div_eq_mul_inv]
      ring
  choose M hM hMv using h1
  rw [phaseForm_fderiv (contDiffAt_tubePoint (ρ := ρ) hN hz h.self_of_nhds).1 hM (by
    filter_upwards [h, (continuous_apply 0).continuousAt.eventually_ne hz] with z' h1 h2
    exact (contDiffAt_tubePoint hN h2 h1).2), hMv, hMv]
  have h2 : (conj (v 0) * w 0).im / ‖z 0‖ ^ 2 = (conj (v 0 / z 0) * (w 0 / z 0)).im := by
    rw [map_div₀, div_mul_div_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.div_ofReal_im]
  rw [h2, mul_comm (w 0)]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

omit hN in
/-- The form of the model is positive on complex lines. -/
theorem tubeForm_pos {a : ℝ} (ha : 0 < a) (hρ : 0 < ρ) {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    0 < (conj (v 0) * (Complex.I • v) 0).im / a +
      ρ * ((conj (v 1) * (Complex.I • v) 1).im + (conj (v 2) * (Complex.I • v) 2).im) := by
  have h1 (w : ℂ) : (conj w * (Complex.I * w)).im = ‖w‖ ^ 2 := by
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.I_mul_im, Complex.ofReal_re]
  simp only [Pi.smul_apply, smul_eq_mul, h1]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have h2 := pow_pos (norm_pos_iff.2 hj) 2
  fin_cases j <;> positivity

/-- The coordinates of a tube: smooth, injective and open, with the form of the model, and with the
two threefolds as expected. -/
theorem exists_tubePoint (hρ : 0 < ρ) : ∃ δ > 0,
    let O : Set (Fin 3 → ℂ) := {z | z 0 ≠ 0 ∧ |(z 1).re| < δ ∧ |(z 2).re| < δ}
    ContDiffOn ℝ ∞ (tubePoint K N N' ρ) O ∧ InjOn (tubePoint K N N' ρ) O ∧
      (∀ O' ⊆ O, IsOpen O' → IsOpen (tubePoint K N N' ρ '' O')) ∧
      (∀ z ∈ O, ∀ v w, phaseForm ![fderiv ℝ (tubePoint K N N' ρ) z v,
        fderiv ℝ (tubePoint K N N' ρ) z w] = (conj (v 0) * w 0).im / ‖z 0‖ ^ 2 +
          ρ * ((conj (v 1) * w 1).im + (conj (v 2) * w 2).im)) ∧
      (∀ z ∈ O, (tubePoint K N N' ρ z).2 = 0 ↔ ‖z 0‖ = 1 ∧ (z 1).im = 0 ∧ (z 2).im = 0) ∧
      (∀ b : ℝ → ℝ, b.Periodic (2 * Real.pi) → ∀ z ∈ O, tubePoint K N N' ρ z ∈ knotConormal K b ↔
        Real.log ‖z 0‖ = b (z 0).arg ∧ (z 1).re = 0 ∧ (z 2).re = 0) ∧
      ∀ t : ℝ, tubePoint K N N' ρ ![Complex.exp (t * Complex.I), 0, 0] = (K 0 t, 0) := by
  obtain ⟨δ, hδ, h1, h2⟩ := exists_tube_radius hN
  refine ⟨δ, hδ, ?_⟩
  intro O
  have hre {z : Fin 3 → ℂ} (hz : z ∈ O) : ‖fun j : Fin 2 => (z j.succ).re‖ < δ :=
    (pi_norm_lt_iff hδ).2 (Fin.forall_fin_two.2 hz.2)
  have hO : IsOpen O := by
    simp only [O, ofPred_and]
    exact (isOpen_ne_fun (continuous_apply 0) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  have h3 {z : Fin 3 → ℂ} (hz : z ∈ O) : ⟪deriv (K 0) (z 0).arg,
      tubeSpeed K N N' ((z 0).arg, fun j => (z j.succ).re)⟫ ≠ 0 := (h1 (_, _) (hre hz)).ne'
  have hform (z) (hz : z ∈ O) := phaseForm_fderiv_tubePoint (ρ := ρ) hN hz.1
    (eventually_of_mem (hO.mem_nhds hz) fun z' hz' => h3 hz')
  have hcov {q : ℝ × (Fin 2 → ℝ)} (hq : ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫ ≠ 0) {p p' : ℝ}
      {y y' : Fin 2 → ℝ} (h : tubeCovector K N N' q p y = tubeCovector K N N' q p' y') :
      p = p' ∧ y = y' := by
    have h4 (v : ℝ × (Fin 2 → ℝ)) := (inner_tubeCovector hN q hq p y v).symm.trans
      ((congrArg (⟪·, _⟫) h).trans (inner_tubeCovector hN q hq p' y' v))
    refine ⟨by simpa using h4 (1, 0), funext fun j => ?_⟩
    fin_cases j
    · simpa using h4 (0, ![1, 0])
    · simpa using h4 (0, ![0, 1])
  have hcov0 (q : ℝ × (Fin 2 → ℝ)) : tubeCovector K N N' q 0 0 = 0 := by simp [tubeCovector]
  refine ⟨fun z hz => (contDiffAt_tubePoint hN hz.1 (h3 hz)).1.contDiffWithinAt, ?_, ?_, hform,
    fun z hz => ?_, fun b hb z hz => ?_, fun t => ?_⟩
  · intro z hz z' hz' h
    rw [tubePoint_eq, tubePoint_eq, Prod.mk.injEq] at h
    obtain ⟨h5, k, hk⟩ := h2 (_, _) (_, _) (hre hz) (hre hz') h.1
    dsimp only at h5 hk
    have hk0 : k = 0 := by
      have h6 := Complex.neg_pi_lt_arg (z 0)
      have h7 := Complex.neg_pi_lt_arg (z' 0)
      have h8 := Complex.arg_le_pi (z 0)
      have h9 := Complex.arg_le_pi (z' 0)
      have h10 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h11 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
      have h12 : k < 1 := by exact_mod_cast h10
      have h13 : -1 < k := by exact_mod_cast h11
      omega
    have h6 : (z 0).arg = (z' 0).arg := by
      rw [hk0, Int.cast_zero, zero_mul] at hk
      linarith
    have h7 := h.2
    rw [← h6, ← h5] at h7
    obtain ⟨h8, h9⟩ := hcov (h3 hz) h7
    refine funext (Fin.cases (Complex.ext_norm_arg (Real.log_injOn_pos (norm_pos_iff.2 hz.1)
      (norm_pos_iff.2 hz'.1) h8) h6) fun j => Complex.ext (congrFun h5 j) ?_)
    exact mul_left_cancel₀ hρ.ne' (neg_injective (congrFun h9 j))
  · intro O' hO'O hO'
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hinj : Function.Injective (fderiv ℝ (tubePoint K N N' ρ) z) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      have h4 := tubeForm_pos (pow_pos (norm_pos_iff.2 (hO'O hz).1) 2) hρ hv0
      rw [← hform z (hO'O hz), hv, phaseForm_apply, liouvillePairing] at h4
      simp at h4
    have h4 := (contDiffAt_tubePoint (ρ := ρ) hN (hO'O hz).1 (h3 (hO'O hz))).1.hasStrictFDerivAt
      (by simp)
    set e := (LinearMap.linearEquivOfInjective (fderiv ℝ (tubePoint K N N' ρ) z).toLinearMap hinj
      (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex])).toContinuousLinearEquiv
    have h5 : HasStrictFDerivAt (tubePoint K N N' ρ) (e : (Fin 3 → ℂ) →L[ℝ] Phase) z := h4
    rw [← h5.map_nhds_eq_of_equiv]
    exact image_mem_map (hO'.mem_nhds hz)
  · rw [tubePoint_eq]
    dsimp only
    constructor
    · intro h
      obtain ⟨h5, h6⟩ := hcov (h3 hz) (h.trans (hcov0 _).symm)
      have h7 (j : Fin 2) : (z j.succ).im = 0 := by simpa [hρ.ne'] using congrFun h6 j
      exact ⟨Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 hz.1) h5, h7 0, h7 1⟩
    · rintro ⟨h5, h6⟩
      rw [h5, Real.log_one, show (fun j : Fin 2 => -(ρ * (z j.succ).im)) = 0 from
        funext (Fin.forall_fin_two.2 ⟨by simp [h6.1], by simp [h6.2]⟩), hcov0]
  · have h4 (t : ℝ) : tubeBase K N N' (t, 0) = K 0 t := by simp [tubeBase]
    have h5 (h : (fun j : Fin 2 => (z j.succ).re) = 0) : ⟪tubeCovector K N N' ((z 0).arg, 0)
        (Real.log ‖z 0‖) fun j => -(ρ * (z j.succ).im), deriv (K 0) (z 0).arg⟫ =
          Real.log ‖z 0‖ := by
      have h6 := inner_tubeCovector hN ((z 0).arg, 0) (h ▸ h3 hz) (Real.log ‖z 0‖)
        (fun j => -(ρ * (z j.succ).im)) (1, 0)
      simpa [tubeSpeed] using h6
    rw [tubePoint_eq]
    constructor
    · rintro ⟨t, h6, h7⟩
      obtain ⟨h8, k, hk⟩ := h2 (_, _) (t, 0) (hre hz) (by simpa using hδ)
        (h6.symm.trans (h4 t).symm)
      dsimp only at h7 h8 hk
      have h9 : (z 0).arg = t + k * (2 * Real.pi) := by linarith
      have h10 : deriv (K 0) t = deriv (K 0) (z 0).arg := by
        have h11 := (tube_add_int_mul hN t k 0).2.1
        simpa [tubeSpeed, h9] using h11.symm
      refine ⟨?_, congrFun h8 0, congrFun h8 1⟩
      rw [h8, h10, h5 h8] at h7
      rw [h9, hb.int_mul k t, ← h7]
    · rintro ⟨h6, h7⟩
      have h8 : (fun j : Fin 2 => (z j.succ).re) = 0 := funext (Fin.forall_fin_two.2 h7)
      refine ⟨(z 0).arg, ?_, ?_⟩
      · rw [h8, h4]
      · rw [h8, h5 h8, h6]
  · have h4 : (((Complex.exp (t * Complex.I)).arg : ℝ) : Real.Angle) = t := by
      rw [Complex.exp_mul_I]
      simpa using Complex.arg_cos_add_sin_mul_I_coe_angle (t : Real.Angle)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h4
    have h5 : (Complex.exp (t * Complex.I)).arg = t + k * (2 * Real.pi) := by linarith
    have h6 : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    rw [tubePoint_eq, Matrix.cons_val_zero, h5, h6, (tube_add_int_mul hN _ _ _).1,
      (tube_add_int_mul hN _ _ _).2.2]
    simp [tubeBase, tubeCovector]

end BareCurves
