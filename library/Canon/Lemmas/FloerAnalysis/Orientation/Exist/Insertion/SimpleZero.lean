/-
Division of a smooth function by the coordinate at a zero where it is formally holomorphic.
-/
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Basic

/-!
# Division at a simple zero

Let `∂̄ f = ∂f/∂s + i ∂f/∂t` in the plane of `z = s + i t`.  A smooth function `f` that vanishes
at a point, and there satisfies an equation `∂̄ f = λ f` with smooth `λ`, has all `∂̄ᵏ f` zero at
the point, and so is the coordinate centred there times a smooth function: the quotient of a
high power of the conjugate coordinate by the coordinate is differentiable many times.

## Main results

* `FloerAnalysis.Orientation.exists_eq_planeCoord_mul`: the division.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.Orientation

/-- The operator `f ↦ ∂f/∂s + i ∂f/∂t` on functions of the plane. -/
def dbar (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  fderiv ℝ f x (1, 0) + Complex.I * fderiv ℝ f x (0, 1)

/-- The coordinate `s + i t` centred at `p`. -/
def planeCoord (p x : ℝ × ℝ) : ℂ :=
  (x.1 - p.1 : ℝ) + (x.2 - p.2 : ℝ) * Complex.I

/-- The coordinate vanishes at its centre only. -/
theorem planeCoord_eq_zero_iff {p x : ℝ × ℝ} : planeCoord p x = 0 ↔ x = p := by
  simp [planeCoord, Complex.ext_iff, Prod.ext_iff, sub_eq_zero]

/-- The coordinate is smooth. -/
theorem contDiff_planeCoord (p : ℝ × ℝ) : ContDiff ℝ ∞ (planeCoord p) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.sub contDiff_const)).mul contDiff_const)

/-- Its derivative. -/
theorem hasFDerivAt_planeCoord (p x : ℝ × ℝ) :
    HasFDerivAt (planeCoord p) (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  have h := ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt
      (x := x)).sub_const (planeCoord (0, 0) p)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp [planeCoord]
  ring

/-- The operator takes smooth functions to smooth functions. -/
theorem contDiff_dbar {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dbar f) :=
  ((hf.fderiv_right le_rfl).clm_apply contDiff_const).add
    (contDiff_const.mul ((hf.fderiv_right le_rfl).clm_apply contDiff_const))

/-- Its iterates do too. -/
theorem contDiff_iterate_dbar {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (dbar^[k] f) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (contDiff_dbar hf)

/-- The Leibniz rule. -/
theorem dbar_mul {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dbar (fun x => f x * g x) = fun x => dbar f x * g x + f x * dbar g x := by
  funext x
  simp only [dbar, fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply, smul_apply, smul_eq_mul]
  ring

/-- The operator is additive. -/
theorem dbar_add {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dbar (fun x => f x + g x) = fun x => dbar f x + dbar g x := by
  funext x
  simp only [dbar, fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply]
  ring

/-- The iterates are additive. -/
theorem iterate_dbar_add {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    dbar^[k] (fun x => f x + g x) = fun x => dbar^[k] f x + dbar^[k] g x := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, dbar_add hf hg,
      ih (contDiff_dbar hf) (contDiff_dbar hg)]; rfl

/-- The iterates depend only on the germ. -/
theorem iterate_dbar_congr {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) (k : ℕ) :
    dbar^[k] f =ᶠ[𝓝 p] dbar^[k] g := by
  induction k generalizing f g with
  | zero => exact h
  | succ k ih =>
    refine ih ?_
    filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
    simp only [dbar, hx]

/-- The Leibniz rule for the iterates, when the first factor has constant image. -/
theorem iterate_dbar_mul {c g : ℝ × ℝ → ℂ} {w : ℂ} (hc : ContDiff ℝ ∞ c)
    (hw : dbar c = fun _ => w) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    dbar^[k + 1] (fun x => c x * g x) =
      fun x => c x * dbar^[k + 1] g x + ((k + 1 : ℕ) : ℂ) * w * dbar^[k] g x := by
  induction k with
  | zero =>
    rw [zero_add, Function.iterate_one, dbar_mul hc hg, hw]
    funext x
    simp
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      dbar_add (hc.mul (contDiff_iterate_dbar hg _)) (contDiff_const.mul (contDiff_iterate_dbar hg _)),
      dbar_mul hc (contDiff_iterate_dbar hg _),
      dbar_mul contDiff_const (contDiff_iterate_dbar hg _), hw]
    funext x
    beta_reduce
    rw [show dbar (fun _ : ℝ × ℝ => ((k + 1 : ℕ) : ℂ) * w) x = 0 by simp [dbar],
      Function.iterate_succ_apply' dbar (k + 1) g, Function.iterate_succ_apply' dbar k g]
    push_cast
    ring

/-- The coordinate is holomorphic. -/
theorem dbar_planeCoord (p : ℝ × ℝ) : dbar (planeCoord p) = fun _ => 0 := by
  funext x
  simp [dbar, (hasFDerivAt_planeCoord p x).fderiv]

/-- The conjugate coordinate has the image `2`. -/
theorem dbar_conj_planeCoord (p : ℝ × ℝ) : dbar (fun x => conj (planeCoord p x)) = fun _ => 2 := by
  funext x
  have h : fderiv ℝ (fun y => conj (planeCoord p y)) x = _ :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_planeCoord p x)).fderiv
  simp [dbar, h]
  norm_num

/-- A solution of `∂̄ f = λ f` that vanishes at `p` has all iterates zero there. -/
theorem iterate_dbar_eq_zero {f lam : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hlam : ContDiff ℝ ∞ lam) (h0 : f p = 0)
    (heq : dbar f =ᶠ[𝓝 p] fun x => lam x * f x) (k : ℕ) : dbar^[k] f p = 0 := by
  suffices h : ∀ μ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ μ → dbar^[k] (fun x => μ x * f x) p = 0 by
    simpa using h 1 contDiff_const
  induction k with
  | zero => intro μ _; simp [h0]
  | succ k ih =>
    intro μ hμ
    rw [Function.iterate_succ_apply, (iterate_dbar_congr (g := fun x =>
      (dbar μ x + μ x * lam x) * f x) ?_ k).eq_of_nhds]
    · exact ih _ ((contDiff_dbar hμ).add (hμ.mul hlam))
    · filter_upwards [heq] with x hx
      rw [dbar_mul hμ hf]
      simp only [hx]
      ring

/-- Hadamard's lemma in the coordinate and its conjugate. -/
theorem exists_coord_split {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f p = 0) :
    ∃ a b : ℝ × ℝ → ℂ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      ∀ x, f x = planeCoord p x * a x + conj (planeCoord p x) * b x := by
  set F : ℝ × ℝ → ℂ := fun y => f (y + p)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_id.add contDiff_const)
  set L : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun x => Hadamard.meanFDeriv F (x - p)
  have hL : ContDiff ℝ ∞ L := (Hadamard.contDiff_meanFDeriv hF).comp (contDiff_id.sub contDiff_const)
  refine ⟨fun x => (L x (1, 0) - Complex.I * L x (0, 1)) / 2,
    fun x => (L x (1, 0) + Complex.I * L x (0, 1)) / 2,
    ((hL.clm_apply contDiff_const).sub (contDiff_const.mul (hL.clm_apply contDiff_const))).div_const _,
    ((hL.clm_apply contDiff_const).add (contDiff_const.mul (hL.clm_apply contDiff_const))).div_const _,
    fun x => ?_⟩
  have h : L x (x - p) = f x := by
    simpa [L, F, h0] using Hadamard.meanFDeriv_apply hF (x - p)
  have hxp : x - p = (x.1 - p.1) • ((1 : ℝ), (0 : ℝ)) + (x.2 - p.2) • ((0 : ℝ), (1 : ℝ)) := by
    simp [Prod.ext_iff]
  rw [hxp, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul] at h
  rw [← h]
  simp only [planeCoord, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination ((x.2 - p.2 : ℝ) : ℂ) * L x (0, 1) * Complex.I_sq

/-- A power of the conjugate coordinate divided by one of the coordinate, zero at the centre. -/
def coordQuot (N j : ℕ) (z : ℂ) : ℂ := conj z ^ N / z ^ j

/-- The quotient is small near zero. -/
theorem norm_coordQuot (N j : ℕ) (h : j < N) (z : ℂ) : ‖coordQuot N j z‖ = ‖z‖ ^ (N - j) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [coordQuot, zero_pow (by omega : N ≠ 0), zero_pow (by omega : N - j ≠ 0)]
  · rw [coordQuot, norm_div, norm_pow, norm_pow, RCLike.norm_conj,
      div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.2 hz)), ← pow_add, Nat.sub_add_cancel h.le]

/-- The derivative of the quotient. -/
theorem hasFDerivAt_coordQuot {N j : ℕ} (h : j + 2 ≤ N) (z : ℂ) :
    HasFDerivAt (coordQuot N j) ((N * coordQuot (N - 1) j z) • Complex.conjCLE.toContinuousLinearMap -
      (j * coordQuot N (j + 1) z) • ContinuousLinearMap.id ℝ ℂ) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h1 : (coordQuot (N - 1) j 0) = 0 := by
      simp [coordQuot, zero_pow (by omega : N - 1 ≠ 0)]
    have h2 : coordQuot N (j + 1) 0 = 0 := by simp [coordQuot, zero_pow (by omega : N ≠ 0)]
    rw [h1, h2]
    simp only [mul_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO ?_
      (Asymptotics.isLittleO_norm_pow_id (E' := ℂ) (n := N - j) (by omega))
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun v => ?_)
    have h3 : coordQuot N j 0 = 0 := by simp [coordQuot, zero_pow (by omega : N ≠ 0)]
    simp [h3, norm_coordQuot N j (by omega)]
  · have hc : HasFDerivAt (fun y : ℂ => conj y) Complex.conjCLE.toContinuousLinearMap z :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
    have hzj : z ^ j ≠ 0 := pow_ne_zero _ hz
    refine (((hc.pow N).mul (((hasDerivAt_pow j z).inv hzj).hasFDerivAt.restrictScalars ℝ)).congr_fderiv
      ?_).congr_of_eventuallyEq ?_
    · ext v
      simp only [coordQuot, Pi.inv_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_apply, add_apply, sub_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · rw [show z ^ (j + 1) = z ^ (j - 1) * z ^ 2 from by rw [← pow_add]; congr 1; omega,
          show z ^ j = z ^ (j - 1) * z from by rw [← pow_succ]; congr 1; omega]
        field_simp
        ring
    · exact Eventually.of_forall fun y => div_eq_mul_inv _ _

/-- A quotient with a large gap is differentiable many times. -/
theorem contDiff_coordQuot (k : ℕ) {N j : ℕ} (h : j + k + 1 ≤ N) :
    ContDiff ℝ k (coordQuot N j) := by
  induction k generalizing N j with
  | zero =>
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun z => ?_)
    rcases eq_or_ne z 0 with rfl | hz
    · refine continuousAt_of_tendsto_nhds (y := 0) ?_
      refine squeeze_zero_norm (fun w => (norm_coordQuot N j (by omega) w).le) ?_
      have e : Continuous fun w : ℂ => ‖w‖ ^ (N - j) := continuous_norm.pow _
      simpa [zero_pow (by omega : N - j ≠ 0)] using e.tendsto 0
    · exact ((Complex.continuous_conj.pow N).continuousAt).div (continuous_pow j).continuousAt
        (pow_ne_zero _ hz)
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hasFDerivAt_coordQuot (by omega) z).differentiableAt,
      fun h => absurd h (by simp), ?_⟩
    rw [funext fun z => (hasFDerivAt_coordQuot (N := N) (j := j) (by omega) z).fderiv]
    exact ((contDiff_const.mul (ih (by omega))).smul contDiff_const).sub
      ((contDiff_const.mul (ih (by omega))).smul contDiff_const)

/-- **Division at a zero.**  A smooth function with all iterates of `∂̄` zero at `p` is the
coordinate centred at `p` times a smooth function. -/
theorem exists_eq_planeCoord_mul_of_flat {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ k, dbar^[k] f p = 0) :
    ∃ g : ℝ × ℝ → ℂ, ContDiff ℝ ∞ g ∧ ∀ x, f x = planeCoord p x * g x := by
  have hz : planeCoord p p = 0 := planeCoord_eq_zero_iff.2 rfl
  have hcc : ContDiff ℝ ∞ fun x => conj (planeCoord p x) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp (contDiff_planeCoord p)
  have hsplit : ∀ N, ∃ a b : ℝ × ℝ → ℂ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      (∀ k, dbar^[k] b p = 0) ∧
      ∀ x, f x = planeCoord p x * a x + conj (planeCoord p x) ^ N * b x := by
    intro N
    induction N with
    | zero => exact ⟨0, f, contDiff_const, hf, h, fun x => by simp⟩
    | succ N ih =>
      obtain ⟨a, b, ha, hb, hbz, hab⟩ := ih
      obtain ⟨a', b', ha', hb', hab'⟩ := exists_coord_split hb (hbz 0)
      refine ⟨fun x => a x + conj (planeCoord p x) ^ N * a' x, b', ha.add ((hcc.pow N).mul ha'),
        hb', fun k => ?_, fun x => by rw [hab, hab', pow_succ]; ring⟩
      have e := hbz (k + 1)
      rw [show b = fun x => planeCoord p x * a' x + conj (planeCoord p x) * b' x from funext hab',
        iterate_dbar_add ((contDiff_planeCoord p).mul ha') (hcc.mul hb'),
        iterate_dbar_mul (contDiff_planeCoord p) (dbar_planeCoord p) ha',
        iterate_dbar_mul hcc (dbar_conj_planeCoord p) hb'] at e
      simpa [hz, Nat.cast_add_one_ne_zero] using e
  choose a b ha hb _ hab using hsplit
  let g : ℕ → ℝ × ℝ → ℂ := fun N x => a (N + 2) x + b (N + 2) x * coordQuot (N + 2) 1 (planeCoord p x)
  have hg : ∀ N : ℕ, ContDiff ℝ N (g N) := fun N =>
    ((ha _).of_le (by exact_mod_cast le_top)).add (((hb _).of_le (by exact_mod_cast le_top)).mul
      ((contDiff_coordQuot N (by omega)).comp
        ((contDiff_planeCoord p).of_le (by exact_mod_cast le_top))))
  have hfg : ∀ N x, f x = planeCoord p x * g N x := by
    intro N x
    rw [hab (N + 2) x]
    rcases eq_or_ne x p with rfl | hx
    · simp [hz, zero_pow (by omega : N + 2 ≠ 0)]
    · have : planeCoord p x ≠ 0 := mt planeCoord_eq_zero_iff.1 hx
      simp only [g, coordQuot, pow_one]
      field_simp
  have heq : ∀ N, g N = g 0 := fun N => Continuous.ext_on (dense_compl_singleton p)
    (hg N).continuous (hg 0).continuous fun x hx => mul_left_cancel₀
      (mt planeCoord_eq_zero_iff.1 hx) ((hfg N x).symm.trans (hfg 0 x))
  exact ⟨g 0, contDiff_infty.2 fun N => heq N ▸ hg N, hfg 0⟩

/-- A smooth solution of `∂̄ f = λ f` near a zero `p` is the coordinate times a smooth function,
whose value at `p` is the derivative in the real direction. -/
theorem exists_eq_planeCoord_mul {f lam : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hlam : ContDiff ℝ ∞ lam) (h0 : f p = 0)
    (heq : dbar f =ᶠ[𝓝 p] fun x => lam x * f x) :
    ∃ g : ℝ × ℝ → ℂ, ContDiff ℝ ∞ g ∧ (∀ x, f x = planeCoord p x * g x) ∧
      g p = fderiv ℝ f p (1, 0) := by
  obtain ⟨g, hg, hfg⟩ := exists_eq_planeCoord_mul_of_flat hf (iterate_dbar_eq_zero hf hlam h0 heq)
  refine ⟨g, hg, hfg, ?_⟩
  rw [show f = fun x => planeCoord p x * g x from funext hfg,
    fderiv_fun_mul ((hasFDerivAt_planeCoord p p).differentiableAt) (hg.differentiable (by simp) p),
    (hasFDerivAt_planeCoord p p).fderiv]
  simp [planeCoord_eq_zero_iff.2 rfl]

end FloerAnalysis.Orientation
