/-
A sphere spliced into a disk over classes of Whitney disks.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.Orientation.SphereSumModel
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A sphere spliced into a disk over classes of Whitney disks

In the Riemann sphere let `Tβ` be the imaginary axis and `Tα` the real axis; they meet at `0`.
The constant strip at `0`, framed by `e^{iπ(1-s)/2}`, lies over the class of the constant disk.
The strip that goes once over the sphere inside a small disc lies over a class as well: divide
that frame, outside the disc, by a function `factor` that is real on both edges, is holomorphic
near the middle with two simple zeros there, and is `e^{∓2πis}` beyond the time one.  The Chern
number of the sphere is then seen at the ends, as two half turns of the frame at each.

## Main definitions

* `FloerAnalysis.SphereSumClass.constantRep`, `FloerAnalysis.SphereSumClass.coveringRep`: the
  two representatives.
* `FloerAnalysis.SphereSumClass.bundleMap`: the map between their bundles.

## Main results

* `FloerAnalysis.SphereSumClass.exists_isOver_constantRep`,
  `FloerAnalysis.SphereSumClass.exists_isOver_coveringRep`: both lie over classes.
* `FloerAnalysis.SphereSumClass.operator_bundleMap`: the map carries one operator to the other.
-/

open scoped Manifold ContDiff
open Set Filter Topology HeegaardFloer FloerAnalysis.SphereSumModel

noncomputable section

namespace FloerAnalysis.SphereSumClass

/-- The imaginary unit times `π`. -/
abbrev iπ : ℂ := Complex.I * (Real.pi : ℂ)

/-- The line through zero in the direction `dir`, in the sphere. -/
def axis (dir : ℂ) : Set Line := range fun r : ℝ => finite (r * dir)

/-- The frame of the constant strip, from the imaginary to the real axis. -/
def turn (s : ℝ) : ℂ := Complex.exp (iπ * ((1 - s) / 2))

/-- The constant strip at zero between the two axes. -/
def constantRep : StripRep 1 Line :=
  (fun _ => finite 0, fun q => turn q.1 • ContinuousLinearMap.id ℝ _,
    fun q => (turn q.1)⁻¹ • ContinuousLinearMap.id ℝ _,
    fun _ => (-iπ / 2) • ContinuousLinearMap.id ℝ _)

/-- The weight of the end `σ`: zero up to half a unit of time, one from a unit on. -/
def weight (σ : ℝ) (q : ℝ × ℝ) : ℝ := Real.smoothTransition (2 * σ * q.2 - 1)

/-- The square of `a = sin (π/24)`, the value of `sin² πz` at the zeros. -/
def level : ℝ := Real.sin (Real.pi / 24) ^ 2

/-- The function whose two zeros are spliced in: real on both edges, `e^{-2πis}` late and
`e^{2πis}` early. -/
def factor (q : ℝ × ℝ) : ℂ :=
  (1 - weight 1 q - weight (-1) q : ℝ) * (Complex.sin (Real.pi * offset q) ^ 2 - level) +
    weight 1 q * Complex.exp (-(2 * iπ * q.1)) + weight (-1) q * Complex.exp (2 * iπ * q.1)

/-- The derivative `∂/∂s + i ∂/∂t` of the factor. -/
def dbarFactor (q : ℝ × ℝ) : ℂ :=
  fderiv ℝ factor q (1, 0) + Complex.I * fderiv ℝ factor q (0, 1)

/-- The inverse scalar of the frame on the punctured disc. -/
def denominator (q : ℝ × ℝ) : ℂ := factor q + (level * bump (offset q) : ℝ)

open Classical in
/-- The scalar of the frame of the covering strip. -/
def coveringScalar (q : ℝ × ℝ) : ℂ :=
  if offset q = 0 then -(turn q.1 / (Real.pi : ℂ) ^ 2) else turn q.1 / denominator q

/-- The strip that goes once over the sphere, between the two axes. -/
def coveringRep : StripRep 1 Line :=
  (sphereMap, fun q => coveringScalar q • ContinuousLinearMap.id ℝ _,
    fun q => (coveringScalar q)⁻¹ • ContinuousLinearMap.id ℝ _,
    fun q => (-iπ / 2 - dbarFactor q / factor q) • ContinuousLinearMap.id ℝ _)

/-- The map between the two bundles. -/
def bundleMap (q : ℝ × ℝ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  factor q • ContinuousLinearMap.id ℝ _

/-- The two zeros. -/
def points : Fin 2 → ℝ × ℝ := zeros (1 / 24)

theorem bundleMap_apply (q : ℝ × ℝ) (w : Fin 1 → ℂ) : bundleMap q w = factor q • w := rfl

/-! ### The factor -/

theorem contDiff_weight (σ : ℝ) : ContDiff ℝ ∞ (weight σ) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem weight_eq_zero {σ : ℝ} {q : ℝ × ℝ} (h : σ * q.2 ≤ 1 / 2) : weight σ q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem weight_eq_one {σ : ℝ} {q : ℝ × ℝ} (h : 1 ≤ σ * q.2) : weight σ q = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_sin : ContDiff ℝ ∞ fun q => Complex.sin ((Real.pi : ℂ) * offset q) :=
  Complex.contDiff_sin.restrict_scalars ℝ |>.comp (contDiff_const.mul contDiff_offset)

theorem contDiff_factor : ContDiff ℝ ∞ factor := by
  have hof : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have he : ∀ c : ℂ, ContDiff ℝ ∞ fun q : ℝ × ℝ => Complex.exp (c * q.1) := fun c =>
    Complex.contDiff_exp.comp (contDiff_const.mul (hof.comp contDiff_fst))
  refine (((hof.comp ((contDiff_const.sub (contDiff_weight 1)).sub (contDiff_weight (-1)))).mul
    ((contDiff_sin.pow 2).sub contDiff_const)).add ((hof.comp (contDiff_weight 1)).mul ?_)).add
    ((hof.comp (contDiff_weight (-1))).mul (he (2 * iπ)))
  simpa only [neg_mul] using he (-(2 * iπ))

/-- Up to half a unit of time the factor is holomorphic. -/
theorem factor_eq {q : ℝ × ℝ} (h : |q.2| ≤ 1 / 2) :
    factor q = Complex.sin (Real.pi * offset q) ^ 2 - level := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [factor, weight_eq_zero (show (1 : ℝ) * q.2 ≤ 1 / 2 by linarith),
    weight_eq_zero (show (-1 : ℝ) * q.2 ≤ 1 / 2 by linarith)]

theorem dbarFactor_eq_zero {q : ℝ × ℝ} (h : |q.2| < 1 / 2) : dbarFactor q = 0 := by
  have hev : factor =ᶠ[𝓝 q] fun q => Complex.sin (Real.pi * offset q) ^ 2 - level :=
    (continuous_snd.abs.continuousAt.eventually_lt_const h).mono fun x hx => factor_eq hx.le
  have hd : HasDerivAt (fun z : ℂ => Complex.sin (Real.pi * z) ^ 2 - level)
      (2 * Complex.sin (Real.pi * offset q) * (Complex.cos (Real.pi * offset q) * Real.pi))
      (offset q) := by
    simpa using ((((hasDerivAt_id (offset q)).const_mul (Real.pi : ℂ)).csin).pow 2).sub_const
      (level : ℂ)
  have h' := hd.comp_hasFDerivAt q
    (f := offset) (Complex.equivRealProdCLM.symm.hasFDerivAt.sub_const
      (Complex.equivRealProd.symm middle))
  have h'' : HasFDerivAt (fun q => Complex.sin (Real.pi * offset q) ^ 2 - level) _ q := h'
  rw [dbarFactor, hev.fderiv_eq, h''.fderiv]
  have e1 : Complex.equivRealProdCLM.symm ((1, 0) : ℝ × ℝ) = (1 : ℂ) := by
    apply Complex.ext <;> simp
  have e2 : Complex.equivRealProdCLM.symm ((0, 1) : ℝ × ℝ) = Complex.I := by
    apply Complex.ext <;> simp
  simp only [smul_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul, e1, e2]
  linear_combination (2 * Complex.sin (Real.pi * offset q) *
    (Complex.cos (Real.pi * offset q) * Real.pi)) * Complex.I_mul_I

theorem sqrt_level : Real.sin (Real.pi / 24) < 1 / 6 ∧ 0 < Real.sin (Real.pi / 24) := by
  refine ⟨(Real.sin_lt (by positivity)).trans_le ?_,
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])⟩
  linarith [Real.pi_le_four]

theorem normSq_sin (z : ℂ) :
    Complex.normSq (Complex.sin z) = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.normSq_apply, Complex.sin_eq z]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re,
    Complex.cosh_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_im, Complex.sinh_ofReal_im,
    Complex.cosh_ofReal_im]
  linear_combination (Real.sin z.re ^ 2) * Real.cosh_sq z.im +
    (Real.sinh z.im ^ 2) * Real.sin_sq_add_cos_sq z.re

theorem offset_re (q : ℝ × ℝ) : (offset q).re = q.1 - 1 / 2 := by simp [offset_eq]

theorem offset_im (q : ℝ × ℝ) : (offset q).im = q.2 := by simp [offset_eq]

/-- On the strip `sin πz` is at least twice the distance from the middle. -/
theorem two_mul_le_norm_sin {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    4 * Complex.normSq (offset q) ≤ Complex.normSq (Complex.sin (Real.pi * offset q)) := by
  have hx : |q.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have h1 : 2 * |q.1 - 1 / 2| ≤ |Real.sin (Real.pi * (q.1 - 1 / 2))| := by
    refine le_trans (le_of_eq ?_) (Real.mul_abs_le_abs_sin ?_)
    · rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp
    · rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
  have h2 : 2 * |q.2| ≤ |Real.sinh (Real.pi * q.2)| := by
    rw [Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
    exact le_trans (mul_le_mul_of_nonneg_right Real.two_le_pi (abs_nonneg _))
      (Real.self_le_sinh_iff.2 (by positivity))
  rw [normSq_sin]
  simp only [Complex.normSq_apply, offset_re, offset_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  nlinarith [sq_abs (Real.sin (Real.pi * (q.1 - 1 / 2))), sq_abs (Real.sinh (Real.pi * q.2)),
    sq_abs (q.1 - 1 / 2), sq_abs q.2, abs_nonneg (q.1 - 1 / 2), abs_nonneg q.2]

/-- A real combination `A ū + B u` of a point of the circle and its conjugate with `|B| < A` is
never equal to a real number smaller than `A + B` in absolute value. -/
theorem combination_ne {A B C : ℝ} (hAB : |B| < A) (hC : |C| < A + B) (x : ℝ) :
    (A : ℂ) * Complex.exp (-(x * Complex.I)) + B * Complex.exp (x * Complex.I) ≠ C := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [Complex.exp_re, Complex.exp_im] at hre him
  obtain ⟨h1, h2⟩ := abs_lt.1 hAB
  have hs : Real.sin x = 0 := by
    have : (B - A) * Real.sin x = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have hc := Real.sin_sq_add_cos_sq x
  rw [hs] at hc
  obtain ⟨h3, h4⟩ := abs_lt.1 hC
  rcases sq_eq_one_iff.1 (show Real.cos x ^ 2 = 1 by linarith) with e | e <;> rw [e] at hre <;>
    linarith

/-- Later than half a unit of time the factor has no zero. -/
theorem factor_ne_zero_of_lt {q : ℝ × ℝ} (h : 1 / 2 < |q.2|) : factor q ≠ 0 := by
  have hexp : ∀ {E : ℝ}, 0 < E → ∀ (x : ℝ), Complex.sin (Real.pi * offset q) ^ 2 =
      1 / 2 - (Complex.exp (2 * iπ * offset q) + Complex.exp (-(2 * iπ * offset q))) / 4 := by
    intro E _ x
    rw [Complex.sin_sq, Complex.cos_sq, show (2 : ℂ) * (Real.pi * offset q) =
      2 * Real.pi * offset q by ring, Complex.cos, show Complex.exp (-(2 * iπ * offset q)) =
      Complex.exp (-(2 * Real.pi * offset q) * Complex.I) by ring_nf,
      show Complex.exp (2 * iπ * offset q) = Complex.exp (2 * Real.pi * offset q * Complex.I) by
        ring_nf]
    ring
  set x : ℝ := 2 * Real.pi * q.1 with hx
  set E : ℝ := Real.exp (2 * Real.pi * q.2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hmid : Complex.exp (-(iπ : ℂ)) = -1 ∧ Complex.exp (iπ : ℂ) = -1 := by
    rw [iπ, mul_comm]
    exact ⟨by rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num, Complex.exp_pi_mul_I⟩
  have e1 : Complex.exp (2 * iπ * offset q) = -((E⁻¹ : ℝ) * Complex.exp (x * Complex.I)) := by
    rw [show 2 * iπ * offset q =
      ((-(2 * Real.pi * q.2) : ℝ) : ℂ) + (x : ℂ) * Complex.I + -iπ by
        rw [offset_eq, hx]; push_cast
        linear_combination (2 * (Real.pi : ℂ) * q.2) * Complex.I_mul_I,
      Complex.exp_add, Complex.exp_add, hmid.1, ← Complex.ofReal_exp, Real.exp_neg]
    ring
  have e2 : Complex.exp (-(2 * iπ * offset q)) = -((E : ℂ) * Complex.exp (-(x * Complex.I))) := by
    rw [show -(2 * iπ * offset q) =
      ((2 * Real.pi * q.2 : ℝ) : ℂ) + -((x : ℂ) * Complex.I) + iπ by
        rw [offset_eq, hx]; push_cast
        linear_combination (-2 * (Real.pi : ℂ) * q.2) * Complex.I_mul_I,
      Complex.exp_add, Complex.exp_add, hmid.2, ← Complex.ofReal_exp]
    ring
  have hx1 : Complex.exp (-(2 * iπ * q.1)) = Complex.exp (-(x * Complex.I)) := by
    rw [hx]; push_cast; ring_nf
  have hx2 : Complex.exp (2 * iπ * q.1) = Complex.exp (x * Complex.I) := by
    rw [hx]; push_cast; ring_nf
  have hl : 0 < level ∧ level < 1 / 36 := by
    constructor <;> unfold level <;> nlinarith [sqrt_level.1, sqrt_level.2]
  intro h0
  rcases lt_or_ge 0 q.2 with ht | ht
  · set w := weight 1 q
    have hw : 0 ≤ w ∧ w ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hE1 : 1 < E := Real.one_lt_exp_iff.2 (by positivity)
    have hi : E * E⁻¹ = 1 := mul_inv_cancel₀ hE0.ne'
    have hi0 : 0 < E⁻¹ := inv_pos.2 hE0
    refine combination_ne (A := (1 - w) * E / 4 + w) (B := (1 - w) * E⁻¹ / 4)
      (C := (1 - w) * (level - 1 / 2)) ?_ ?_ x ?_
    · rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · rw [abs_of_nonpos (by nlinarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 hw.2) (sq_nonneg (E - 1)), mul_pos hE0 hl.1]
    · simp only [factor, weight_eq_zero (show (-1 : ℝ) * q.2 ≤ 1 / 2 by linarith),
        hexp hE0 x, e1, e2, hx1, hx2] at h0
      push_cast at h0 ⊢
      linear_combination h0
  · set w := weight (-1) q
    have hw : 0 ≤ w ∧ w ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have ht' : q.2 < 0 := by
      rcases ht.lt_or_eq with e | e
      · exact e
      · rw [e, abs_zero] at h; linarith
    have hE1 : E < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    have hi : E * E⁻¹ = 1 := mul_inv_cancel₀ hE0.ne'
    have hi0 : 1 < E⁻¹ := (one_lt_inv₀ hE0).2 hE1
    refine combination_ne (A := (1 - w) * E⁻¹ / 4 + w) (B := (1 - w) * E / 4)
      (C := (1 - w) * (level - 1 / 2)) ?_ ?_ (-x) ?_
    · rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · rw [abs_of_nonpos (by nlinarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 hw.2) (sq_nonneg (E - 1)), mul_pos hE0 hl.1]
    · simp only [factor, weight_eq_zero (show (1 : ℝ) * q.2 ≤ 1 / 2 by linarith),
        hexp hE0 x, e1, e2, hx1, hx2] at h0
      push_cast at h0 ⊢
      simp only [neg_mul, neg_neg]
      linear_combination h0

/-- The zeros of the factor in the strip are the two points. -/
theorem mem_range_points {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) (h : factor q = 0) :
    q ∈ range points := by
  have ht : |q.2| ≤ 1 / 2 := not_lt.1 fun hlt => factor_ne_zero_of_lt hlt h
  rw [factor_eq ht, sub_eq_zero, level, Complex.ofReal_pow] at h
  have hS : Complex.sin (Real.pi * offset q) = (Real.sin (Real.pi / 24) : ℝ) ∨
      Complex.sin (Real.pi * offset q) = -((Real.sin (Real.pi / 24) : ℝ) : ℂ) :=
    sq_eq_sq_iff_eq_or_eq_neg.1 h
  obtain ⟨ha, ha0⟩ := sqrt_level
  set θ : ℝ := Real.pi * (q.1 - 1 / 2)
  set η : ℝ := Real.pi * q.2
  have hz : (Real.pi : ℂ) * offset q = θ + η * Complex.I := by
    rw [offset_eq]; simp only [θ, η]; push_cast; ring
  have him : Real.cos θ * Real.sinh η = 0 := by
    generalize Real.sin (Real.pi / 24) = a at hS
    rcases hS with e | e <;> rw [hz, Complex.sin_add_mul_I] at e <;>
      simpa [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re,
        Complex.cosh_ofReal_re, -mul_eq_zero] using congrArg Complex.im e
  have hre : Real.sin θ * Real.cosh η = Real.sin (Real.pi / 24) ∨
      Real.sin θ * Real.cosh η = -Real.sin (Real.pi / 24) := by
    generalize Real.sin (Real.pi / 24) = a at hS ⊢
    rcases hS with e | e <;> rw [hz, Complex.sin_add_mul_I] at e <;> [left; right] <;>
      simpa [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re,
        Complex.cosh_ofReal_re] using congrArg Complex.re e
  have hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> simp only [θ] <;> nlinarith [hq.1.1, hq.1.2, Real.pi_pos]
  rcases mul_eq_zero.1 him with hc | hs
  · have h1 : |Real.sin θ| = 1 := by
      rw [← Real.sqrt_sq_eq_abs, show Real.sin θ ^ 2 = 1 by
        nlinarith [Real.sin_sq_add_cos_sq θ], Real.sqrt_one]
    exfalso
    rcases hre with e | e <;>
    · have := congrArg abs e
      rw [abs_mul, h1, one_mul, abs_of_pos (Real.cosh_pos η)] at this
      first | rw [abs_of_pos ha0] at this | rw [abs_neg, abs_of_pos ha0] at this
      linarith [Real.one_le_cosh η]
  · have hη : q.2 = 0 :=
      (mul_eq_zero.1 (Real.sinh_eq_zero.1 hs)).resolve_left Real.pi_ne_zero
    rw [show η = 0 from by simp [η, hη], Real.cosh_zero, mul_one] at hre
    have h24 : Real.pi / 24 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [Real.pi_pos]
    rcases hre with e | e
    · refine ⟨0, ?_⟩
      have := Real.injOn_sin hθ h24 e
      ext <;> simp [points, zeros, hη]
      simp only [θ] at this
      nlinarith [Real.pi_pos]
    · refine ⟨1, ?_⟩
      have := Real.injOn_sin hθ (by constructor <;> linarith [Real.pi_pos] :
        -(Real.pi / 24) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (e.trans (Real.sin_neg _).symm)
      ext <;> simp [points, zeros, hη]
      simp only [θ] at this
      nlinarith [Real.pi_pos]

theorem offset_points :
    offset (points 0) = (1 / 24 : ℝ) ∧ offset (points 1) = -((1 / 24 : ℝ) : ℂ) :=
  offset_zeros (1 / 24)

theorem points_mem_strip (k : Fin 2) : points k ∈ HeegaardFloer.strip :=
  zeros_mem_strip (by norm_num) k

theorem abs_points_snd (k : Fin 2) : |(points k).2| < 1 / 2 := by
  fin_cases k <;> simp [points, zeros]

theorem sin_points (k : Fin 2) :
    Complex.sin (Real.pi * offset (points k)) ^ 2 = (level : ℂ) := by
  fin_cases k <;>
    simp [offset_points.1, offset_points.2, level, div_eq_mul_inv, Complex.ofReal_sin]

theorem factor_points (k : Fin 2) : factor (points k) = 0 := by
  rw [factor_eq (abs_points_snd k).le, sin_points, sub_self]

theorem bijective_bundleMap {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) (h : q ∉ range points) :
    Function.Bijective (bundleMap q) := by
  have h0 : factor q ≠ 0 := mt (mem_range_points hq) h
  exact ⟨fun u w e => smul_right_injective _ h0 e,
    fun u => ⟨(factor q)⁻¹ • u, by rw [bundleMap_apply, smul_smul, mul_inv_cancel₀ h0, one_smul]⟩⟩

/-- The zeros are simple. -/
theorem fderivWithin_bundleMap_points (k : Fin 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (e : ℝ × ℝ) (w : Fin 1 → ℂ),
      fderivWithin ℝ bundleMap HeegaardFloer.strip (points k) e w =
        (c * Complex.equivRealProd.symm e) • w := by
  set z := offset (points k)
  set c : ℂ := 2 * Complex.sin (Real.pi * z) * (Complex.cos (Real.pi * z) * Real.pi)
  have hev : factor =ᶠ[𝓝 (points k)] fun q => Complex.sin (Real.pi * offset q) ^ 2 - level :=
    (continuous_snd.abs.continuousAt.eventually_lt_const (abs_points_snd k)).mono
      fun x hx => factor_eq hx.le
  have hd : HasDerivAt (fun z : ℂ => Complex.sin (Real.pi * z) ^ 2 - level) c z := by
    simpa [c] using ((((hasDerivAt_id z).const_mul (Real.pi : ℂ)).csin).pow 2).sub_const (level : ℂ)
  have h1 : HasFDerivAt factor (c • (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) (points k) :=
    (hd.comp_hasFDerivAt (points k) (f := offset)
      (Complex.equivRealProdCLM.symm.hasFDerivAt.sub_const
        (Complex.equivRealProd.symm middle))).congr_of_eventuallyEq hev
  refine ⟨c, ?_, fun e w => ?_⟩
  · have hc : Real.cos (Real.pi / 24) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    have hs : Complex.sin ((Real.pi : ℂ) / 24) ≠ 0 := by
      rw [show ((Real.pi : ℂ) / 24) = ((Real.pi / 24 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_sin]
      exact Complex.ofReal_ne_zero.2 sqrt_level.2.ne'
    have h2 : Complex.cos ((Real.pi : ℂ) / 24) ≠ 0 := by
      rw [show ((Real.pi : ℂ) / 24) = ((Real.pi / 24 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cos]
      exact Complex.ofReal_ne_zero.2 hc
    fin_cases k <;>
      simp [c, z, offset_points.1, offset_points.2, ← div_eq_mul_inv, Real.pi_ne_zero, hs, h2]
  · have h2 : HasFDerivWithinAt bundleMap _ HeegaardFloer.strip (points k) :=
      (h1.smul_const (ContinuousLinearMap.id ℝ (Fin 1 → ℂ))).hasFDerivWithinAt
    rw [h2.fderivWithin (((uniqueDiffOn_Icc (zero_lt_one' ℝ)).prod uniqueDiffOn_univ) _
      (points_mem_strip k))]
    rfl

/-! ### The frames -/

theorem turn_ne_zero (s : ℝ) : turn s ≠ 0 := Complex.exp_ne_zero _

theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  Complex.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_const.sub Complex.ofRealCLM.contDiff).div_const _))

theorem denominator_ne_zero {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) (h : offset q ≠ 0) :
    denominator q ≠ 0 := by
  rcases lt_or_ge (1 / 2) |q.2| with ht | ht
  · have : (1 / 4 : ℝ) ≤ ‖offset q‖ := by
      linarith [offset_im q ▸ Complex.abs_im_le_norm (offset q)]
    simpa [denominator, bump_eq_zero this] using factor_ne_zero_of_lt ht
  · have hS := two_mul_le_norm_sin hq
    intro h0
    have h1 : Complex.sin (Real.pi * offset q) ^ 2 = ((level * (1 - bump (offset q)) : ℝ) : ℂ) := by
      rw [denominator, factor_eq ht] at h0
      push_cast at h0 ⊢
      linear_combination h0
    have h2 := congrArg Complex.normSq h1
    rw [map_pow, Complex.normSq_ofReal] at h2
    have hn : Complex.normSq (Complex.sin (Real.pi * offset q)) =
        |level * (1 - bump (offset q))| := by
      rw [← sq_eq_sq₀ (Complex.normSq_nonneg _) (abs_nonneg _), sq_abs, h2, sq]
    have hpos : 0 < Complex.normSq (offset q) := Complex.normSq_pos.2 h
    rcases le_or_gt ‖offset q‖ (1 / 12) with hz | hz
    · rw [bump_eq_one hz, sub_self, mul_zero, abs_zero] at hn
      linarith
    · have h3 : (1 / 12) ^ 2 < Complex.normSq (offset q) := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith
      have h4 : |level * (1 - bump (offset q))| ≤ 1 / 36 := by
        have hl : 0 ≤ level ∧ level ≤ 1 / 36 := by
          constructor <;> unfold level <;> nlinarith [sqrt_level.1, sqrt_level.2]
        rw [abs_of_nonneg (mul_nonneg hl.1 (sub_nonneg.2 bump.le_one))]
        nlinarith [bump.nonneg' (offset q), bump.le_one (x := offset q)]
      linarith

theorem coveringScalar_ne_zero {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    coveringScalar q ≠ 0 := by
  unfold coveringScalar
  split_ifs with h
  · simp [turn_ne_zero, Real.pi_ne_zero]
  · exact div_ne_zero (turn_ne_zero _) (denominator_ne_zero hq h)

theorem frame_comp_coframe {c : ℂ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)).comp (c⁻¹ • ContinuousLinearMap.id ℝ _) =
      ContinuousLinearMap.id ℝ _ ∧
    (c⁻¹ • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)).comp (c • ContinuousLinearMap.id ℝ _) =
      ContinuousLinearMap.id ℝ _ := by
  constructor <;> ext w k <;> simp [hc]

theorem coveringScalar_of_le {q : ℝ × ℝ} (h : 1 / 4 ≤ ‖offset q‖) :
    coveringScalar q = turn q.1 / factor q := by
  have h0 : offset q ≠ 0 := norm_pos_iff.1 (by linarith)
  simp [coveringScalar, h0, denominator, bump_eq_zero h]

/-- Outside the disc the map between the bundles is the change of frame. -/
theorem bundleMap_eq {q : ℝ × ℝ} (h : 1 / 4 ≤ ‖offset q‖) :
    bundleMap q = (coveringRep.coframe q).comp (constantRep.frame q) := by
  ext w k
  simp [bundleMap, coveringRep, constantRep, StripRep.coframe, StripRep.frame,
    coveringScalar_of_le h]
  field_simp [turn_ne_zero]

/-- The quotient `sin πz / z`. -/
def sinQuotient : ℂ → ℂ := dslope (fun z : ℂ => Complex.sin (Real.pi * z)) 0

theorem contDiff_sinQuotient : ContDiff ℝ ∞ sinQuotient := by
  have h : Differentiable ℂ fun z : ℂ => Complex.sin (Real.pi * z) := by fun_prop
  exact ((differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2
    h.differentiableOn)).contDiff (n := ∞)).restrict_scalars ℝ

theorem sinQuotient_zero : sinQuotient 0 = Real.pi := by
  have h : HasDerivAt (fun z : ℂ => Complex.sin (Real.pi * z)) Real.pi 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).csin)
  simp [sinQuotient, dslope_same, h.deriv]

theorem mul_sinQuotient (z : ℂ) : z * sinQuotient z = Complex.sin (Real.pi * z) := by
  simpa [sinQuotient] using sub_smul_dslope (fun z : ℂ => Complex.sin (Real.pi * z)) 0 z

/-- A scalar read from the chart of the map over the sphere into the chart at infinity. -/
theorem coordChange_smul {q : ℝ × ℝ} (hq : offset q ≠ 0) (h : ‖offset q‖ ≤ 1 / 12) (c : ℂ)
    (w : Fin 1 → ℂ) :
    (tangentBundleCore 𝓘(ℝ, Fin 1 → ℂ) Line).coordChange
        (achart (Fin 1 → ℂ) (sphereMap q)) (achart (Fin 1 → ℂ) SphereSumModel.infinity)
        (sphereMap q) (c • w) = (-(c * offset q ^ 2)) • w := by
  have hk : frameScalar 0 q = -(offset q ^ 2)⁻¹ := by
    simp [frameScalar, hq, SphereSumModel.denominator_of_small 0 h]
  rw [show c • w = frameScalar 0 q • ((-(c * offset q ^ 2)) • w) by
    rw [hk, smul_smul]; field_simp]
  exact coordChange_frameScalar 0 hq h _

theorem contMDiffOn_coveringRep :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin 1 → ℂ)) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × (Fin 1 → ℂ) => (⟨sphereMap a.1, (coveringScalar a.1 • a.2 : Fin 1 → ℂ)⟩ :
        TangentBundle 𝓘(ℝ, Fin 1 → ℂ) Line))
      (HeegaardFloer.strip ×ˢ univ) := by
  rintro a ⟨ha, -⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine Bundle.contMDiffAt_totalSpace.2
    ⟨(contMDiffWithinAt_sphereMap a.1).comp a contDiff_fst.contMDiff.contMDiffAt,
      contMDiffAt_iff_contDiffAt.2 ?_⟩
  rcases eq_or_ne (offset a.1) 0 with h | h
  · have hk : ContDiffAt ℝ ∞ (fun q => -(turn q.1 / sinQuotient (offset q) ^ 2)) a.1 :=
      (((contDiff_turn.comp contDiff_fst).contDiffAt).mul
        (((contDiff_sinQuotient.comp contDiff_offset).pow 2).contDiffAt.inv
          (by simp [h, sinQuotient_zero, Real.pi_ne_zero]))).neg
    refine ((hk.comp a contDiffAt_fst).smul contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_offset.comp continuous_fst).norm.continuousAt.eventually_le_const
      (show ‖offset a.1‖ < 1 / 12 by rw [h]; norm_num)] with b hb
    have hb' : ‖offset b.1‖ ≤ 1 / 12 := hb
    have hc : sphereMap a.1 = SphereSumModel.infinity := by simp [sphereMap, h]
    show (tangentBundleCore 𝓘(ℝ, Fin 1 → ℂ) Line).coordChange
        (achart (Fin 1 → ℂ) (sphereMap b.1)) (achart (Fin 1 → ℂ) (sphereMap a.1))
        (sphereMap b.1) (coveringScalar b.1 • b.2) = _
    rw [hc]
    show _ = (-(turn b.1.1 / sinQuotient (offset b.1) ^ 2)) • b.2
    rcases eq_or_ne (offset b.1) 0 with h' | h'
    · have hm : sphereMap b.1 = SphereSumModel.infinity := by simp [sphereMap, h']
      rw [hm, (tangentBundleCore _ _).coordChange_self _ _ (mem_achart_source _ _)]
      simp [coveringScalar, h', sinQuotient_zero]
    · rw [coordChange_smul h' hb']
      congr 1
      have ht : |b.1.2| ≤ 1 / 2 := by
        linarith [offset_im b.1 ▸ Complex.abs_im_le_norm (offset b.1)]
      rw [coveringScalar, if_neg h', denominator, factor_eq ht, bump_eq_one hb', mul_one,
        sub_add_cancel, ← mul_sinQuotient, mul_pow]
      field_simp
  · have hd : ContDiff ℝ ∞ denominator := contDiff_factor.add
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (bump.contDiff.comp contDiff_offset)))
    have hk : ContDiffAt ℝ ∞ (fun q => turn q.1 / denominator q) a.1 :=
      (contDiff_turn.comp contDiff_fst).contDiffAt.mul
        (hd.contDiffAt.inv (denominator_ne_zero ha h))
    refine ((hk.comp a contDiffAt_fst).smul contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_offset.comp continuous_fst).continuousAt.eventually_ne h] with b hb'
    have hb : offset b.1 ≠ 0 := hb'
    have hsource : sphereMap b.1 ∈ (achart (Fin 1 → ℂ) (sphereMap b.1)).1.source :=
      mem_chart_source _ _
    have hc : achart (Fin 1 → ℂ) (sphereMap a.1) = achart (Fin 1 → ℂ) (sphereMap b.1) := by
      apply Subtype.ext
      simp [achart, sphereMap, h, hb, chartAt_finite]
    show (tangentBundleCore 𝓘(ℝ, Fin 1 → ℂ) Line).coordChange
        (achart (Fin 1 → ℂ) (sphereMap b.1)) (achart (Fin 1 → ℂ) (sphereMap a.1))
        (sphereMap b.1) (coveringScalar b.1 • b.2) = _
    rw [hc, (tangentBundleCore _ _).coordChange_self _ _ hsource]
    simp [coveringScalar, hb]

theorem contMDiffOn_constantRep :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin 1 → ℂ)) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × (Fin 1 → ℂ) => (⟨finite 0, (turn a.1.1 • a.2 : Fin 1 → ℂ)⟩ :
        TangentBundle 𝓘(ℝ, Fin 1 → ℂ) Line)) (HeegaardFloer.strip ×ˢ univ) := by
  refine fun a _ => ContMDiffAt.contMDiffWithinAt ?_
  refine Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_const,
    contMDiffAt_iff_contDiffAt.2 ?_⟩
  refine (((contDiff_turn.comp contDiff_fst).comp contDiff_fst).smul
    contDiff_snd).contDiffAt.congr_of_eventuallyEq (.of_eq (funext fun b => ?_))
  exact (tangentBundleCore 𝓘(ℝ, Fin 1 → ℂ) Line).coordChange_self _ _
    (mem_achart_source _ _) _

theorem complexStructure_eq {c : ℂ} (hc : c ≠ 0) (w : Fin 1 → ℂ) :
    c⁻¹ • (Complex.I • (c • w)) = Complex.I • w := by
  rw [smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ hc, one_mul]

theorem constantRep_complexStructure (q : ℝ × ℝ) (w : Fin 1 → ℂ) :
    constantRep.coframe q (lineStructure q.1 (constantRep.map q) (constantRep.frame q w)) =
      Complex.I • w :=
  complexStructure_eq (turn_ne_zero _) w

theorem coveringRep_complexStructure {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    (w : Fin 1 → ℂ) :
    coveringRep.coframe q (lineStructure q.1 (coveringRep.map q) (coveringRep.frame q w)) =
      Complex.I • w :=
  complexStructure_eq (coveringScalar_ne_zero hq) w

/-- The map carries the operator of the constant strip to that of the covering strip. -/
theorem operator_bundleMap {ξ : ℝ × ℝ → Fin 1 → ℂ} (hξ : ξ ∈ stripSections 1) :
    coveringRep.operator lineStructure (fun q => bundleMap q (ξ q)) =
      fun q => bundleMap q (constantRep.operator lineStructure ξ q) := by
  funext q
  by_cases hq : q ∈ HeegaardFloer.strip
  · have hd : DifferentiableWithinAt ℝ ξ HeegaardFloer.strip q :=
      (hξ.1.2.1 q hq).differentiableWithinAt (by simp)
    have h0 : factor q = 0 → dbarFactor q = 0 := fun h => by
      obtain ⟨k, rfl⟩ := mem_range_points hq h
      exact dbarFactor_eq_zero (abs_points_snd k)
    have hm := (contDiff_factor.differentiable (by simp)).differentiableAt.hasFDerivAt (x := q)
    simp only [StripRep.operator, if_pos hq, constantRep_complexStructure,
      coveringRep_complexStructure hq, bundleMap_apply]
    have hmul : HasFDerivWithinAt (fun x => factor x • ξ x) _ HeegaardFloer.strip q :=
      hm.hasFDerivWithinAt.smul hd.hasFDerivWithinAt
    rw [hmul.fderivWithin
      ((((uniqueDiffOn_Icc (zero_lt_one' ℝ)).prod uniqueDiffOn_univ)) q hq)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coveringRep,
      constantRep, StripRep.potential, ContinuousLinearMap.coe_id', id_eq]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (factor q) 0 with h | h
    · have := h0 h
      rw [dbarFactor] at this
      simp [h]
      linear_combination (ξ q k) * this
    · field_simp [h, dbarFactor]
      rw [dbarFactor]
      ring
  · simp [StripRep.operator, hq, bundleMap_apply]

theorem contDiffOn_potential :
    ContDiffOn ℝ ∞ coveringRep.potential HeegaardFloer.strip := by
  intro q hq
  have hD : ContDiff ℝ ∞ dbarFactor :=
    (((contDiff_factor.fderiv_right (by simp)).clm_apply contDiff_const)).add
      (contDiff_const.mul ((contDiff_factor.fderiv_right (by simp)).clm_apply contDiff_const))
  refine (ContDiffAt.smul (f := fun q => -iπ / 2 - dbarFactor q / factor q)
    (g := fun _ => ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) ?_ contDiffAt_const).contDiffWithinAt
  refine contDiffAt_const.sub ?_
  rcases lt_or_ge |q.2| (1 / 2) with h | h
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.abs.continuousAt.eventually_lt_const h] with b hb
    simp [dbarFactor_eq_zero hb]
  · refine hD.contDiffAt.mul (contDiff_factor.contDiffAt.inv fun h0 => ?_)
    obtain ⟨k, rfl⟩ := mem_range_points hq h0
    linarith [abs_points_snd k]

/-! ### The classes -/

theorem finite_zero_mem (dir : ℂ) : finite 0 ∈ axis dir := ⟨0, by simp⟩

/-- The tangent space of an axis at zero is the axis. -/
theorem tangentVectors_axis {dir : ℂ} (hdir : dir ≠ 0) :
    tangentVectors (axis dir) (finite 0) = range fun r : ℝ => fun _ : Fin 1 => (r : ℂ) * dir := by
  ext v
  constructor
  · rintro ⟨c, hc, hr, h0, rfl⟩
    have hd := (hc.mdifferentiable (by simp)) 0
    rw [hd.mfderiv]
    set g : ℝ → Fin 1 → ℂ := writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) 0 c
    have hg : ∀ τ, ∃ r : ℝ, g τ = fun _ => (r : ℂ) * dir := fun τ => by
      obtain ⟨r, e⟩ := hr ⟨τ, rfl⟩
      refine ⟨r, ?_⟩
      simp only [g, writtenInExtChartAt, Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, chartAt_self_eq,
        OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq, h0,
        chartAt_finite, ← e, chartFinite_finite]
    let L : (Fin 1 → ℂ) →L[ℝ] ℝ :=
      Complex.imCLM.comp ((dir⁻¹ • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.proj 0))
    have hL : L ∘ g = fun _ => 0 := funext fun τ => by
      obtain ⟨r, e⟩ := hg τ
      show (dir⁻¹ * g τ 0).im = 0
      simp only [e]
      rw [show dir⁻¹ * ((r : ℂ) * dir) = r by field_simp, Complex.ofReal_im]
    have hz : L (fderivWithin ℝ g (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) 0) 1) = 0 := by
      simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_coe,
        chartAt_self_eq, OpenPartialHomeomorph.refl_apply]
      by_cases hdiff : DifferentiableAt ℝ g (0 : ℝ)
      · have := fderiv_comp (0 : ℝ) L.differentiableAt hdiff
        rw [hL, fderiv_fun_const, ContinuousLinearMap.fderiv] at this
        exact (DFunLike.congr_fun this (1 : ℝ)).symm
      · simp [fderiv_zero_of_not_differentiableAt hdiff]
    set w := fderivWithin ℝ g (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) 0) 1
    refine ⟨(dir⁻¹ * w 0).re, funext fun k => ?_⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    have hi : (dir⁻¹ * w 0).im = 0 := hz
    have : (((dir⁻¹ * w 0).re : ℝ) : ℂ) = dir⁻¹ * w 0 := Complex.ext (by simp) (by simp [hi])
    show (((dir⁻¹ * w 0).re : ℝ) : ℂ) * dir = w 0
    rw [this]
    field_simp
  · rintro ⟨r, rfl⟩
    let c : ℝ → Line := fun τ => finite ((τ * r : ℝ) * dir)
    have hlin : ContDiff ℝ ∞ fun τ : ℝ => (fun _ : Fin 1 => ((τ * r : ℝ) : ℂ) * dir) :=
      contDiff_pi.2 fun _ =>
        (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)).mul contDiff_const
    have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) ∞ c := by
      refine fun τ => contMDiffAt_iff_target.2 ⟨?_, contMDiffAt_iff_contDiffAt.2 ?_⟩
      · exact (OnePoint.continuous_coe.comp (by fun_prop)).continuousAt
      · refine hlin.contDiffAt.congr_of_eventuallyEq (.of_eq (funext fun τ' => ?_))
        simp [c, chartAt_finite, chartFinite_finite]
    refine ⟨c, hc, range_subset_iff.2 fun τ => ⟨τ * r, by simp [c]⟩, by simp [c], ?_⟩
    have hd : HasFDerivAt (fun τ : ℝ => (fun _ : Fin 1 => ((τ * r : ℝ) : ℂ) * dir))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (fun _ : Fin 1 => (r : ℂ) * dir) :
          ℝ →L[ℝ] (Fin 1 → ℂ)) (0 : ℝ) := by
      have := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (fun _ : Fin 1 => (r : ℂ) * dir)
      refine this.congr_of_eventuallyEq (.of_eq (funext fun τ => funext fun _ => ?_))
      simp [mul_assoc]
    rw [((hc.mdifferentiable (by simp)) 0).mfderiv]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_coe,
      chartAt_self_eq, OpenPartialHomeomorph.refl_apply]
    have hw : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) 0 c =
        fun τ : ℝ => (fun _ : Fin 1 => ((τ * r : ℝ) : ℂ) * dir) := funext fun τ => by
      simp [writtenInExtChartAt, c, chartAt_finite, chartFinite_finite, chartAt_self_eq]
    rw [hw]
    show fderiv ℝ _ (0 : ℝ) (1 : ℝ) = _
    rw [hd.fderiv]
    simp

theorem realVectors_one : realVectors 1 = range fun r : ℝ => fun _ : Fin 1 => (r : ℂ) := by
  ext v
  refine ⟨fun h => ⟨(v 0).re, funext fun k => ?_⟩, ?_⟩
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    exact Complex.ext (by simp) (by simp [h 0])
  · rintro ⟨r, rfl⟩ k
    simp

/-- A scalar `c = dir k`, `k` real and not zero, carries the real line to the axis of `dir`. -/
theorem image_realVectors {c dir : ℂ} {k : ℝ} (hk : k ≠ 0) (hc : c = k * dir) (hdir : dir ≠ 0) :
    (c • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) '' realVectors 1 =
      tangentVectors (axis dir) (finite 0) := by
  rw [tangentVectors_axis hdir, realVectors_one, ← range_comp]
  ext v
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r * k, funext fun _ => by simp [hc]; ring⟩
  · rintro ⟨r, rfl⟩
    refine ⟨r / k, funext fun _ => ?_⟩
    simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
      Pi.smul_apply, smul_eq_mul, hc]
    push_cast
    have : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
    field_simp

theorem turn_one : turn 1 = 1 := by simp [turn]

theorem turn_zero : turn 0 = Complex.I := by
  rw [turn, show iπ * ((1 - ((0 : ℝ) : ℂ)) / 2) = (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

/-- On the edges the factor is real and not zero. -/
theorem exists_factor_eq_real {s : ℝ} (hs : s = 0 ∨ s = 1) (t : ℝ) :
    ∃ k : ℝ, k ≠ 0 ∧ factor (s, t) = k ∧ 1 / 4 ≤ ‖offset (s, t)‖ := by
  have hn : (1 / 4 : ℝ) ≤ ‖offset (s, t)‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [offset_re]
    rcases hs with rfl | rfl <;> norm_num
  have him : (factor (s, t)).im = 0 := by
    have hS : ((Complex.sin (Real.pi * offset (s, t))) ^ 2).im = 0 := by
      have hz : (Real.pi : ℂ) * offset (s, t) =
          (Real.pi * (s - 1 / 2) : ℝ) + (Real.pi * t : ℝ) * Complex.I := by
        rw [offset_eq]; push_cast; ring
      rw [hz, Complex.sin_add_mul_I, sq]
      rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
      rcases hs with rfl | rfl <;>
        norm_num [Complex.mul_im, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
          show Real.pi * -(1 / 2) = -(Real.pi / 2) by ring, Real.cos_pi_div_two,
          Complex.ofReal_im, -Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh,
          -Complex.ofReal_cosh]
    have he : ∀ c : ℂ, c = 2 * iπ ∨ c = -(2 * iπ) → (Complex.exp (c * s)).im = 0 := by
      intro c hc
      rcases hs with rfl | rfl
      · simp
      · rcases hc with rfl | rfl <;>
          simp [Complex.exp_im, Real.sin_two_pi]
    have h1 := he _ (Or.inl rfl)
    have h2 := he _ (Or.inr rfl)
    rw [neg_mul] at h2
    simp [factor, h1, h2, hS]
  refine ⟨(factor (s, t)).re, fun h => ?_, Complex.ext (by simp) (by simp [him]), hn⟩
  have h0 : factor (s, t) = 0 := Complex.ext (by simpa using h) (by simpa using him)
  obtain ⟨k, hk⟩ := mem_range_points (q := (s, t))
    ⟨by rcases hs with rfl | rfl <;> norm_num, mem_univ _⟩ h0
  have := congrArg Prod.fst hk
  rcases hs with rfl | rfl <;> fin_cases k <;> norm_num [points, zeros] at this

theorem boundary (t : ℝ) :
    (coveringRep.frame (1, t) '' realVectors 1 = tangentVectors (axis 1) (finite 0) ∧
      coveringRep.frame (0, t) '' realVectors 1 =
        tangentVectors (axis Complex.I) (finite 0)) := by
  obtain ⟨k, hk, hf, hn⟩ := exists_factor_eq_real (Or.inr rfl) t
  obtain ⟨k', hk', hf', hn'⟩ := exists_factor_eq_real (Or.inl rfl) t
  exact ⟨image_realVectors (k := k⁻¹) (inv_ne_zero hk)
      (by rw [coveringScalar_of_le hn, hf, turn_one]; push_cast; ring) one_ne_zero,
    image_realVectors (k := k'⁻¹) (inv_ne_zero hk')
      (by rw [coveringScalar_of_le hn', hf', turn_zero]; push_cast; ring) Complex.I_ne_zero⟩

theorem frameInChart_eq (r : StripRep 1 Line) {q : ℝ × ℝ} (h : r.map q = finite 0) :
    r.frameInChart (finite 0) q = r.frame q := by
  rw [StripRep.frameInChart, h]
  rw [show (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (finite 0))
    (finite 0)) = ContinuousLinearMap.id ℝ (Fin 1 → ℂ) from mfderiv_extChartAt_self]
  exact ContinuousLinearMap.id_comp _

theorem hasDerivAt_turn (s : ℝ) : HasDerivAt turn (-iπ / 2 * turn s) s := by
  have h : HasDerivAt (fun x : ℝ => iπ * ((1 - (x : ℂ)) / 2)) (-iπ / 2) s := by
    have := (((hasDerivAt_id s).ofReal_comp.const_sub (1 : ℂ)).div_const 2).const_mul iπ
    refine this.congr_deriv ?_
    push_cast
    ring
  exact h.cexp.congr_deriv (by rw [turn]; ring)

/-- An end at which the frame is the turn times `e^{cs}` from the time two on. -/
theorem hasEnd_of_static {r : StripRep 1 Line} {σ : ℤˣ} (c : ℂ)
    (hr : ∀ p ∈ HeegaardFloer.strip, 2 ≤ ((σ : ℤ) : ℝ) * p.2 → r.map p = finite 0 ∧
      r.frame p = (turn p.1 * Complex.exp (c * p.1)) • ContinuousLinearMap.id ℝ _ ∧
      r.potential p = (-iπ / 2 + c) • ContinuousLinearMap.id ℝ _) :
    r.HasEnd (finite 0) σ := by
  set u : ℝ → ℂ := fun s => turn s * Complex.exp (c * s)
  have hu : ∀ s, u s ≠ 0 := fun s => mul_ne_zero (turn_ne_zero s) (Complex.exp_ne_zero _)
  refine ⟨fun s => u s • ContinuousLinearMap.id ℝ _, fun s => (u s)⁻¹ • ContinuousLinearMap.id ℝ _,
    fun s _ => frame_comp_coframe (hu s),
    ((contDiff_turn.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))).smul contDiff_const).contDiffOn,
    ⟨2, fun p hp h => by
      rw [(hr p hp h).1]; exact mem_extChartAt_source _⟩, ?_⟩
  have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F) (l : ℝ → F),
      (∀ p ∈ HeegaardFloer.strip, 2 ≤ ((σ : ℤ) : ℝ) * p.2 → f p = l p.1) →
      ConvergesAtEnd f l σ := by
    intro F _ _ f l h n
    refine ⟨1, one_pos, 0, 3, fun p hp hR => ?_⟩
    have hev : (fun q => f q - l q.1) =ᶠ[𝓝[HeegaardFloer.strip] p] fun _ => 0 := by
      have hc : ∀ᶠ q in 𝓝[HeegaardFloer.strip] p, 2 ≤ ((σ : ℤ) : ℝ) * q.2 :=
        mem_nhdsWithin_of_mem_nhds
          ((continuous_const.mul continuous_snd).continuousAt.eventually_const_le
            (show (2 : ℝ) < ((σ : ℤ) : ℝ) * p.2 by linarith))
      filter_upwards [self_mem_nhdsWithin, hc] with q hq hq'
      rw [h q hq hq', sub_self]
    rw [Filter.EventuallyEq.iteratedFDerivWithin_eq hev
      (by rw [h p hp (by linarith), sub_self]) n, iteratedFDerivWithin_fun_zero]
    simp
  refine ⟨key _ _ fun p hp h => by rw [(hr p hp h).1], key _ _ fun p hp h => by
    rw [frameInChart_eq r (hr p hp h).1, (hr p hp h).2.1], key _ _ fun p hp h => ?_⟩
  rw [(hr p hp h).2.2]
  have hd : HasDerivAt u ((-iπ / 2 + c) * u p.1) p.1 :=
    ((hasDerivAt_turn p.1).mul ((((hasDerivAt_id p.1).ofReal_comp).const_mul c).cexp)).congr_deriv
      (by simp [u]; ring)
  rw [((hd.smul_const (ContinuousLinearMap.id ℝ (Fin 1 → ℂ))).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ hp.1)]
  ext w k
  simp
  field_simp [hu p.1]

/-- A strip that is `0` outside the disc is the strip form of a disc between the axes. -/
theorem exists_class {v : ℝ × ℝ → Line} (hv : ContinuousOn v HeegaardFloer.strip)
    (h0 : ∀ q ∈ HeegaardFloer.strip, 1 / 4 ≤ ‖offset q‖ → v q = finite 0) :
    ∃ (u : C(Metric.closedBall (0 : ℂ) 1, Line)),
      IsWhitneyDisk (axis 1) (axis Complex.I) (finite 0) (finite 0) u ∧
      ∀ p ∈ HeegaardFloer.strip, v p = diskExtension u (HeegaardFloer.stripPoint p) := by
  have hfar : ∀ q ∈ HeegaardFloer.strip, 1 ≤ |q.2| → v q = finite 0 := fun q hq h =>
    h0 q hq (by linarith [offset_im q ▸ Complex.abs_im_le_norm (offset q)])
  obtain ⟨u, hub, hut, hu⟩ := exists_disc_of_strip hv (x := finite 0) (y := finite 0)
    (fun U hU => ⟨-1, fun z hz => by
      rw [hfar z ⟨hz.1, mem_univ _⟩ (le_abs.2 (Or.inr (by linarith [show z.2 ≤ -1 from hz.2])))]
      exact mem_of_mem_nhds hU⟩)
    (fun U hU => ⟨1, fun z hz => by
      rw [hfar z ⟨hz.1, mem_univ _⟩ (le_abs.2 (Or.inl hz.2))]
      exact mem_of_mem_nhds hU⟩)
  have hedge : ∀ s : ℝ, s = 0 ∨ s = 1 → ∀ t, v (s, t) = finite 0 := fun s hs t =>
    h0 _ ⟨by rcases hs with rfl | rfl <;> norm_num, mem_univ _⟩
      (exists_factor_eq_real hs t).choose_spec.2.2
  refine ⟨u, StripPath.isWhitneyDisk_of_stripArc hub hut ⟨finite_zero_mem _, finite_zero_mem _⟩
    ⟨finite_zero_mem _, finite_zero_mem _⟩ (fun t => ?_) (fun t => ?_), fun p hp => ?_⟩
  · rw [StripPath.stripArc_eq_stripForm, hu _ ⟨by norm_num, mem_univ _⟩]
    show v (0, t) ∈ axis Complex.I
    rw [hedge 0 (Or.inl rfl)]
    exact finite_zero_mem _
  · rw [StripPath.stripArc_eq_stripForm, hu _ ⟨by norm_num, mem_univ _⟩]
    show v (1, t) ∈ axis 1
    rw [hedge 1 (Or.inr rfl)]
    exact finite_zero_mem _
  · rw [← hu p hp]
    simp only [stripForm, HeegaardFloer.stripPoint, HeegaardFloer.stripMap, mul_comm Complex.I,
      mul_assoc]

/-- The constant strip lies over a class of disks between the axes. -/
theorem exists_isOver_constantRep :
    ∃ φ : WhitneyClass (axis 1) (axis Complex.I) (finite 0) (finite 0),
      constantRep.IsOver φ := by
  obtain ⟨u, hu, hv⟩ := exists_class (v := fun _ => finite 0) continuousOn_const fun _ _ _ => rfl
  have he : ∀ σ, constantRep.HasEnd (finite 0) σ := fun σ => hasEnd_of_static 0 fun p _ _ => by
    simp [constantRep, StripRep.map, StripRep.frame, StripRep.potential]
  exact ⟨_, ⟨u, hu, rfl, hv⟩, fun q _ => frame_comp_coframe (turn_ne_zero _),
    contMDiffOn_constantRep, contDiffOn_const, fun t =>
      ⟨image_realVectors (k := 1) one_ne_zero (by simp [turn_one]) one_ne_zero,
        image_realVectors (k := 1) one_ne_zero (by simp [turn_zero]) Complex.I_ne_zero⟩,
    he _, he _⟩

/-- Beyond the time one the factor is an exponential, and so is its derivative. -/
theorem factor_late {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q : ℝ × ℝ} (h : 1 < σ * q.2) :
    factor q = Complex.exp (-(2 * iπ * σ) * q.1) ∧
      dbarFactor q = -(2 * iπ * σ) * factor q := by
  have hf : ∀ x : ℝ × ℝ, 1 ≤ σ * x.2 → factor x = Complex.exp (-(2 * iπ * σ) * x.1) := by
    intro x hx
    rcases hσ with rfl | rfl
    · simp [factor, weight_eq_one hx,
        weight_eq_zero (show (-1 : ℝ) * x.2 ≤ 1 / 2 by linarith)]
    · simp [factor, weight_eq_one hx,
        weight_eq_zero (show (1 : ℝ) * x.2 ≤ 1 / 2 by linarith)]
  refine ⟨hf q h.le, ?_⟩
  have hev : factor =ᶠ[𝓝 q] fun x => Complex.exp (-(2 * iπ * σ) * x.1) :=
    ((continuous_const.mul continuous_snd).continuousAt.eventually_const_lt h).mono
      fun x hx => hf x hx.le
  have hd : HasFDerivAt (fun x : ℝ × ℝ => Complex.exp (-(2 * iπ * σ) * x.1))
      (Complex.exp (-(2 * iπ * σ) * q.1) • ((-(2 * iπ * σ)) •
        Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) q :=
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.const_mul _).cexp
  rw [dbarFactor, hev.fderiv_eq, hd.fderiv, hf q h.le]
  simp
  ring

theorem coveringRep_hasEnd (σ : ℤˣ) : coveringRep.HasEnd (finite 0) σ := by
  have hσ : ((σ : ℤ) : ℝ) = 1 ∨ ((σ : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  refine hasEnd_of_static (2 * iπ * ((((σ : ℤ) : ℝ)) : ℂ)) fun p hp h => ?_
  have hn : 1 / 4 ≤ ‖offset p‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [offset_im, le_abs]
    rcases hσ with e | e <;> rw [e] at h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  obtain ⟨hf, hd⟩ := factor_late hσ (q := p) (by linarith)
  refine ⟨sphereMap_of_le hn, ?_, ?_⟩
  · show coveringScalar p • _ = _
    rw [coveringScalar_of_le hn, hf, neg_mul, Complex.exp_neg, div_inv_eq_mul]
  · show (_ - dbarFactor p / factor p) • _ = _
    rw [hd, mul_div_assoc, div_self (by rw [hf]; exact Complex.exp_ne_zero _), mul_one,
      sub_neg_eq_add]

/-- The covering strip lies over a class of disks between the axes. -/
theorem exists_isOver_coveringRep :
    ∃ φ : WhitneyClass (axis 1) (axis Complex.I) (finite 0) (finite 0),
      coveringRep.IsOver φ := by
  obtain ⟨u, hu, hv⟩ := exists_class (v := sphereMap)
    (fun q _ => (contMDiffWithinAt_sphereMap q).continuousAt.continuousWithinAt)
    fun q _ h => sphereMap_of_le h
  refine ⟨_, ⟨u, hu, rfl, hv⟩, fun q hq => frame_comp_coframe (coveringScalar_ne_zero hq),
    contMDiffOn_coveringRep, contDiffOn_potential, fun t => ?_, coveringRep_hasEnd _,
    coveringRep_hasEnd _⟩
  have hm : ∀ s : ℝ, s = 0 ∨ s = 1 → coveringRep.map (s, t) = finite 0 := fun s hs =>
    sphereMap_of_le (exists_factor_eq_real hs t).choose_spec.2.2
  rw [hm 1 (Or.inr rfl), hm 0 (Or.inl rfl)]
  exact boundary t

end FloerAnalysis.SphereSumClass
