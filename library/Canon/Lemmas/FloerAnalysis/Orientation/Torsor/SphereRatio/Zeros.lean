/-
A function of the strip with prescribed simple zeros that is an exponential at the upper end.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.SimpleZero
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A factor with simple zeros

In coordinates scaled about the middle point `(1/2, 0)` of the strip a function is built that has
`n` simple positive zeros there, is holomorphic near them, is one on the edges and far down, and is
`e^{-2πins}` far up.  Outside a small disc it is a power of a rotation.

## Main definitions

* `FloerAnalysis.Orientation.blend`: the join of three functions of the line.
* `FloerAnalysis.Orientation.zeroFactor`: the function, with zeros `zeroPoint`.
* `FloerAnalysis.Orientation.turnAngle`: its angle outside the disc.
* `FloerAnalysis.Orientation.logDbar`: the quotient of `∂̄ f` by `f`.

## Main results

* `FloerAnalysis.Orientation.zeroFactor_eq_zero_iff`: the zeros.
* `FloerAnalysis.Orientation.fderiv_zeroFactor`: they are simple and positive.
* `FloerAnalysis.Orientation.zeroFactor_of_outside`: the values outside the disc.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

/-- The function that is `l` up to `-1`, `h` from `1` on, and `m` between `-1/2` and `1/2`. -/
def blend (l m h x : ℝ) : ℝ :=
  Real.smoothTransition (-(2 * x) - 1) * l +
    (1 - Real.smoothTransition (-(2 * x) - 1) - Real.smoothTransition (2 * x - 1)) * m +
    Real.smoothTransition (2 * x - 1) * h

theorem blend_of_le {l m h x : ℝ} (hx : x ≤ -1) : blend l m h x = l := by
  simp [blend, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -(2 * x) - 1 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 2 * x - 1 ≤ (0 : ℝ) by linarith)]

theorem blend_of_ge {l m h x : ℝ} (hx : 1 ≤ x) : blend l m h x = h := by
  simp [blend, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * x - 1 by linarith),
    Real.smoothTransition.zero_of_nonpos (show -(2 * x) - 1 ≤ (0 : ℝ) by linarith)]

theorem blend_of_abs_le {l m h x : ℝ} (hx : |x| ≤ 1 / 2) : blend l m h x = m := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  simp [blend, Real.smoothTransition.zero_of_nonpos (show 2 * x - 1 ≤ (0 : ℝ) by linarith),
    Real.smoothTransition.zero_of_nonpos (show -(2 * x) - 1 ≤ (0 : ℝ) by linarith)]

/-- For `x ≥ 0` the blend is a convex combination of the middle and the right value. -/
theorem blend_of_nonneg {l m h x : ℝ} (hx : 0 ≤ x) :
    blend l m h x =
      (1 - Real.smoothTransition (2 * x - 1)) * m + Real.smoothTransition (2 * x - 1) * h := by
  simp [blend, Real.smoothTransition.zero_of_nonpos (show -(2 * x) - 1 ≤ (0 : ℝ) by linarith)]

/-- For `x ≤ 0` it is a convex combination of the left and the middle value. -/
theorem blend_of_nonpos {l m h x : ℝ} (hx : x ≤ 0) :
    blend l m h x =
      Real.smoothTransition (-(2 * x) - 1) * l +
        (1 - Real.smoothTransition (-(2 * x) - 1)) * m := by
  simp [blend, Real.smoothTransition.zero_of_nonpos (show 2 * x - 1 ≤ (0 : ℝ) by linarith)]

theorem contDiff_blend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m x : E → ℝ}
    (l h : ℝ) (hm : ContDiff ℝ ∞ m) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ fun e => blend l (m e) h (x e) := by
  have h1 : ContDiff ℝ ∞ fun e => Real.smoothTransition (2 * x e - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hx).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun e => Real.smoothTransition (-(2 * x e) - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hx).neg.sub contDiff_const)
  exact ((h2.mul contDiff_const).add
    (((contDiff_const.sub h2).sub h1).mul hm)).add (h1.mul contDiff_const)

theorem blend_same (l x : ℝ) : blend l l l x = l := by
  simp only [blend]
  ring

/-- A step from `0` to `1` that is `1/2` at zero only. -/
def phaseStep (a : ℝ) : ℝ := blend 0 (1 / 2 + a / 4) 1 a

theorem contDiff_phaseStep : ContDiff ℝ ∞ phaseStep :=
  contDiff_blend 0 1 (contDiff_const.add (contDiff_id.div_const 4)) contDiff_id

theorem phaseStep_mem (a : ℝ) : phaseStep a ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt 1 |a| with ha | ha
  · rcases le_abs.1 ha with h | h
    · simp [phaseStep, blend_of_ge h]
    · simp [phaseStep, blend_of_le (show a ≤ -1 by linarith)]
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  rcases le_total 0 a with h | h
  · have s0 := Real.smoothTransition.nonneg (2 * a - 1)
    have s1 := Real.smoothTransition.le_one (2 * a - 1)
    rw [phaseStep, blend_of_nonneg h]
    constructor <;> nlinarith
  · have s0 := Real.smoothTransition.nonneg (-(2 * a) - 1)
    have s1 := Real.smoothTransition.le_one (-(2 * a) - 1)
    rw [phaseStep, blend_of_nonpos h]
    constructor <;> nlinarith

theorem phaseStep_ne_half {a : ℝ} (ha : a ≠ 0) : phaseStep a ≠ 1 / 2 := by
  rcases lt_or_gt_of_ne ha with h | h
  · refine ne_of_lt ?_
    rcases lt_or_ge a (-1) with h' | h'
    · rw [phaseStep, blend_of_le h'.le]; norm_num
    have s0 := Real.smoothTransition.nonneg (-(2 * a) - 1)
    have s1 := Real.smoothTransition.le_one (-(2 * a) - 1)
    rw [phaseStep, blend_of_nonpos h.le]
    nlinarith
  · refine ne_of_gt ?_
    rcases lt_or_ge 1 a with h' | h'
    · rw [phaseStep, blend_of_ge h'.le]; norm_num
    have s0 := Real.smoothTransition.nonneg (2 * a - 1)
    have s1 := Real.smoothTransition.le_one (2 * a - 1)
    rw [phaseStep, blend_of_nonneg h.le]
    nlinarith

/-- Beyond distance one the phase is an integer. -/
theorem phaseStep_eq_zero_or_one {a : ℝ} (ha : 1 ≤ |a|) :
    phaseStep a = 0 ∨ phaseStep a = 1 := by
  rcases le_abs.1 ha with h | h
  · exact Or.inr (blend_of_ge h)
  · exact Or.inl (blend_of_le (by linarith))

/-! ### One zero -/

/-- The modulus of the turning summand at height `v`. -/
def turningSize (v : ℝ) : ℝ := blend 0 (Real.exp (Real.pi / 2 * v)) 1 v

/-- The modulus of the constant summand at height `v`. -/
def constantSize (v : ℝ) : ℝ := blend 1 1 0 v

theorem contDiff_turningSize : ContDiff ℝ ∞ turningSize :=
  contDiff_blend 0 1 (contDiff_const.mul contDiff_id).exp contDiff_id

theorem contDiff_constantSize : ContDiff ℝ ∞ constantSize :=
  contDiff_blend 1 0 contDiff_const contDiff_id

theorem sizes_pos (v : ℝ) :
    0 ≤ turningSize v ∧ 0 ≤ constantSize v ∧ 0 < turningSize v + constantSize v ∧
      (turningSize v = constantSize v → v = 0) := by
  have he := Real.exp_pos (Real.pi / 2 * v)
  rcases le_total 0 v with h | h
  · have s0 := Real.smoothTransition.nonneg (2 * v - 1)
    have s1 := Real.smoothTransition.le_one (2 * v - 1)
    simp only [turningSize, constantSize, blend_of_nonneg h]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, fun e => ?_⟩
    by_contra hv
    have h' : 1 < Real.exp (Real.pi / 2 * v) := Real.one_lt_exp_iff.2
      (mul_pos (by positivity) (lt_of_le_of_ne h (Ne.symm hv)))
    rcases eq_or_lt_of_le s1 with e1 | e1
    · rw [e1] at e; simp at e
    · nlinarith
  · have s0 := Real.smoothTransition.nonneg (-(2 * v) - 1)
    have s1 := Real.smoothTransition.le_one (-(2 * v) - 1)
    simp only [turningSize, constantSize, blend_of_nonpos h]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, fun e => ?_⟩
    by_contra hv
    have h' : Real.exp (Real.pi / 2 * v) < 1 := Real.exp_lt_one_iff.2
      (mul_neg_of_pos_of_neg (by positivity) (lt_of_le_of_ne h hv))
    rcases eq_or_lt_of_le s1 with e1 | e1
    · rw [e1] at e; simp at e
    · nlinarith

/-- The function with one zero, at the origin. -/
def oneZero (x : ℝ × ℝ) : ℂ :=
  ((constantSize x.2 : ℂ) +
      turningSize x.2 * Complex.exp (-(2 * Real.pi * Complex.I) * phaseStep x.1)) *
    ((blend (turningSize x.2 + constantSize x.2) 1 (turningSize x.2 + constantSize x.2) x.1)⁻¹ : ℝ)

theorem oneZero_denominator_pos (x : ℝ × ℝ) :
    0 < blend (turningSize x.2 + constantSize x.2) 1 (turningSize x.2 + constantSize x.2) x.1 := by
  obtain ⟨-, -, h, -⟩ := sizes_pos x.2
  rcases le_total 0 x.1 with hx | hx
  · rw [blend_of_nonneg hx]
    have s0 := Real.smoothTransition.nonneg (2 * x.1 - 1)
    have s1 := Real.smoothTransition.le_one (2 * x.1 - 1)
    rcases eq_or_lt_of_le s1 with e | e
    · simp [e, h]
    · nlinarith
  · rw [blend_of_nonpos hx]
    have s0 := Real.smoothTransition.nonneg (-(2 * x.1) - 1)
    have s1 := Real.smoothTransition.le_one (-(2 * x.1) - 1)
    rcases eq_or_lt_of_le s1 with e | e
    · simp [e, h]
    · nlinarith

theorem contDiff_oneZero : ContDiff ℝ ∞ oneZero := by
  have hv : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x : ℝ × ℝ => (f x.2 : ℂ) :=
    fun hf => Complex.ofRealCLM.contDiff.comp (hf.comp contDiff_snd)
  refine ((hv contDiff_constantSize).add ((hv contDiff_turningSize).mul
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_phaseStep.comp contDiff_fst))).cexp)).mul
    (Complex.ofRealCLM.contDiff.comp (ContDiff.inv ?_ fun x => (oneZero_denominator_pos x).ne'))
  have hd : ContDiff ℝ ∞ fun x : ℝ × ℝ => turningSize x.2 + constantSize x.2 :=
    (contDiff_turningSize.comp contDiff_snd).add (contDiff_constantSize.comp contDiff_snd)
  simp only [blend]
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.smoothTransition (2 * x.1 - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.smoothTransition (-(2 * x.1) - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).neg.sub contDiff_const)
  exact ((h2.mul hd).add (((contDiff_const.sub h2).sub h1).mul contDiff_const)).add (h1.mul hd)

/-- The only zero is the origin. -/
theorem oneZero_eq_zero_iff {x : ℝ × ℝ} : oneZero x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [oneZero, mul_eq_zero,
      or_iff_left (Complex.ofReal_ne_zero.2 (inv_ne_zero (oneZero_denominator_pos x).ne'))] at h
    obtain ⟨ha, hb, hab, heq⟩ := sizes_pos x.2
    set θ : ℝ := -(2 * Real.pi) * phaseStep x.1 with hθ
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * phaseStep x.1 = (θ : ℂ) * Complex.I by
      rw [hθ]; push_cast; ring] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
    have ha0 : turningSize x.2 ≠ 0 := fun e => by rw [e] at hre hab; linarith
    have hs : Real.sin θ = 0 := him.resolve_left ha0
    have hc : Real.cos θ = -1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 hs with e | e
      · rw [e] at hre; linarith
      · exact e
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1
      (show Complex.exp ((θ + Real.pi : ℝ) * Complex.I) = 1 by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_pi,
        Real.sin_add_pi, hc, hs]
      simp)
    replace hk : θ + Real.pi = k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
    obtain ⟨s0, s1⟩ := phaseStep_mem x.1
    have hpi := Real.pi_pos
    have hk' : 2 * phaseStep x.1 = 1 - 2 * (k : ℝ) := by
      rw [hθ] at hk
      nlinarith
    have h2 : (1 - 2 * k : ℤ) = 1 := by
      have l0 : (0 : ℝ) ≤ ((1 - 2 * k : ℤ) : ℝ) := by push_cast; linarith
      have l1 : ((1 - 2 * k : ℤ) : ℝ) ≤ 2 := by push_cast; linarith
      have l0' : (0 : ℤ) ≤ 1 - 2 * k := by exact_mod_cast l0
      have l1' : 1 - 2 * k ≤ 2 := by exact_mod_cast l1
      omega
    have hx1 : x.1 = 0 := by
      by_contra hne
      refine phaseStep_ne_half hne ?_
      have : ((1 - 2 * k : ℤ) : ℝ) = 1 := by exact_mod_cast h2
      push_cast at this
      linarith
    rw [hc] at hre
    exact Prod.ext hx1 (heq (by linarith))
  · rintro rfl
    have : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      rw [show -(2 * (Real.pi : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    simp [oneZero, phaseStep, constantSize, turningSize,
      blend_of_abs_le (show |(0 : ℝ)| ≤ 1 / 2 by norm_num), -one_div, ← neg_mul]
    simp [one_div] at this
    simp [this]

/-- Where the phase is an integer, and far down, the function is one. -/
theorem oneZero_eq_one {x : ℝ × ℝ} (h : 1 ≤ |x.1| ∨ x.2 ≤ -1) : oneZero x = 1 := by
  rcases h with h | h
  · have he : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * phaseStep x.1) = 1 := by
      rcases phaseStep_eq_zero_or_one h with e | e <;> rw [e]
      · simp
      · exact Complex.exp_eq_one_iff.2 ⟨-1, by push_cast; ring⟩
    have hden : blend (turningSize x.2 + constantSize x.2) 1
        (turningSize x.2 + constantSize x.2) x.1 = turningSize x.2 + constantSize x.2 := by
      rcases le_abs.1 h with h' | h'
      · exact blend_of_ge h'
      · exact blend_of_le (by linarith)
    rw [oneZero, he, mul_one, hden, add_comm, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (sizes_pos x.2).2.2.1.ne', Complex.ofReal_one]
  · simp [oneZero, turningSize, constantSize, blend_of_le h, blend_same]

/-- Far up it is the exponential of the phase. -/
theorem oneZero_of_ge {x : ℝ × ℝ} (h : 1 ≤ x.2) :
    oneZero x = Complex.exp (-(2 * Real.pi * Complex.I) * phaseStep x.1) := by
  simp [oneZero, turningSize, constantSize, blend_of_ge h, blend_same]

/-- Near the origin it is holomorphic. -/
theorem oneZero_of_near {x : ℝ × ℝ} (h₁ : |x.1| ≤ 1 / 2) (h₂ : |x.2| ≤ 1 / 2) :
    oneZero x =
      1 - Complex.exp (-(Real.pi / 2 * Complex.I) * (x.1 + x.2 * Complex.I)) := by
  have e : -((Real.pi : ℂ) / 2 * Complex.I) * (x.1 + x.2 * Complex.I) =
      ((Real.pi / 2 * x.2 : ℝ) : ℂ) +
        -(2 * (Real.pi : ℂ) * Complex.I) * ((1 / 2 + x.1 / 4 : ℝ) : ℂ) + Real.pi * Complex.I := by
    push_cast
    linear_combination (-((Real.pi : ℂ) / 2) * x.2) * Complex.I_mul_I
  rw [oneZero, e, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  simp [constantSize, turningSize, phaseStep, blend_of_abs_le h₁, blend_of_abs_le h₂]

/-! ### Several zeros -/

/-- The coordinates scaled about the middle of the strip. -/
def scaled (q : ℝ × ℝ) : ℝ × ℝ := (16 * (q.1 - 1 / 2), 16 * q.2)

theorem contDiff_scaled : ContDiff ℝ ∞ scaled :=
  (contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk (contDiff_const.mul contDiff_snd)

/-- The scaled height of the zero number `k` of `n`. -/
def zeroHeight (n : ℕ) (k : Fin n) : ℝ := (k : ℕ) / (2 * (n + 1))

theorem zeroHeight_mem (n : ℕ) (k : Fin n) : 0 ≤ zeroHeight n k ∧ zeroHeight n k < 1 / 2 := by
  refine ⟨by unfold zeroHeight; positivity, ?_⟩
  rw [zeroHeight, div_lt_iff₀ (by positivity)]
  have : ((k : ℕ) : ℝ) < n := Nat.cast_lt.2 k.2
  linarith

/-- The zero number `k` of `n`. -/
def zeroPoint (n : ℕ) (k : Fin n) : ℝ × ℝ := (1 / 2, zeroHeight n k / 16)

theorem zeroPoint_injective (n : ℕ) : Function.Injective (zeroPoint n) := fun j k h => by
  have h2 := congrArg Prod.snd h
  simp only [zeroPoint, zeroHeight] at h2
  field_simp at h2
  exact Fin.ext (by exact_mod_cast h2)

theorem zeroPoint_mem (n : ℕ) (k : Fin n) : zeroPoint n k ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
  ⟨by norm_num [zeroPoint], mem_univ _⟩

/-- The share of the linear phase, zero up to the time one and one from the time two on. -/
def phaseShare (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

/-- The angle of the factor outside the disc. -/
def turnAngle (q : ℝ × ℝ) : ℝ :=
  phaseShare q.2 * (q.1 - phaseStep (scaled q).1) +
    if 0 < q.2 then phaseStep (scaled q).1 else 0

/-- The function with the zeros `zeroPoint n`. -/
def zeroFactor (n : ℕ) (q : ℝ × ℝ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I) * n *
      (phaseShare q.2 * (q.1 - phaseStep (scaled q).1) : ℝ)) *
    ∏ k : Fin n, oneZero ((scaled q).1, (scaled q).2 - zeroHeight n k)

theorem contDiff_zeroFactor (n : ℕ) : ContDiff ℝ ∞ (zeroFactor n) := by
  refine ContDiff.mul ?_ (contDiff_prod fun k _ => contDiff_oneZero.comp
    ((contDiff_fst.comp contDiff_scaled).prodMk
      ((contDiff_snd.comp contDiff_scaled).sub contDiff_const)))
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (((Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const))).mul
      (contDiff_fst.sub (contDiff_phaseStep.comp (contDiff_fst.comp contDiff_scaled)))))).cexp

/-- The zeros of the factor. -/
theorem zeroFactor_eq_zero_iff {n : ℕ} {q : ℝ × ℝ} :
    zeroFactor n q = 0 ↔ q ∈ range (zeroPoint n) := by
  simp only [zeroFactor, mul_eq_zero, Complex.exp_ne_zero, false_or, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, oneZero_eq_zero_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    mem_range, scaled, zeroPoint]
  refine exists_congr fun k => ⟨fun ⟨h1, h2⟩ => ⟨?_, by linarith⟩,
    fun ⟨h1, h2⟩ => ⟨Or.inr (by linarith), by linarith⟩⟩
  rcases h1 with h1 | h1 <;> linarith

/-- Outside the box the factor is a rotation by the angle. -/
theorem zeroFactor_of_outside {n : ℕ} {q : ℝ × ℝ}
    (h : 1 ≤ |(scaled q).1| ∨ (scaled q).2 ≤ -1 ∨ 3 / 2 ≤ (scaled q).2) :
    zeroFactor n q = Complex.exp (-(2 * Real.pi * Complex.I) * n * turnAngle q) := by
  set σ := phaseStep (scaled q).1
  have hprod : (∏ k : Fin n, oneZero ((scaled q).1, (scaled q).2 - zeroHeight n k)) =
      Complex.exp (-(2 * Real.pi * Complex.I) * n * ((if 0 < q.2 then σ else 0 : ℝ) : ℂ)) := by
    have hone : (1 ≤ |(scaled q).1| ∨ (scaled q).2 ≤ -1) →
        (∏ k : Fin n, oneZero ((scaled q).1, (scaled q).2 - zeroHeight n k)) = 1 := fun h' =>
      Finset.prod_eq_one fun k _ => oneZero_eq_one (h'.imp id fun hb => by
        show (scaled q).2 - _ ≤ -1
        linarith [(zeroHeight_mem n k).1])
    rcases h with h | h | h
    · rw [hone (Or.inl h)]
      refine (Complex.exp_eq_one_iff.2 ?_).symm
      split_ifs
      · rcases phaseStep_eq_zero_or_one h with e | e
        · exact ⟨0, by simp [σ, e]⟩
        · exact ⟨-n, by simp [σ, e]; ring⟩
      · exact ⟨0, by simp⟩
    · rw [hone (Or.inr h), if_neg (by simp [scaled] at h; linarith)]
      simp
    · rw [if_pos (by simp [scaled] at h; linarith), Finset.prod_congr rfl fun k _ =>
        show _ = Complex.exp (-(2 * Real.pi * Complex.I) * σ) from
          oneZero_of_ge (x := ((scaled q).1, (scaled q).2 - zeroHeight n k))
            (by show 1 ≤ (scaled q).2 - _; linarith [(zeroHeight_mem n k).2]),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
      congr 1
      ring
  rw [zeroFactor, hprod, ← Complex.exp_add, turnAngle]
  congr 1
  push_cast
  ring

/-- The entire function that is the factor near its zeros. -/
def localFactor (n : ℕ) (z : ℂ) : ℂ :=
  ∏ k : Fin n, (1 - Complex.exp (-(Real.pi / 2 * Complex.I) *
    (16 * z - zeroHeight n k * Complex.I)))

/-- Near a zero the factor is holomorphic. -/
theorem zeroFactor_eventuallyEq (n : ℕ) (k : Fin n) :
    zeroFactor n =ᶠ[𝓝 (zeroPoint n k)]
      fun q => localFactor n (planeCoord (1 / 2, 0) q) := by
  obtain ⟨h0, h1⟩ := zeroHeight_mem n k
  have hev : ∀ᶠ q in 𝓝 (zeroPoint n k), |(scaled q).1| < 1 / 2 ∧ q.2 < 1 ∧
      ∀ j : Fin n, |(scaled q).2 - zeroHeight n j| < 1 / 2 := by
    refine (((continuous_fst.comp contDiff_scaled.continuous).abs.continuousAt.eventually_lt_const
      (by simp [scaled, zeroPoint])).and ((continuous_snd.continuousAt.eventually_lt_const
        (show (zeroPoint n k).2 < 1 by show zeroHeight n k / 16 < 1; linarith)).and
          (eventually_all.2 fun j =>
            (((continuous_snd.comp contDiff_scaled.continuous).sub
              continuous_const).abs.continuousAt.eventually_lt_const ?_))))
    obtain ⟨j0, j1⟩ := zeroHeight_mem n j
    simp only [Pi.sub_apply, Function.comp_apply, scaled, zeroPoint]
    rw [abs_lt]
    constructor <;> linarith
  filter_upwards [hev] with q hq
  rw [zeroFactor, localFactor]
  simp only [phaseShare, Real.smoothTransition.zero_of_nonpos
    (show q.2 - 1 ≤ 0 by linarith [hq.2.1]),
    zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [oneZero_of_near (x := ((scaled q).1, (scaled q).2 - zeroHeight n j)) hq.1.le (hq.2.2 j).le]
  simp only [scaled, planeCoord]
  congr 2
  push_cast
  ring

theorem differentiable_localFactor (n : ℕ) : Differentiable ℂ (localFactor n) := by
  unfold localFactor
  fun_prop

/-- An entire function of the coordinate has the derivative of a complex linear map. -/
theorem fderiv_comp_planeCoord {F : ℂ → ℂ} (hF : Differentiable ℂ F) (p q v : ℝ × ℝ) :
    fderiv ℝ (fun x => F (planeCoord p x)) q v =
      deriv F (planeCoord p q) * (v.1 + Complex.I * v.2) := by
  have h := ((hF (planeCoord p q)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp q
    (hasFDerivAt_planeCoord p q)
  refine (DFunLike.congr_fun h.fderiv v).trans ?_
  simp
  ring

/-- Near a zero `∂̄` of the factor vanishes. -/
theorem dbar_zeroFactor_eventually (n : ℕ) (k : Fin n) :
    ∀ᶠ q in 𝓝 (zeroPoint n k), dbar (zeroFactor n) q = 0 := by
  filter_upwards [(zeroFactor_eventuallyEq n k).fderiv (𝕜 := ℝ)] with q hq
  simp only [dbar, hq, fderiv_comp_planeCoord (differentiable_localFactor n)]
  push_cast
  linear_combination deriv (localFactor n) (planeCoord (1 / 2, 0) q) * Complex.I_mul_I

/-- **The zeros are simple and positive.** -/
theorem fderiv_zeroFactor (n : ℕ) (k : Fin n) :
    fderiv ℝ (zeroFactor n) (zeroPoint n k) (1, 0) ≠ 0 ∧
      fderiv ℝ (zeroFactor n) (zeroPoint n k) (0, 1) =
        Complex.I * fderiv ℝ (zeroFactor n) (zeroPoint n k) (1, 0) := by
  rw [(zeroFactor_eventuallyEq n k).fderiv_eq (𝕜 := ℝ)]
  simp only [fderiv_comp_planeCoord (differentiable_localFactor n)]
  refine ⟨?_, by push_cast; ring⟩
  set z := planeCoord (1 / 2, 0) (zeroPoint n k)
  have hz : 16 * z - zeroHeight n k * Complex.I = 0 := by
    simp [z, planeCoord, zeroPoint]; ring
  set c : ℂ := -(Real.pi / 2 * Complex.I)
  have hd : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun w => 1 - Complex.exp (c * (16 * w - zeroHeight n j * Complex.I)))
        (-(Complex.exp (c * (16 * z - zeroHeight n j * Complex.I)) * (c * (16 * 1)))) z :=
    fun j _ => ((((hasDerivAt_id z).const_mul (16 : ℂ)).sub_const _).const_mul c).cexp.const_sub 1
  have h := HasDerivAt.finsetProd hd
  rw [show localFactor n = ∏ i : Fin n, fun w : ℂ =>
      1 - Complex.exp (c * (16 * w - zeroHeight n i * Complex.I)) from
    funext fun w => by simp [localFactor, c], h.deriv, Finset.sum_eq_single k (fun j _ hj => ?_)
    (fun h => absurd (Finset.mem_univ k) h)]
  · simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero, mul_one, smul_eq_mul,
      hz, Complex.exp_zero, one_mul]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j hj => ?_) ?_
    · intro e
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 e).symm
      have hre := congrArg Complex.im hm
      simp [c, z, planeCoord, zeroPoint, Complex.mul_re, Complex.mul_im] at hre
      obtain ⟨j0, j1⟩ := zeroHeight_mem n j
      obtain ⟨k0, k1⟩ := zeroHeight_mem n k
      have hre' := congrArg Complex.re hm
      simp [c, z, planeCoord, zeroPoint, Complex.mul_re, Complex.mul_im] at hre'
      refine (Finset.mem_erase.1 hj).1 (zeroPoint_injective n ?_)
      have : zeroHeight n j = zeroHeight n k := by nlinarith [Real.pi_pos]
      simp [zeroPoint, this]
    · simp [c, Real.pi_ne_zero]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ k⟩)
      (by rw [hz, mul_zero, Complex.exp_zero, sub_self]), zero_smul]

open Classical in
/-- The quotient of `∂̄ f` by `f`, zero at the zeros. -/
def logDbar (f : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  if f q = 0 then 0 else dbar f q / f q

/-- If `∂̄ f` vanishes near the zeros of `f` the quotient is smooth. -/
theorem contDiff_logDbar {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ q, f q = 0 → ∀ᶠ x in 𝓝 q, dbar f x = 0) : ContDiff ℝ ∞ (logDbar f) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases hq : f q = 0
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [h q hq] with x hx
    simp only [logDbar, hx, zero_div, ite_self]
  · refine ((contDiff_dbar hf).contDiffAt.mul
      (((contDiffAt_inv ℝ hq).comp q hf.contDiffAt))).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuous.continuousAt.eventually_ne hq] with x hx
    exact (if_neg hx).trans (div_eq_mul_inv _ _)

/-- The product with the function is `∂̄ f`. -/
theorem logDbar_mul {f : ℝ × ℝ → ℂ} (h : ∀ q, f q = 0 → ∀ᶠ x in 𝓝 q, dbar f x = 0) (q : ℝ × ℝ) :
    logDbar f q * f q = dbar f q := by
  by_cases hq : f q = 0
  · simp [hq, (h q hq).self_of_nhds]
  · rw [logDbar, if_neg hq, div_mul_cancel₀ _ hq]

end FloerAnalysis.Orientation
