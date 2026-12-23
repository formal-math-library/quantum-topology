/-
A smooth field of unit vectors of the plane avoiding a periodic field of lines.
-/
import Canon.Lemmas.Tangle.FramingClass

/-!
# Unit vectors avoiding a field of lines

Along the real line let a line through the origin of the plane be given at every parameter,
locally as the kernel of a linear form with smooth coefficients which do not vanish together, and
suppose that the field of lines has period `T`.  Then there is a smooth angle `φ` such that the
unit vector `(cos φ, sin φ)` never lies on the line, and after one period this unit vector is
multiplied by a sign which does not depend on the parameter
(`Diagram.MarkedRealization.exists_contDiff_angle`).

The unit normals of the lines are determined up to sign, so their squares, as complex numbers,
form a smooth function with values in the unit circle; the angle is half of a smooth logarithm
of this function (`TangleB.Curve.exists_contDiff_log`).  The sign after one period is `1` when
the normals of the lines can be chosen with period `T`, and `-1` otherwise: this is the
difference between an annulus and a Möbius band around a closed curve on a surface.
-/

open scoped ContDiff Topology
open Set Complex

noncomputable section

namespace Diagram.MarkedRealization

/-- The square of a unit normal of a line `a P + b Q = 0` of the plane, as a complex number,
computed from any nonzero vector `(a, b)` of the line. -/
theorem sq_div_eq_of_mul_add_mul_eq_zero {P Q a b : ℝ} (hPQ : P ≠ 0 ∨ Q ≠ 0)
    (hab : a ^ 2 + b ^ 2 ≠ 0) (h : a * P + b * Q = 0) :
    ((P : ℂ) + Q * I) ^ 2 / ((P ^ 2 + Q ^ 2 : ℝ) : ℂ) =
      -((a : ℂ) + b * I) ^ 2 / ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
  have hN : P ^ 2 + Q ^ 2 ≠ 0 := by
    rcases hPQ with h0 | h0
    · have := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg Q]
    · have := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg P]
  have hN' : ((P ^ 2 + Q ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN
  have hab' : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hab
  rw [div_eq_div_iff hN' hab']
  apply Complex.ext
  · simp only [pow_two, mul_re, add_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, neg_re, neg_mul, sub_zero]
    linear_combination 2 * (a * P - b * Q) * h
  · simp only [pow_two, mul_re, add_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, neg_im, neg_mul]
    linear_combination 2 * (b * P + a * Q) * h

/-- A continuous real function on the line with values `1` and `-1` only is constant. -/
theorem eq_of_continuous_of_forall_eq_one_or {r : ℝ → ℝ} (hr : Continuous r)
    (h : ∀ s, r s = 1 ∨ r s = -1) (s s' : ℝ) : r s = r s' := by
  by_contra hne
  have key : ∀ a b : ℝ, r a = -1 → r b = 1 → False := by
    intro a b ha hb
    have hmem : (0 : ℝ) ∈ Icc (r a) (r b) := by
      rw [ha, hb]
      constructor <;> norm_num
    obtain ⟨c, hc⟩ := intermediate_value_univ a b hr hmem
    rcases h c with h1 | h1 <;> rw [hc] at h1 <;> norm_num at h1
  rcases h s with h1 | h1 <;> rcases h s' with h2 | h2
  · exact hne (h1.trans h2.symm)
  · exact key s' s h2 h1
  · exact key s s' h1 h2
  · exact hne (h1.trans h2.symm)

/-- **Unit vectors avoiding a periodic field of lines.**  Let `Bad s a b` say that the vector
`(a, b)` of the plane lies on the line given at the parameter `s`; suppose that near every
parameter the line is the kernel `a P + b Q = 0` of a linear form with smooth coefficients
`P`, `Q` without common zero, and that the lines have period `T`.  Then there are a smooth angle
`φ` and a sign `σ` such that `(cos φ, sin φ)` never lies on the line and is multiplied by `σ`
when the parameter increases by `T`. -/
theorem exists_contDiff_angle {Bad : ℝ → ℝ → ℝ → Prop} {T : ℝ}
    (hloc : ∀ s₁ : ℝ, ∃ U ∈ 𝓝 s₁, ∃ P Q : ℝ → ℝ, ContDiffOn ℝ ∞ P U ∧ ContDiffOn ℝ ∞ Q U ∧
      ∀ s ∈ U, (P s ≠ 0 ∨ Q s ≠ 0) ∧ ∀ a b, Bad s a b ↔ a * P s + b * Q s = 0)
    (hper : ∀ s a b, Bad (s + T) a b ↔ Bad s a b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s, Real.cos (φ (s + T)) = σ * Real.cos (φ s) ∧
        Real.sin (φ (s + T)) = σ * Real.sin (φ s)) ∧
      ∀ s, ¬ Bad s (Real.cos (φ s)) (Real.sin (φ s)) := by
  choose U hU P Q hP hQ hPQ using hloc
  have hmem : ∀ s, s ∈ U s := fun s => mem_of_mem_nhds (hU s)
  -- the square of the unit normal of the line
  set z : ℝ → ℂ := fun s =>
    ((P s s : ℂ) + Q s s * I) ^ 2 / ((P s s ^ 2 + Q s s ^ 2 : ℝ) : ℂ) with hz
  have hsum : ∀ {x y : ℝ}, x ≠ 0 ∨ y ≠ 0 → x ^ 2 + y ^ 2 ≠ 0 := by
    intro x y hxy
    rcases hxy with h0 | h0
    · have := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg y]
    · have := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg x]
  -- it is computed from any nonzero vector of the line
  have hK : ∀ s a b, a ^ 2 + b ^ 2 ≠ 0 → Bad s a b →
      z s = -((a : ℂ) + b * I) ^ 2 / ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
    intro s a b hab hbad
    exact sq_div_eq_of_mul_add_mul_eq_zero (hPQ s s (hmem s)).1 hab
      (((hPQ s s (hmem s)).2 a b).1 hbad)
  -- and from any local equation of the line
  have hzloc : ∀ s₁, ∀ s ∈ U s₁,
      z s = ((P s₁ s : ℂ) + Q s₁ s * I) ^ 2 / ((P s₁ s ^ 2 + Q s₁ s ^ 2 : ℝ) : ℂ) := by
    intro s₁ s hs
    have h0 := (hPQ s₁ s hs).1
    have hab : (-Q s₁ s) ^ 2 + (P s₁ s) ^ 2 ≠ 0 := by
      have := hsum h0
      intro h1
      apply this
      linarith
    have hbad : Bad s (-Q s₁ s) (P s₁ s) := ((hPQ s₁ s hs).2 _ _).2 (by ring)
    rw [hK s _ _ hab hbad]
    have h1 : ((-Q s₁ s) ^ 2 + (P s₁ s) ^ 2 : ℝ) = P s₁ s ^ 2 + Q s₁ s ^ 2 := by ring
    rw [h1]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hz0 : ∀ s, z s ≠ 0 := by
    intro s
    have h0 := (hPQ s s (hmem s)).1
    have hN : ((P s s ^ 2 + Q s s ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsum h0
    have hw : (P s s : ℂ) + Q s s * I ≠ 0 := by
      intro h1
      have hre := congrArg Complex.re h1
      have him := congrArg Complex.im h1
      simp at hre him
      rcases h0 with h0 | h0
      · exact h0 hre
      · exact h0 him
    exact div_ne_zero (pow_ne_zero 2 hw) hN
  have hznorm : ∀ s, ‖z s‖ = 1 := by
    intro s
    have h0 := hsum (hPQ s s (hmem s)).1
    have hpos : 0 < P s s ^ 2 + Q s s ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have h1 : ‖(P s s : ℂ) + Q s s * I‖ ^ 2 = P s s ^ 2 + Q s s ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    simp only [hz, norm_div, norm_pow, h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact div_self h0
  have hzsm : ContDiff ℝ ∞ z := by
    rw [contDiff_iff_contDiffAt]
    intro s₁
    have h1 : ContDiffOn ℝ ∞ (fun s => ((P s₁ s : ℂ) + Q s₁ s * I) ^ 2 /
        ((P s₁ s ^ 2 + Q s₁ s ^ 2 : ℝ) : ℂ)) (U s₁) := by
      have hPc : ContDiffOn ℝ ∞ (fun s => (P s₁ s : ℂ)) (U s₁) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (hP s₁)
      have hQc : ContDiffOn ℝ ∞ (fun s => (Q s₁ s : ℂ)) (U s₁) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (hQ s₁)
      have hNc : ContDiffOn ℝ ∞ (fun s => ((P s₁ s ^ 2 + Q s₁ s ^ 2 : ℝ) : ℂ)) (U s₁) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (((hP s₁).pow 2).add ((hQ s₁).pow 2))
      simp only [div_eq_mul_inv]
      refine ((hPc.add (hQc.mul contDiffOn_const)).pow 2).mul (hNc.inv fun s hs => ?_)
      exact_mod_cast hsum (hPQ s₁ s hs).1
    exact (h1.contDiffAt (hU s₁)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU s₁) (hzloc s₁))
  obtain ⟨L, hLsm, -, hL⟩ := TangleB.Curve.exists_contDiff_log hzsm hz0
  -- the logarithm is purely imaginary
  have hLre : ∀ s, (L s).re = 0 := by
    intro s
    have h1 : ‖z s‖ = ‖z 0‖ * ‖Complex.exp (L s)‖ := by rw [hL s, norm_mul]
    rw [hznorm, hznorm, one_mul, Complex.norm_exp] at h1
    exact Real.exp_eq_one_iff _ |>.1 h1.symm
  have hLim : ∀ s, L s = ((L s).im : ℂ) * I := by
    intro s
    apply Complex.ext <;> simp [hLre s]
  set θ₀ : ℝ := Complex.arg (z 0) with hθ₀
  have hθ : Complex.exp (θ₀ * I) = z 0 := by
    have := Complex.norm_mul_exp_arg_mul_I (z 0)
    rw [hznorm 0] at this
    simpa using this
  set φ : ℝ → ℝ := fun s => (θ₀ + (L s).im) / 2 with hφ
  have hφsm : ContDiff ℝ ∞ φ :=
    (contDiff_const.add (Complex.imCLM.contDiff.comp hLsm)).div_const 2
  -- the square of the unit vector of angle `φ` is the square of the unit normal
  have hsq : ∀ s, Complex.exp (2 * (φ s : ℂ) * I) = z s := by
    intro s
    have h1 : 2 * (φ s : ℂ) * I = θ₀ * I + ((L s).im : ℂ) * I := by
      simp only [hφ]
      push_cast
      ring
    rw [h1, Complex.exp_add, hθ, ← hLim s, ← hL s]
  have hunit : ∀ x : ℝ, ((Real.cos x : ℂ) + Real.sin x * I) ^ 2 = Complex.exp (2 * (x : ℂ) * I) := by
    intro x
    have h1 : (Real.cos x : ℂ) + Real.sin x * I = Complex.exp (x * I) := by
      rw [Complex.exp_mul_I]
      push_cast
      rfl
    rw [h1, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine ⟨φ, hφsm, ?_, fun s hbad => ?_⟩
  · -- the sign after one period
    have hzper : ∀ s, z (s + T) = z s := by
      intro s
      have h0 := (hPQ s s (hmem s)).1
      have hab : (-Q s s) ^ 2 + (P s s) ^ 2 ≠ 0 := by
        have := hsum h0
        intro h1
        apply this
        linarith
      have hbad : Bad s (-Q s s) (P s s) := ((hPQ s s (hmem s)).2 _ _).2 (by ring)
      rw [hK s _ _ hab hbad, hK (s + T) _ _ hab ((hper s _ _).2 hbad)]
    set r : ℝ → ℝ := fun s => Real.cos (φ (s + T) - φ s) with hr
    have hrc : Continuous r :=
      Real.continuous_cos.comp ((hφsm.continuous.comp (continuous_id.add continuous_const)).sub
        hφsm.continuous)
    have hrval : ∀ s, r s = 1 ∨ r s = -1 := by
      intro s
      have h1 : Complex.exp (2 * ((φ (s + T) - φ s : ℝ) : ℂ) * I) = 1 := by
        have h2 : 2 * ((φ (s + T) - φ s : ℝ) : ℂ) * I =
            2 * (φ (s + T) : ℂ) * I - 2 * (φ s : ℂ) * I := by
          push_cast
          ring
        rw [h2, Complex.exp_sub, hsq, hsq, hzper, div_self (hz0 s)]
      have h3 : Real.cos (2 * (φ (s + T) - φ s)) = 1 := by
        have h4 := congrArg Complex.re h1
        have h5 : 2 * ((φ (s + T) - φ s : ℝ) : ℂ) * I = ((2 * (φ (s + T) - φ s) : ℝ) : ℂ) * I := by
          push_cast
          ring
        rw [h5, Complex.exp_ofReal_mul_I_re, Complex.one_re] at h4
        exact h4
      rw [Real.cos_two_mul] at h3
      have h6 : (r s - 1) * (r s + 1) = 0 := by
        simp only [hr]
        nlinarith
      rcases mul_eq_zero.1 h6 with h7 | h7
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    refine ⟨r 0, hrval 0, fun s => ?_⟩
    have hrs : Real.cos (φ (s + T) - φ s) = r 0 :=
      eq_of_continuous_of_forall_eq_one_or hrc hrval s 0
    have hsin : Real.sin (φ (s + T) - φ s) = 0 := by
      have h1 := Real.sin_sq_add_cos_sq (φ (s + T) - φ s)
      rw [hrs] at h1
      rcases hrval 0 with h2 | h2 <;> rw [h2] at h1 <;> nlinarith
    have h1 : φ (s + T) = φ s + (φ (s + T) - φ s) := by ring
    constructor
    · rw [h1, Real.cos_add, hrs, hsin]
      ring
    · rw [h1, Real.sin_add, hrs, hsin]
      ring
  · -- the unit vector of angle `φ` is not on the line
    have hab : Real.cos (φ s) ^ 2 + Real.sin (φ s) ^ 2 ≠ 0 := by
      rw [Real.cos_sq_add_sin_sq]
      exact one_ne_zero
    have h1 := hK s _ _ hab hbad
    rw [Real.cos_sq_add_sin_sq, hunit, hsq] at h1
    simp only [Complex.ofReal_one, div_one] at h1
    have h2 : z s = 0 := by
      have : (2 : ℂ) * z s = 0 := by linear_combination h1
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    exact hz0 s h2

end Diagram.MarkedRealization
