import Canon.Lemmas.ComplementaryLemmas.Automorphic.UnitsDatum
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.NumberTheory.ModularForms.SlashActions

/-!
# The function on `GL₂(ℝ)` of a holomorphic function on the upper half plane

The group `GL₂(ℝ)` is taken as the group of units of the normed algebra of operators on the real
plane. For a holomorphic function `f` on the upper half plane and an integer `k`, the function
`g ↦ (f ∣[k] g)(i)` on it is smooth, and its derivatives along `t ↦ g exp tX` are computed.

## Main results

* `ComplementaryLemmas.planeToGL`: the isomorphism from the units of the algebra of operators to matrices.
* `ComplementaryLemmas.contMDiff_slash`: the function is smooth.
* `ComplementaryLemmas.exists_hasDerivAt_slash`: its derivative in the direction `X` at `g` is
  `η(X) A(g) + ((k - 1) tr X - k λ(X)) (f ∣[k] g)(i)`, where `X v = λ(X) v + η(X) e₁` for
  `v = (i, 1)`.
-/

open ComplexConjugate Manifold ContDiff ModularForm MatrixGroups UpperHalfPlane

noncomputable section

namespace ComplementaryLemmas

/-- The operators on the real plane, a normed algebra with group of units `GL₂(ℝ)`. -/
abbrev PlaneEnd : Type := (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)

/-- The entries of the matrix of an operator on the plane. -/
def entry (i j : Fin 2) : PlaneEnd →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single j 1))

/-- The entries of a product. -/
theorem entry_mul (A B : PlaneEnd) (i j : Fin 2) :
    entry i j (A * B) = entry i 0 A * entry 0 j B + entry i 1 A * entry 1 j B := by
  have h : B (Pi.single j 1) = entry 0 j B • Pi.single 0 1 + entry 1 j B • Pi.single 1 1 := by
    ext k
    fin_cases k <;> simp [entry]
  change A (B (Pi.single j 1)) i = _
  rw [h, map_add, map_smul, map_smul]
  simp [entry, mul_comm]

/-- The isomorphism from the invertible operators on the plane to their matrices. -/
def planeToGL : PlaneEndˣ ≃* GL (Fin 2) ℝ :=
  Units.mapEquiv ((Module.End.toContinuousLinearMap (Fin 2 → ℝ)).symm.trans
    LinearMap.toMatrixAlgEquiv').toMulEquiv

/-- The entries of the matrix. -/
theorem planeToGL_apply (g : PlaneEndˣ) (i j : Fin 2) : planeToGL g i j = entry i j g := rfl

/-- The determinant of the matrix. -/
theorem det_planeToGL (g : PlaneEndˣ) : (planeToGL g).det.val =
    entry 0 0 g * entry 1 1 g - entry 0 1 g * entry 1 0 g :=
  Matrix.det_fin_two _

/-- The number `num(g)/denom(g)` of an invertible matrix at `i` is not real. -/
theorem im_num_div_denom_ne_zero (g : GL (Fin 2) ℝ) :
    (num g Complex.I / denom g Complex.I).im ≠ 0 := by
  rw [moebius_im]
  exact div_ne_zero (mul_ne_zero g.det.ne_zero (by simp)) (normSq_denom_ne_zero _ (by simp))

/-- The extension of a function on the upper half plane to the lower one by `z ↦ conj f(conj z)`. -/
def halfPlaneExtend (f : ℍ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then f (ofComplex z) else conj (f (ofComplex (conj z)))

/-- The extension of a holomorphic function is holomorphic off the real line. -/
theorem differentiableAt_halfPlaneExtend {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {z : ℂ}
    (hz : z.im ≠ 0) : DifferentiableAt ℂ (halfPlaneExtend f) z := by
  have h : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ (f ∘ ofComplex) w := fun w hw =>
    (UpperHalfPlane.mdifferentiable_iff.1 hf).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw)
  rcases hz.lt_or_gt with h' | h'
  · have h1 := (h (conj z) (by simpa using h')).conj_conj
    rw [Complex.conj_conj] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h'] with w hw
    simp [halfPlaneExtend, not_lt_of_gt hw]
  · refine (h z h').congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h'] with w hw
    exact if_pos hw

/-- The value at `i` of `f ∣[k] g` in terms of the extension of `f`. -/
theorem slash_I_eq (f : ℍ → ℂ) (k : ℤ) (g : GL (Fin 2) ℝ) : (f ∣[k] g) I =
    halfPlaneExtend f (num g Complex.I / denom g Complex.I) * |g.det.val| ^ (k - 1) *
      denom g Complex.I ^ (-k) := by
  rw [slash_apply, coe_I]
  congr 2
  have him := moebius_im g Complex.I
  have hn := normSq_denom_pos g (z := Complex.I) (by simp)
  rcases g.det.ne_zero.lt_or_gt with h | h
  · have h1 : ((g • I : ℍ) : ℂ) = conj (num g Complex.I / denom g Complex.I) := by
      rw [coe_smul, σ, if_neg h.not_gt]
      rfl
    have h2 : ¬ 0 < (num g Complex.I / denom g Complex.I).im := by
      rw [him, not_lt]
      exact div_nonpos_of_nonpos_of_nonneg (by simpa using h.le) hn.le
    rw [halfPlaneExtend, if_neg h2, ← h1, ofComplex_apply, σ, if_neg h.not_gt]
    rfl
  · have h1 : ((g • I : ℍ) : ℂ) = num g Complex.I / denom g Complex.I := coe_smul_of_det_pos h _
    have h2 : 0 < ((g • I : ℍ) : ℂ).im := (g • I).im_pos
    rw [halfPlaneExtend, ← h1, if_pos h2, ofComplex_apply, σ, if_pos h]
    rfl

/-- The number `λ` with `X v = λ v + η e₁`, for `v = (i, 1)`. -/
def bottomForm (X : PlaneEnd) : ℂ := entry 1 0 X * Complex.I + entry 1 1 X

/-- The number `η` with `X v = λ v + η e₁`, for `v = (i, 1)`: the value on `X` of the holomorphic
differential of the upper half plane at `i`. -/
def dzForm (X : PlaneEnd) : ℂ :=
  entry 0 1 X + entry 1 0 X + (entry 0 0 X - entry 1 1 X) * Complex.I

/-- The line `t ↦ g exp tX` starts at `g`. -/
theorem mul_unitsExp_zero (g : PlaneEndˣ) (X : PlaneEnd) : g * unitsExp ((0 : ℝ) • X) = g :=
  Units.ext <| by rw [Units.val_mul, coe_unitsExp, zero_smul, NormedSpace.exp_zero, mul_one]

/-- The derivative of an entry along `t ↦ g exp tX`. -/
theorem hasDerivAt_entry (g : PlaneEndˣ) (X : PlaneEnd) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => entry i j (g * unitsExp (t • X) : PlaneEndˣ))
      (entry i 0 g * entry 0 j X + entry i 1 g * entry 1 j X) 0 := by
  have h := (entry i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_unitsExp X).const_mul (g : PlaneEnd))
  rwa [entry_mul] at h

/-- The derivative at `0` of `G(m/n) d^(k-1) n^(-k)` for curves `m`, `n`, `d` with velocities
`λ m + η a`, `λ n + η c` and `τ d`. -/
theorem hasDerivAt_weight {G : ℂ → ℂ} {G' M N D : ℂ} {m n d : ℝ → ℂ} {l e a c τ : ℂ} (k : ℤ)
    (hm : HasDerivAt m (l * M + e * a) 0) (hn : HasDerivAt n (l * N + e * c) 0)
    (hd : HasDerivAt d (τ * D) 0) (hM : m 0 = M) (hN : n 0 = N) (hD : d 0 = D) (hN0 : N ≠ 0)
    (hD0 : D ≠ 0) (hG : HasDerivAt G G' (M / N)) :
    HasDerivAt (fun t => G (m t / n t) * d t ^ (k - 1) * n t ^ (-k))
      (e * (G' * ((a * N - c * M) / N ^ 2) * D ^ (k - 1) * N ^ (-k) -
        k * (c / N) * (G (M / N) * D ^ (k - 1) * N ^ (-k))) +
        ((k - 1) * τ - k * l) * (G (M / N) * D ^ (k - 1) * N ^ (-k))) 0 := by
  subst hM hN hD
  have h1 := hG.scomp_of_eq (0 : ℝ) (hm.div hn hN0) rfl
  have h2 := (hasDerivAt_zpow (k - 1) (d 0) (Or.inl hD0)).scomp_of_eq (0 : ℝ) hd rfl
  have h3 := (hasDerivAt_zpow (-k) (n 0) (Or.inl hN0)).scomp_of_eq (0 : ℝ) hn rfl
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  simp only [smul_eq_mul, Pi.mul_apply, Function.comp_apply, Pi.div_apply, zpow_sub_one₀ hD0,
    zpow_sub_one₀ hN0, Int.cast_sub, Int.cast_neg, Int.cast_one]
  field_simp
  ring

/-- The velocity of the numerator at `i` along `t ↦ g exp tX`. -/
theorem hasDerivAt_num (g : PlaneEndˣ) (X : PlaneEnd) :
    HasDerivAt (fun t : ℝ => num (planeToGL (g * unitsExp (t • X))) Complex.I)
      (bottomForm X * num (planeToGL g) Complex.I + dzForm X * entry 0 0 g) 0 := by
  refine (((hasDerivAt_entry g X 0 0).ofReal_comp.mul_const Complex.I).add
    (hasDerivAt_entry g X 0 1).ofReal_comp).congr_deriv ?_
  simp only [num, planeToGL_apply, bottomForm, dzForm, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (-(entry 1 0 X * entry 0 0 g) : ℂ) * Complex.I_sq

/-- The velocity of the denominator at `i` along `t ↦ g exp tX`. -/
theorem hasDerivAt_denom (g : PlaneEndˣ) (X : PlaneEnd) :
    HasDerivAt (fun t : ℝ => denom (planeToGL (g * unitsExp (t • X))) Complex.I)
      (bottomForm X * denom (planeToGL g) Complex.I + dzForm X * entry 1 0 g) 0 := by
  refine (((hasDerivAt_entry g X 1 0).ofReal_comp.mul_const Complex.I).add
    (hasDerivAt_entry g X 1 1).ofReal_comp).congr_deriv ?_
  simp only [denom, planeToGL_apply, bottomForm, dzForm, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (-(entry 1 0 X * entry 1 0 g) : ℂ) * Complex.I_sq

/-- The logarithmic derivative of the determinant along `t ↦ g exp tX` is the trace. -/
theorem hasDerivAt_abs_det (g : PlaneEndˣ) (X : PlaneEnd) :
    HasDerivAt (fun t : ℝ => ((|(planeToGL (g * unitsExp (t • X))).det.val| : ℝ) : ℂ))
      ((entry 0 0 X + entry 1 1 X) * (|(planeToGL g).det.val| : ℝ)) 0 := by
  have h0 : g * unitsExp ((0 : ℝ) • X) = g := mul_unitsExp_zero g X
  have h := ((hasDerivAt_entry g X 0 0).mul (hasDerivAt_entry g X 1 1)).sub
    ((hasDerivAt_entry g X 0 1).mul (hasDerivAt_entry g X 1 0))
  have h1 : HasDerivAt (fun t : ℝ => (planeToGL (g * unitsExp (t • X))).det.val)
      ((entry 0 0 X + entry 1 1 X) * (planeToGL g).det.val) 0 := by
    simp only [det_planeToGL]
    refine h.congr_deriv ?_
    rw [h0]
    ring
  refine ((hasDerivAt_abs (planeToGL g).det.ne_zero).scomp_of_eq (0 : ℝ) h1
    (by rw [h0])).ofReal_comp.congr_deriv ?_
  rw [smul_eq_mul, mul_assoc, self_mul_sign]
  push_cast
  rfl

/-- The derivatives of `g ↦ (f ∣[k] g)(i)` along `t ↦ g exp tX`: up to the multiples of the
function itself, they are the values at `X` of one form. -/
theorem exists_hasDerivAt_slash {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (k : ℤ)
    (g : PlaneEndˣ) : ∃ A : ℂ, ∀ X : PlaneEnd,
      HasDerivAt (fun t : ℝ => (f ∣[k] planeToGL (g * unitsExp (t • X))) I)
        (dzForm X * A + ((k - 1) * (entry 0 0 X + entry 1 1 X) - k * bottomForm X) *
          (f ∣[k] planeToGL g) I) 0 := by
  have h0 : ∀ X : PlaneEnd, g * unitsExp ((0 : ℝ) • X) = g := mul_unitsExp_zero g
  simp only [slash_I_eq]
  exact ⟨_, fun X => hasDerivAt_weight k (hasDerivAt_num g X) (hasDerivAt_denom g X)
    (hasDerivAt_abs_det g X) (by rw [h0]) (by rw [h0]) (by rw [h0])
    (denom_ne_zero_of_im _ (by simp)) (by simpa using (planeToGL g).det.ne_zero)
    (differentiableAt_halfPlaneExtend hf (im_num_div_denom_ne_zero _)).hasDerivAt⟩

/-- The extension of a holomorphic function is smooth off the real line. -/
theorem contDiffAt_halfPlaneExtend {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {z : ℂ}
    (hz : z.im ≠ 0) : ContDiffAt ℝ ∞ (halfPlaneExtend f) z := by
  have ho : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have h : DifferentiableOn ℂ (halfPlaneExtend f) {w : ℂ | w.im ≠ 0} := fun w hw =>
    (differentiableAt_halfPlaneExtend hf hw).differentiableWithinAt
  exact ((h.contDiffOn ho).contDiffAt (ho.mem_nhds hz)).restrict_scalars ℝ

/-- The function `g ↦ (f ∣[k] g)(i)` of a holomorphic function is smooth. -/
theorem contMDiff_slash {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (k : ℤ) :
    ContMDiff 𝓘(ℝ, PlaneEnd) 𝓘(ℝ, ℂ) ∞ fun g : PlaneEndˣ => (f ∣[k] planeToGL g) I := by
  have he : ∀ i j, ContDiff ℝ ∞ fun A : PlaneEnd => (entry i j A : ℂ) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (entry i j).contDiff
  have hp : ∀ (l : ℤ) {z : ℂ}, z ≠ 0 → ContDiffAt ℝ ∞ (fun w : ℂ => w ^ l) z := fun l z hz =>
    ((analyticAt_id (𝕜 := ℂ)).zpow (n := l) hz).contDiffAt.restrict_scalars ℝ
  intro g
  have hm : ContDiffAt ℝ ∞ (fun A : PlaneEnd => (entry 0 0 A : ℂ) * Complex.I + entry 0 1 A) g :=
    (((he 0 0).mul contDiff_const).add (he 0 1)).contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun A : PlaneEnd => (entry 1 0 A : ℂ) * Complex.I + entry 1 1 A) g :=
    (((he 1 0).mul contDiff_const).add (he 1 1)).contDiffAt
  have hn0 : (entry 1 0 (g : PlaneEnd) : ℂ) * Complex.I + entry 1 1 (g : PlaneEnd) ≠ 0 :=
    denom_ne_zero_of_im (planeToGL g) (by simp)
  have hd0 : entry 0 0 (g : PlaneEnd) * entry 1 1 (g : PlaneEnd) -
      entry 0 1 (g : PlaneEnd) * entry 1 0 (g : PlaneEnd) ≠ 0 := by
    exact det_planeToGL g ▸ (planeToGL g).det.ne_zero
  have hd : ContDiffAt ℝ ∞ (fun A : PlaneEnd =>
      ((|entry 0 0 A * entry 1 1 A - entry 0 1 A * entry 1 0 A| : ℝ) : ℂ)) g :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (g : PlaneEnd)
      (((((entry 0 0).contDiff.mul (entry 1 1).contDiff).sub
        ((entry 0 1).contDiff.mul (entry 1 0).contDiff)).contDiffAt).abs hd0)
  have hq := hm.mul (hn.inv hn0)
  have h := (((contDiffAt_halfPlaneExtend hf (im_num_div_denom_ne_zero (planeToGL g))).comp
    (g : PlaneEnd) hq).mul ((hp (k - 1) (by simpa using hd0)).comp
      (g : PlaneEnd) hd)).mul ((hp (-k) hn0).comp (g : PlaneEnd) hn)
  have h' := h.contMDiffAt.comp g (Units.contMDiff_val g)
  refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  refine (slash_I_eq f k (planeToGL u)).trans ?_
  rw [det_planeToGL, div_eq_mul_inv]
  rfl

end ComplementaryLemmas
