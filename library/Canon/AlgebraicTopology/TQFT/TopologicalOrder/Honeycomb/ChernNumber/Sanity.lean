import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.ChernNumber
import Mathlib.Analysis.SpecialFunctions.Exponential

open Complex

noncomputable section

section CorrelationLength

/-- For the spectrum `ε² = 3J²(q₁² + q₂²) + (6√3 κ)²` near a former Dirac point,
`ξ = |J| / (6|κ|)`, i.e. `√3|J| / |Δ|`; with `κ ~ h_x h_y h_z / J²` this is
`ξ ~ J³/(h_x h_y h_z)`. -/
theorem correlationLength_linearizedHoneycomb (J κ : ℝ) (hJ : J ≠ 0) (hκ : κ ≠ 0) :
    correlationLength (fun q : Fin 2 → ℂ =>
      ((3 * J ^ 2 : ℝ) : ℂ) * (q 0 ^ 2 + q 1 ^ 2) + (((6 * √3 * κ) ^ 2 : ℝ) : ℂ)) =
      ENNReal.ofReal (|J| / (6 * |κ|)) := by
  have hJ' : 0 < |J| := abs_pos.2 hJ
  have hκ' : 0 < |κ| := abs_pos.2 hκ
  set r : ℝ := 6 * |κ| / |J| with hr_def
  have hr : 0 < r := by positivity
  have hΔ : (6 * √3 * κ) ^ 2 = 108 * κ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hrJ' : r * |J| = 6 * |κ| := by rw [hr_def, div_mul_cancel₀ _ hJ'.ne']
  have hrJ : r ^ 2 * J ^ 2 = 36 * κ ^ 2 := by
    have h := congrArg (· ^ 2) hrJ'
    simp only [mul_pow, sq_abs] at h
    linarith
  have hrJc : (r : ℂ) ^ 2 * (J : ℂ) ^ 2 = 36 * (κ : ℂ) ^ 2 := by exact_mod_cast hrJ
  have key : (⨅ (q : Fin 2 → ℂ) (_ : ((3 * J ^ 2 : ℝ) : ℂ) * (q 0 ^ 2 + q 1 ^ 2) +
      (((6 * √3 * κ) ^ 2 : ℝ) : ℂ) = 0), ENNReal.ofReal √(∑ i, (q i).im ^ 2)) =
      ENNReal.ofReal r := by
    apply le_antisymm
    · refine (iInf₂_le ![(r : ℂ) * I, 0] ?_).trans (le_of_eq ?_)
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hΔ, mul_pow, I_sq]
        push_cast
        linear_combination (-3 : ℂ) * hrJc
      · simp [Fin.sum_univ_two, Real.sqrt_sq hr.le]
    · refine le_iInf₂ fun q hq => ENNReal.ofReal_le_ofReal ?_
      rw [hΔ] at hq
      have hre := congrArg Complex.re hq
      simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re] at hre
      rw [Fin.sum_univ_two, ← Real.sqrt_sq hr.le]
      apply Real.sqrt_le_sqrt
      have hJ2 : 0 < J ^ 2 := by positivity
      have h : J ^ 2 * r ^ 2 ≤ J ^ 2 * ((q 0).im ^ 2 + (q 1).im ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg J) (sq_nonneg (q 0).re),
          mul_nonneg (sq_nonneg J) (sq_nonneg (q 1).re)]
      exact le_of_mul_le_mul_left h hJ2
  simp only [correlationLength]
  rw [key, ← ENNReal.ofReal_inv_of_pos hr, hr_def, inv_div]

/-- Degenerate (gapless): with `Δ = 0` the spectrum has the real zero `q = 0`, and `ξ = ∞`. -/
theorem correlationLength_gapless (J : ℝ) :
    correlationLength (fun q : Fin 2 → ℂ => ((3 * J ^ 2 : ℝ) : ℂ) * (q 0 ^ 2 + q 1 ^ 2)) = ⊤ := by
  simp only [correlationLength, ENNReal.inv_eq_top]
  exact le_antisymm ((iInf₂_le 0 (by simp)).trans (by simp)) zero_le

/-- Degenerate (no complex zero): a dispersion without zeros has correlation length `0`. -/
theorem correlationLength_const_one : correlationLength (fun _ : Fin 2 → ℂ => (1 : ℂ)) = 0 := by
  simp [correlationLength]

end CorrelationLength

namespace HoneycombLattice

/-- Characterisation: the Bloch matrix `iÃ(θ)` with the field is Hermitian. -/
theorem fieldBlochMatrix_isHermitian (J : Fin 3 → ℝ) (κ : ℝ) (θ : ℝ × ℝ) :
    (fieldBlochMatrix J κ θ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [fieldBlochMatrix]
  left; apply Complex.ext <;> simp

lemma exp_two_pi_div_three_add : exp (((2 * Real.pi / 3 : ℝ) : ℂ) * I) +
    exp (((4 * Real.pi / 3 : ℝ) : ℂ) * I) + 1 = 0 := by
  have e1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have e2 : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  apply Complex.ext
  · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.zero_re]
    rw [e1, e2, Real.cos_pi_sub, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, Complex.zero_im]
    rw [e1, e2, Real.sin_pi_sub, Real.sin_add_pi]; ring

/-- Non-instance: the isotropic model without field (`J = (1, 1, 1)`, `κ = 0`) is gapless at the
Dirac point, so it lies in no `Bν`. -/
theorem not_mem_gappedPhaseB_isotropic_zero_field (ν : ℤ) :
    ((fun _ => (1 : ℝ)), (0 : ℝ)) ∉ gappedPhaseB ν := by
  rintro ⟨-, hgap, -⟩
  apply hgap (2 * Real.pi / 3, 4 * Real.pi / 3)
  simp only [fieldBlochMatrix, gapFunction, Matrix.det_fin_two_of, mul_zero, zero_mul,
    Complex.ofReal_zero, Complex.ofReal_one, one_mul]
  rw [exp_two_pi_div_three_add]; simp

/-- Non-instance (degenerate): with all couplings zero the spectrum closes at `θ = 0`. -/
theorem not_mem_gappedPhaseB_zero_coupling (κ : ℝ) (ν : ℤ) :
    ((0 : Fin 3 → ℝ), κ) ∉ gappedPhaseB ν := by
  rintro ⟨-, hgap, -⟩
  apply hgap (0, 0)
  simp [fieldBlochMatrix, gapFunction, Matrix.det_fin_two]

/-- Non-instance: the Abelian point `J = (3, 1, 1)` (`|J_x| > |J_y| + |J_z|`) is in no `Bν`,
whatever the field. -/
theorem not_mem_gappedPhaseB_abelian (κ : ℝ) (ν : ℤ) :
    ((![3, 1, 1] : Fin 3 → ℝ), κ) ∉ gappedPhaseB ν := by
  rintro ⟨hB, -, -⟩
  have h := hB 0
  norm_num [Fin.sum_univ_three, Matrix.cons_val_two] at h

/-- Characterisation (label convention): `Bν` is labelled by the Chern number of the
negative-energy projector `P̃ = (1 - sgn iÃ)/2`, so the complementary positive-energy projector
`(1 + sgn iÃ)/2` has Chern number `-ν`; from `Tr [∂₁P, ∂₂P] = 0`,
`spectralChernNumber (1 - Q) = -spectralChernNumber Q`. -/
theorem mem_gappedPhaseB_iff_complement (p : (Fin 3 → ℝ) × ℝ) (ν : ℤ) :
    p ∈ gappedPhaseB ν ↔
      (∀ α, 2 * |p.1 α| ≤ ∑ β, |p.1 β|) ∧ (∀ θ, (fieldBlochMatrix p.1 p.2 θ).det ≠ 0) ∧
      Matrix.spectralChernNumber (fun θ => (1 / 2 : ℂ) •
        (1 + cfc Real.sign (fieldBlochMatrix p.1 p.2 θ))) = -ν := by
  have key : ∀ Q : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.spectralChernNumber (fun θ => 1 - Q θ) = -Matrix.spectralChernNumber Q := by
    intro Q
    simp only [Matrix.spectralChernNumber]
    rw [← mul_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Matrix.sub_apply, deriv_const_sub]
    have hneg : ∀ f : Fin 2 → Fin 2 → ℂ, (Matrix.of fun i j => -f i j) = -Matrix.of f :=
      fun f => by ext; simp
    have alg : ∀ P A B : Matrix (Fin 2) (Fin 2) ℂ,
        ((1 - P) * (-A * -B - -B * -A)).trace = -(P * (A * B - B * A)).trace := by
      intro P A B
      rw [neg_mul_neg, neg_mul_neg, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
        Matrix.trace_sub (A * B), Matrix.trace_mul_comm A B, sub_self, zero_sub]
    simp only [hneg]
    exact alg _ _ _
  have hc : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      (1 / 2 : ℂ) • (1 + A) = 1 - (1 / 2 : ℂ) • (1 - A) := fun A => by
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
  simp only [hc]
  rw [key]
  simp only [gappedPhaseB, Set.mem_ofPred_eq, neg_inj]

end HoneycombLattice

section Flux

lemma exp_apply_of_eigen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (v : E) (c : ℂ) (h : T v = c • v) :
    NormedSpace.exp T v = Complex.exp c • v := by
  have hpow : ∀ k : ℕ, (T ^ k) v = c ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
  have h1 :=
    (ContinuousLinearMap.apply ℂ E v).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow, smul_smul] at h1
  rw [Complex.exp_eq_exp_ℂ]
  exact h1.unique (by simpa only [smul_eq_mul] using h2)

/-- The basis vector of `ℓ²(ℤ²)` at the site `p`. -/
abbrev siteVector (p : Fin 2 → ℤ) : lp (fun _ : Fin 2 → ℤ => ℂ) 2 := lp.single 2 p 1

open Classical in
lemma siteProjector_siteVector_of_mem {S : Set (Fin 2 → ℤ)} {p : Fin 2 → ℤ} (hp : p ∈ S) :
    lp.siteProjector S (siteVector p) = siteVector p := by
  ext i
  change S.indicator (fun j => siteVector p j) i = siteVector p i
  rw [Set.indicator_apply]
  by_cases hi : i = p
  · subst hi; simp [hp]
  · simp [hi]

open Classical in
lemma siteProjector_siteVector_of_not_mem {S : Set (Fin 2 → ℤ)} {p : Fin 2 → ℤ} (hp : p ∉ S) :
    lp.siteProjector S (siteVector p) = 0 := by
  ext i
  change S.indicator (fun j => siteVector p j) i = (0 : lp (fun _ : Fin 2 → ℤ => ℂ) 2) i
  rw [Set.indicator_apply]
  by_cases hi : i = p
  · subst hi; simp [hp]
  · simp [hi]

/-- The half-plane compression `Q^(x) = P Π^(x) P` for `P = 1` fixes the site `(0, -3)` on the
`y`-axis (the axis belongs to the right half-plane) and kills the site `(-1, 3)` of the upper
half-plane. -/
theorem lp.halfPlaneCompression_one_zero :
    lp.halfPlaneCompression (V := ℂ) 1 0 (siteVector ![0, -3]) = siteVector ![0, -3] ∧
      lp.halfPlaneCompression (V := ℂ) 1 0 (siteVector ![-1, 3]) = 0 := by
  simp only [lp.halfPlaneCompression, mul_one, one_mul]
  exact ⟨siteProjector_siteVector_of_mem (by simp), siteProjector_siteVector_of_not_mem (by simp)⟩

/-- `U^(x) = exp(2πi Q^(y))` for `P = 1/2` multiplies the site `(-5, 5)` of the upper-left
quadrant by `exp(2πi/4) = i`. -/
theorem lp.chernFluxUnitaryX_half :
    lp.chernFluxUnitaryX (V := ℂ) ((1 / 2 : ℂ) • 1) (siteVector ![-5, 5]) =
      I • siteVector ![-5, 5] := by
  have hP : lp.halfPlaneProjector (V := ℂ) 1 (siteVector ![-5, 5]) = siteVector ![-5, 5] :=
    siteProjector_siteVector_of_mem (by simp)
  have hT : ((2 * Real.pi * I) • lp.halfPlaneCompression (V := ℂ) ((1 / 2 : ℂ) • 1) 1)
      (siteVector ![-5, 5]) = ((Real.pi : ℂ) / 2 * I) • siteVector ![-5, 5] := by
    simp only [lp.halfPlaneCompression, smul_apply, mul_apply_eq_comp, one_apply_eq_self,
      map_smul, hP, smul_smul]
    congr 1; ring
  rw [lp.chernFluxUnitaryX, exp_apply_of_eigen _ _ _ hT, Complex.exp_mul_I,
    Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp

/-- `U^(y) = exp(-2πi Q^(x))` for `P = 1/2` multiplies the site `(5, -5)` of the lower-right
quadrant by `exp(-2πi/4) = -i`. -/
theorem lp.chernFluxUnitaryY_half :
    lp.chernFluxUnitaryY (V := ℂ) ((1 / 2 : ℂ) • 1) (siteVector ![5, -5]) =
      (-I) • siteVector ![5, -5] := by
  have hP : lp.halfPlaneProjector (V := ℂ) 0 (siteVector ![5, -5]) = siteVector ![5, -5] :=
    siteProjector_siteVector_of_mem (by simp)
  have hT : ((-(2 * Real.pi * I)) • lp.halfPlaneCompression (V := ℂ) ((1 / 2 : ℂ) • 1) 0)
      (siteVector ![5, -5]) = (-((Real.pi : ℂ) / 2) * I) • siteVector ![5, -5] := by
    simp only [lp.halfPlaneCompression, smul_apply, mul_apply_eq_comp, one_apply_eq_self,
      map_smul, hP, smul_smul]
    congr 1; ring
  rw [lp.chernFluxUnitaryY, exp_apply_of_eigen _ _ _ hT, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp

end Flux

namespace Kuperberg

/-- Toy `H`-maps on `B(s) = ℤ`: every `H`-map is `x ↦ x + 1`. -/
def shiftH (n : ℕ) :
    ∀ (s : Fin n → ℤˣ) (j : Fin n), s j ≠ s (finRotate n j) →
      (fun _ : Fin n → ℤˣ => ℤ) s ≃ (fun _ : Fin n → ℤˣ => ℤ) (signSwap s j) :=
  fun _ _ _ => Equiv.addRight 1

/-- Toy `H`-maps on `B(s) = ℤ`: negation across positions `0, 1`, `x ↦ x + 1` elsewhere. -/
def negShiftH :
    ∀ (s : Fin 3 → ℤˣ) (j : Fin 3), s j ≠ s (finRotate 3 j) →
      (fun _ : Fin 3 → ℤˣ => ℤ) s ≃ (fun _ : Fin 3 → ℤˣ => ℤ) (signSwap s j) :=
  fun _ j _ => if j = 0 then Equiv.neg ℤ else Equiv.addRight 1

/-- Carrying `+` once around `(+, -, -)` returns the sign string, through three `H`-maps, and the
holonomy `x ↦ x + 3` is not the identity. -/
theorem hMapHolonomy_shiftH :
    ∃ h, hMapHolonomy (B := fun _ => ℤ) (shiftH 3) ![1, -1, -1] h 0 = 3 :=
  ⟨by decide, by decide⟩

/-- The holonomy applies the `H`-maps in the order of the carry (positions `0, 1, 2`):
`5 ↦ -5 ↦ -4 ↦ -3`. -/
theorem hMapHolonomy_negShiftH :
    ∃ h, hMapHolonomy (B := fun _ => ℤ) negShiftH ![1, -1, -1] h 5 = -3 :=
  ⟨by decide, by decide⟩

/-- Degenerate: around a constant sign string no `H`-map is attached; the holonomy is trivial. -/
theorem hMapHolonomy_const :
    ∃ h, hMapHolonomy (B := fun _ => ℤ) (shiftH 2) ![1, 1] h 7 = 7 :=
  ⟨by decide, by decide⟩

end Kuperberg

end
