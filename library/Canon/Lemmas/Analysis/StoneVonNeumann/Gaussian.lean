import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Gaussian average of a Weyl system

Let `V` be a finite-dimensional real inner product space with an orthogonal complex structure
`J`. A Weyl system for the symplectic form `ω(u, v) = ⟪J u, v⟫` is a strongly continuous family
of isometries `W u` of a complex Hilbert space with
`W u (W v x) = exp (-i ω(u, v) / 2) • W (u + v) x`. Following von Neumann, its average
`P = ∫ exp (-|v|² / 4) W v` against a Gaussian satisfies `P (W u) P = c exp (-|u|² / 4) P`
with `c > 0`, and no nonzero vector is killed by all `P (W u)`.

## Main results

* `WeylSystem.gaussianAverage`: the operator `P`.
* `WeylSystem.gaussianAverage_mul_mul`: `P (W u) P = c exp (-|u|² / 4) P`.
* `WeylSystem.eq_zero_of_forall_gaussianAverage`: the non-degeneracy.
-/

open MeasureTheory Complex Real
open scoped InnerProductSpace FourierTransform

noncomputable section

namespace WeylSystem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {J : V →ₗᵢ[ℝ] V}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The phase `exp (-i ω(u, v) / 2)` of the product of two Weyl operators, `ω(u, v) = ⟪J u, v⟫`. -/
def phase (J : V →ₗᵢ[ℝ] V) (u v : V) : ℂ := cexp (-(I * (⟪J u, v⟫_ℝ : ℂ)) / 2)

/-- The Gaussian weight `exp (-|v|² / 4)`. -/
def weight (v : V) : ℂ := cexp (-(1 / 4 : ℂ) * (‖v‖ : ℂ) ^ 2)

/-- A Weyl system: strongly continuous isometries with the Weyl relation. -/
structure IsWeylSystem (J : V →ₗᵢ[ℝ] V) (W : V → H →L[ℂ] H) : Prop where
  /-- The Weyl relation. -/
  mul : ∀ u v x, W u (W v x) = phase J u v • W (u + v) x
  /-- Every operator is isometric. -/
  norm_map : ∀ u x, ‖W u x‖ = ‖x‖
  /-- Strong continuity. -/
  cont : ∀ x, Continuous fun u => W u x

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The phase has modulus one. -/
theorem norm_phase (u v : V) : ‖phase J u v‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- An orthogonal complex structure is skew for the inner product. -/
theorem inner_complexStructure_left (hJ : ∀ v, J (J v) = -v) (u v : V) : ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ := by
  rw [← J.inner_map_map u (J v), hJ, inner_neg_right, neg_neg]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The symplectic form vanishes on the diagonal. -/
theorem inner_complexStructure_self (hJ : ∀ v, J (J v) = -v) (u : V) : ⟪J u, u⟫_ℝ = 0 := by
  have h := inner_complexStructure_left hJ u u
  rw [real_inner_comm (J u) u] at h
  linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Gaussian weight is continuous. -/
theorem continuous_weight : Continuous (weight : V → ℂ) := by
  unfold weight
  fun_prop

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Gaussian weight is even. -/
theorem weight_neg (v : V) : weight (-v) = weight v := by simp [weight]

/-- The Gaussian weight is integrable. -/
theorem integrable_weight : Integrable (weight : V → ℂ) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (1 / 4 : ℂ))
    (by norm_num) 0 0
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp [weight]

variable {W : V → H →L[ℂ] H}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace H] in
/-- The operator at `0` is the identity. -/
theorem IsWeylSystem.apply_zero (hW : IsWeylSystem J W) (x : H) : W 0 x = x := by
  have h : W 0 (W 0 x - x) = 0 := by
    rw [map_sub, hW.mul]
    simp [phase]
  have h' := hW.norm_map 0 (W 0 x - x)
  rw [h, norm_zero] at h'
  exact sub_eq_zero.1 (norm_eq_zero.1 h'.symm)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace H] in
/-- The operators at `u` and `-u` are inverse. -/
theorem IsWeylSystem.apply_neg (hW : IsWeylSystem J W) (hJ : ∀ v, J (J v) = -v) (u : V) (x : H) :
    W u (W (-u) x) = x := by
  rw [hW.mul, add_neg_cancel, hW.apply_zero, phase, inner_neg_right, inner_complexStructure_self hJ]
  simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace H] in
/-- The adjoint of the operator at `u` is the operator at `-u`. -/
theorem IsWeylSystem.inner_map (hW : IsWeylSystem J W) (hJ : ∀ v, J (J v) = -v) (u : V)
    (x y : H) : ⟪W u x, y⟫_ℂ = ⟪x, W (-u) y⟫_ℂ := by
  let L : H →ₗᵢ[ℂ] H := { (W u).toLinearMap with norm_map' := hW.norm_map u }
  calc ⟪W u x, y⟫_ℂ = ⟪L x, L (W (-u) y)⟫_ℂ := by
        congr 1
        exact (hW.apply_neg hJ u y).symm
    _ = _ := L.inner_map_map _ _

omit [CompleteSpace H] in
/-- The integrand of the Gaussian average is integrable. -/
theorem IsWeylSystem.integrable (hW : IsWeylSystem J W) (x : H) :
    Integrable fun v => weight v • W v x := by
  refine (integrable_weight.norm.mul_const ‖x‖).mono'
    (continuous_weight.smul (hW.cont x)).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  simp [norm_smul, hW.norm_map]

/-- The Gaussian average `x ↦ ∫ exp (-|v|² / 4) • W v x`. -/
def gaussianAverage (hW : IsWeylSystem J W) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ v, weight v • W v x
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact integral_add (hW.integrable x) (hW.integrable y)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply, smul_comm _ c]
        exact integral_smul c _ }
    (∫ v : V, ‖(weight v : ℂ)‖) (fun x => by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      rw [← integral_mul_const]
      simp [norm_smul, hW.norm_map])

omit [CompleteSpace H] in
/-- The value of the Gaussian average. -/
theorem gaussianAverage_apply (hW : IsWeylSystem J W) (x : H) :
    gaussianAverage hW x = ∫ v, weight v • W v x := rfl

/-- The Gaussian average is symmetric. -/
theorem inner_gaussianAverage (hW : IsWeylSystem J W) (hJ : ∀ v, J (J v) = -v) (x y : H) :
    ⟪gaussianAverage hW x, y⟫_ℂ = ⟪x, gaussianAverage hW y⟫_ℂ := by
  have hreal : ∀ v : V, (starRingEnd ℂ) (weight v) = weight v := fun v => by
    rw [weight, ← Complex.exp_conj]
    simp [map_ofNat]
  rw [← inner_conj_symm, gaussianAverage_apply, gaussianAverage_apply,
    ← innerSL_apply_apply ℂ y, ← innerSL_apply_apply ℂ x,
    ← ContinuousLinearMap.integral_comp_comm _ (hW.integrable x),
    ← ContinuousLinearMap.integral_comp_comm _ (hW.integrable y), ← integral_conj]
  simp only [innerSL_apply_apply]
  rw [← integral_neg_eq_self (fun v => ⟪x, weight v • W v y⟫_ℂ) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [inner_smul_right, map_mul, inner_conj_symm, hreal, weight_neg, hW.inner_map hJ]

/-- A Gaussian integral with a real and an imaginary linear term. -/
theorem integral_weight_mul (a b : V) :
    ∫ v : V, cexp (-(1 / 2 : ℂ) * (‖v‖ : ℂ) ^ 2 + (⟪v, a⟫_ℝ : ℂ) / 2 + I * (⟪v, b⟫_ℝ : ℂ) / 2) =
      (2 * π : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ) *
        cexp (((‖a‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2 + 2 * I * (⟪a, b⟫_ℝ : ℂ)) / 8) := by
  rw [← integral_add_right_eq_self
    (fun v : V => cexp (-(1 / 2 : ℂ) * (‖v‖ : ℂ) ^ 2 + (⟪v, a⟫_ℝ : ℂ) / 2 +
      I * (⟪v, b⟫_ℝ : ℂ) / 2)) ((2⁻¹ : ℝ) • a)]
  have h : ∀ v : V,
      cexp (-(1 / 2 : ℂ) * (‖v + (2⁻¹ : ℝ) • a‖ : ℂ) ^ 2 + (⟪v + (2⁻¹ : ℝ) • a, a⟫_ℝ : ℂ) / 2 +
          I * (⟪v + (2⁻¹ : ℝ) • a, b⟫_ℝ : ℂ) / 2) =
        cexp (((‖a‖ : ℂ) ^ 2 + 2 * I * (⟪a, b⟫_ℝ : ℂ)) / 8) *
          cexp (-(1 / 2 : ℂ) * (‖v‖ : ℂ) ^ 2 + (I / 2) * (⟪b, v⟫_ℝ : ℂ)) := by
    intro v
    rw [← Complex.exp_add]
    congr 1
    have e1 : (‖v + (2⁻¹ : ℝ) • a‖ : ℂ) ^ 2 =
        ((‖v‖ ^ 2 + ⟪v, a⟫_ℝ + ‖a‖ ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      congr 1
      ring
    rw [e1, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm b v]
    push_cast
    ring
  simp_rw [h]
  rw [integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num) (I / 2) b]
  rw [mul_comm, mul_assoc, ← Complex.exp_add]
  congr 1
  · congr 1
    ring
  · congr 1
    rw [div_pow, I_sq]
    ring

/-- The scalar `c = (2 π)^(dim V / 2)` in `P (W u) P = c exp (-|u|² / 4) P`. -/
def constant (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ℂ :=
  (2 * π : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The scalar `c` is not zero. -/
theorem constant_ne_zero : constant V ≠ 0 := by
  rw [constant, Complex.cpow_ne_zero_iff]
  left
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)

/-- The inner Gaussian integral of `P (W u) P`, after the change of variable `s = v + u + w`. -/
theorem integral_kernel (hJ : ∀ v, J (J v) = -v) (u s : V) :
    ∫ v : V, weight v * weight (s - u - v) * phase J v u * phase J (v + u) (s - u - v) =
      constant V * weight u * weight s := by
  have h : ∀ v : V, weight v * weight (s - u - v) * phase J v u * phase J (v + u) (s - u - v) =
      cexp (-((‖s - u‖ : ℂ) ^ 2) / 4 - I * (⟪J u, s⟫_ℝ : ℂ) / 2) *
        cexp (-(1 / 2 : ℂ) * (‖v‖ : ℂ) ^ 2 + (⟪v, s - u⟫_ℝ : ℂ) / 2 +
          I * (⟪v, J (s + u)⟫_ℝ : ℂ) / 2) := by
    intro v
    simp only [weight, phase, ← Complex.exp_add]
    congr 1
    have e1 : (‖s - u - v‖ : ℂ) ^ 2 =
        ((‖s - u‖ ^ 2 - 2 * ⟪v, s - u⟫_ℝ + ‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, norm_sub_sq_real, real_inner_comm v]
    have e2 : ⟪J v, u⟫_ℝ + ⟪J (v + u), s - u - v⟫_ℝ = -⟪v, J (s + u)⟫_ℝ + ⟪J u, s⟫_ℝ := by
      simp only [map_add, inner_add_left, inner_sub_right, inner_add_right]
      rw [inner_complexStructure_self hJ u, inner_complexStructure_self hJ v, inner_complexStructure_left hJ v u, inner_complexStructure_left hJ v s,
        real_inner_comm v (J u)]
      rw [real_inner_comm (J u) v]
      ring
    rw [e1]
    have e2' := congrArg (fun r : ℝ => (r : ℂ)) e2
    push_cast at e2' ⊢
    linear_combination (-I / 2) * e2'
  simp_rw [h]
  rw [integral_const_mul, integral_weight_mul, constant, weight, weight, mul_left_comm,
    mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
  congr 2
  have n1 : ‖s - u‖ ^ 2 = ‖s‖ ^ 2 - 2 * ⟪s, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real s u
  have n2 : ‖J (s + u)‖ ^ 2 = ‖s‖ ^ 2 + 2 * ⟪s, u⟫_ℝ + ‖u‖ ^ 2 := by
    rw [J.norm_map, norm_add_sq_real]
  have n3 : ⟪s - u, J (s + u)⟫_ℝ = 2 * ⟪J u, s⟫_ℝ := by
    have h1 : ⟪u, J s⟫_ℝ = -⟪J u, s⟫_ℝ := by rw [inner_complexStructure_left hJ, neg_neg]
    simp only [map_add, inner_sub_left, inner_add_right]
    rw [h1, real_inner_comm (J u) s, real_inner_comm (J s) s, inner_complexStructure_self hJ,
      real_inner_comm (J u) u, inner_complexStructure_self hJ]
    ring
  have n1' := congrArg (fun r : ℝ => (r : ℂ)) n1
  have n2' := congrArg (fun r : ℝ => (r : ℂ)) n2
  have n3' := congrArg (fun r : ℝ => (r : ℂ)) n3
  push_cast at n1' n2' n3'
  linear_combination (-(1 : ℂ) / 8) * n1' + (-(1 : ℂ) / 8) * n2' + (I / 4) * n3'

/-- `P (W u) P = c exp (-|u|² / 4) P`. -/
theorem gaussianAverage_mul_mul (hW : IsWeylSystem J W) (hJ : ∀ v, J (J v) = -v) (u : V)
    (x : H) :
    gaussianAverage hW (W u (gaussianAverage hW x)) =
      (constant V * weight u) • gaussianAverage hW x := by
  let K : V → V → ℂ := fun v s =>
    weight v * weight (s - u - v) * phase J v u * phase J (v + u) (s - u - v)
  have hstep : ∀ v : V, weight v • W v (W u (gaussianAverage hW x)) =
      ∫ s, K v s • W s x := by
    intro v
    rw [gaussianAverage_apply, ← ContinuousLinearMap.integral_comp_comm _ (hW.integrable x),
      ← ContinuousLinearMap.integral_comp_comm _ ((W u).integrable_comp (hW.integrable x)),
      ← integral_smul, ← integral_sub_right_eq_self _ (v + u)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [map_smul, hW.mul, smul_smul, K]
    rw [show v + (u + (s - (v + u))) = s by abel, show s - (v + u) = s - u - v by abel]
    congr 1
    have hp : phase J v (u + (s - u - v)) * phase J u (s - u - v) =
        phase J v u * phase J (v + u) (s - u - v) := by
      simp only [phase, ← Complex.exp_add, map_add, inner_add_left, inner_add_right]
      push_cast
      ring_nf
    linear_combination (weight v * weight (s - u - v)) * hp
  have hint : Integrable (Function.uncurry fun v s => K v s • W s x)
      ((volume : Measure V).prod volume) := by
    have hb : Integrable (fun p : V × V => ‖weight p.1‖ * ‖weight (p.2 - u - p.1)‖ * ‖x‖)
        ((volume : Measure V).prod volume) := by
      refine Integrable.mul_const ?_ ‖x‖
      refine (integrable_prod_iff ((by
        have := continuous_weight (V := V)
        fun_prop : Continuous fun p : V × V =>
          ‖weight p.1‖ * ‖weight (p.2 - u - p.1)‖).aestronglyMeasurable)).2 ⟨?_, ?_⟩
      · refine Filter.Eventually.of_forall fun v => ?_
        dsimp only
        refine Integrable.const_mul ?_ _
        simpa [sub_sub] using (integrable_weight (V := V)).norm.comp_sub_right (u + v)
      · simp only [norm_mul, norm_norm, integral_const_mul]
        refine (integrable_weight.norm.mul_const (∫ y : V, ‖weight y‖)).congr
          (Filter.Eventually.of_forall fun v => ?_)
        simp only [sub_sub, integral_sub_right_eq_self (fun y : V => ‖weight y‖) (u + v)]
    refine hb.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hc : Continuous fun p : V × V => K p.1 p.2 • W p.2 x := by
        have h1 := continuous_weight (V := V)
        have h2 : Continuous fun p : V × V => W p.2 x := (hW.cont x).comp continuous_snd
        simp only [K, phase]
        refine Continuous.smul ?_ h2
        fun_prop
      exact hc.aestronglyMeasurable
    · simp [K, norm_smul, hW.norm_map, norm_phase, Function.uncurry]
  conv_lhs => rw [gaussianAverage_apply]
  simp_rw [hstep]
  rw [integral_integral_swap hint]
  simp_rw [integral_smul_const, K, integral_kernel hJ, mul_smul]
  rw [integral_smul, integral_smul]
  rfl

/-- A vector killed by every `P (W u)` is zero: the Fourier transform of
`v ↦ exp (-|v|² / 4) • W v x` would vanish. -/
theorem eq_zero_of_forall_gaussianAverage (hW : IsWeylSystem J W) (hJ : ∀ v, J (J v) = -v)
    {x : H} (h : ∀ u, gaussianAverage hW (W u x) = 0) : x = 0 := by
  set f : V → H := fun v => weight v • W v x with hf
  have hF : 𝓕 f = 0 := by
    funext w
    have key : ∀ u : V, ∫ v, cexp (I * (⟪v, J u⟫_ℝ : ℂ)) • f v = 0 := by
      intro u
      have h' := congrArg (W (-u)) (h u)
      rw [map_zero, gaussianAverage_apply,
        ← ContinuousLinearMap.integral_comp_comm _ (hW.integrable _)] at h'
      rw [← h']
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      simp only [hf, map_smul, hW.mul, smul_smul]
      rw [show -u + (v + u) = v by abel, mul_comm (cexp _), mul_assoc]
      congr 2
      simp only [phase, ← Complex.exp_add, map_neg, inner_neg_left, inner_add_right,
        inner_complexStructure_self hJ, inner_complexStructure_left hJ v u, real_inner_comm (J u) v]
      push_cast
      ring_nf
    have h2 := key (J ((2 * π) • w))
    rw [Real.fourier_eq', Pi.zero_apply, ← h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [hJ, inner_neg_right, real_inner_smul_right]
    congr 2
    push_cast
    ring
  have hc : Continuous f := continuous_weight.smul (hW.cont x)
  have hinv := congrFun (hc.fourierInv_fourier_eq
    (hW.integrable x) (by rw [hF]; exact integrable_zero _ _ _)) 0
  rw [hF, Real.fourierInv_eq'] at hinv
  simpa [hf, weight, hW.apply_zero] using hinv.symm

end WeylSystem
