/-
The scales of a free theory of forms.
-/
import Canon.Lemmas.FieldTheory.BV.Dilation.Basic
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Propagator
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Radial
import Canon.Lemmas.FieldTheory.FormTheory.GaugeFixing

/-!
# The scales of a free theory of forms

The dilations of `ℝⁿ` shift the scales of a free theory of forms.  The contractions with constant
and with radial vector fields annihilate the propagators between them.

## Main definitions

* `BVTheory.PairedForms.scale`: the scale of a radius, as a function of the logarithm.
* `BVTheory.PairedForms.propagator`, `BVTheory.PairedForms.regularised`: the propagators and the
  kernels of the BV Laplacians.

## Main results

* `BVTheory.PairedForms.dilateKernel_propagator`, `BVTheory.PairedForms.dilateKernel_regularised`:
  dilations.
* `BVTheory.PairedForms.sum_contraction_propagator`,
  `BVTheory.PairedForms.sum_contraction_regularised`: contractions.
-/

open scoped Manifold ContDiff Matrix
open FurtherTheory.BVExamples Real Matrix

noncomputable section

namespace BVTheory.PairedForms

variable {n N : ℕ} (X : PairedForms n (Fin N))

/-- The matrix of the contraction with a vector. -/
def contractMatrix (v : Rn n) : Matrix (Fin N) (Fin N) ℝ := ∑ i, v i • X.contract i

theorem contractMap_eq (v : Rn n) (w : Fin N → ℝ) :
    X.contractMap v w = X.contractMatrix v *ᵥ w := by
  rw [contractMap_apply, contractMatrix, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]

/-- The signs of the degrees. -/
def degreeSign : Matrix (Fin N) (Fin N) ℝ := diagonal fun a => (-1) ^ X.degree a

theorem degreeSign_mul_self : X.degreeSign * X.degreeSign = 1 := by
  rw [degreeSign, diagonal_mul_diagonal]
  simp [← zpow_add₀, Even.neg_one_zpow]

/-- The coevaluation of the pairing. -/
def coevaluation : Matrix (Fin N) (Fin N) ℝ := X.degreeSign * X.pairingᵀ

theorem theory_coevaluation (x : Rn n) : X.theory.coevaluation x = X.coevaluation := by
  ext a b
  rw [coevaluation, degreeSign, diagonal_mul]
  rfl

/-- Contractions are skew for the coevaluation. -/
theorem contractMatrix_mul_coevaluation (v : Rn n) : X.contractMatrix v * X.coevaluation =
    -(X.degreeSign * X.coevaluation * (X.contractMatrix v)ᵀ) := by
  rw [coevaluation, ← mul_assoc X.degreeSign, degreeSign_mul_self, one_mul, contractMatrix,
    Matrix.sum_mul, transpose_sum, Matrix.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : X.pairing * X.pairingᵀ = 1 := mul_eq_one_comm.1 X.transpose_mul_pairing
  have h2 : X.pairingᵀ * X.contract i = -((X.contract i)ᵀ * X.pairingᵀ * X.degreeSign) := by
    have h := congrArg Matrix.transpose (X.contract_pairing i)
    simp only [transpose_mul, transpose_transpose, transpose_neg, diagonal_transpose] at h
    rw [h, mul_assoc, degreeSign]
  have h3 : X.pairingᵀ * X.pairingᵀ = -1 := by
    rw [← h1, ← neg_mul, ← X.transpose_pairing]
  have h4 : X.contract i * (X.degreeSign * X.pairingᵀ) = -(X.pairingᵀ * (X.contract i)ᵀ) :=
    calc X.contract i * (X.degreeSign * X.pairingᵀ)
        = X.pairing * (X.pairingᵀ * X.contract i) * (X.degreeSign * X.pairingᵀ) := by
          rw [← mul_assoc X.pairing, h1, one_mul]
      _ = -(X.pairing * (X.contract i)ᵀ * (X.pairingᵀ * (X.degreeSign * X.degreeSign *
            X.pairingᵀ))) := by
          rw [h2]
          noncomm_ring
      _ = -(X.pairingᵀ * (X.contract i)ᵀ) := by
          rw [degreeSign_mul_self, one_mul, h3, X.transpose_pairing]
          simp
  rw [Matrix.smul_mul, h4, transpose_smul, Matrix.mul_smul, smul_neg]

/-- The scale of radius `exp σ`. -/
def scale (σ : ℝ) : Parametrix X.gaugeFixing := X.isFlat_gaugeFixing.scale (exp_pos σ)

/-- The propagator from the scale `σ` to the scale `τ`. -/
def propagator (σ τ : ℝ) : Kernel X.fields 2 := fun x α =>
  radialKernel σ τ (x 0 - x 1) * (X.contractMatrix (x 0 - x 1) * X.coevaluation) (α 0) (α 1)

@[simp]
theorem propagator_self (σ : ℝ) : X.propagator σ σ = 0 :=
  funext₂ fun x α => by simp [propagator, radialKernel]

/-- The kernel of the BV Laplacian at the scale `σ`. -/
def regularised (σ : ℝ) : Kernel X.fields 2 := fun x α =>
  ballMeanKernel (exp σ) (x 0 - x 1) * X.coevaluation (α 0) (α 1)

theorem isPropagatorDifference_propagator (σ τ : ℝ) :
    IsPropagatorDifference (X.scale σ) (X.scale τ) (X.propagator σ τ) := by
  refine Eq.subst (motive := IsPropagatorDifference _ _) (funext₂ fun x α => ?_)
    (X.isFlat_gaugeFixing.isPropagatorDifference_scale (L := fun i => -X.contractCLM i)
      (fun _ _ => rfl) (exp_pos σ) (exp_pos τ))
  have h (i : Fin n) : (-X.contractCLM i) (fun b => X.theory.coevaluation 0 b (α 1)) (α 0) =
      -(X.contract i * X.coevaluation) (α 0) (α 1) := by
    rw [← X.theory_coevaluation 0]
    rfl
  simp only [partialDeriv_ballPotentialKernel, h]
  rw [propagator, contractMatrix, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  ring

theorem isRegularisedKernel_regularised (σ : ℝ) :
    IsRegularisedKernel (X.scale σ) (X.regularised σ) := by
  refine Eq.subst (motive := IsRegularisedKernel _) (funext₂ fun x α => ?_)
    (X.isFlat_gaugeFixing.isRegularisedKernel_scale (exp_pos σ))
  rw [theory_coevaluation]
  rfl

/-- The scales tend to zero with the radius. -/
theorem tendsToZero_scale {σ : ℕ → ℝ} (h : Filter.Tendsto σ Filter.atTop Filter.atBot) :
    TendsToZero fun j => X.scale (σ j) :=
  X.isFlat_gaugeFixing.tendsToZero_scale _ (tendsto_exp_atBot.comp h)

theorem weight_add_weight {a b : Fin N} (h : X.coevaluation a b ≠ 0) :
    X.weight a + X.weight b = n := by
  rw [coevaluation, degreeSign, diagonal_mul, transpose_apply] at h
  rw [add_comm]
  exact X.weight_pairing b a (right_ne_zero_of_mul h)

/-- **Dilations shift the kernels of the BV Laplacians.** -/
theorem dilateKernel_regularised (σ l : ℝ) :
    dilateKernel X.weight (exp l) (X.regularised (σ + l)) = X.regularised σ := by
  funext x α
  simp only [dilateKernel, regularised, Pi.smul_apply, ← smul_sub, Fin.sum_univ_two]
  by_cases h : X.coevaluation (α 0) (α 1) = 0
  · simp [h]
  · rw [X.weight_add_weight h, ← mul_assoc, ballMeanKernel_exp_add]

/-- **Dilations shift the propagators.** -/
theorem dilateKernel_propagator (σ τ l : ℝ) :
    dilateKernel X.weight (exp l) (X.propagator (σ + l) (τ + l)) = X.propagator σ τ := by
  funext x α
  simp only [dilateKernel, propagator, Pi.smul_apply, ← smul_sub, Fin.sum_univ_two]
  have e : X.contractMatrix (exp l • (x 0 - x 1)) = exp l • X.contractMatrix (x 0 - x 1) := by
    simp [contractMatrix, Finset.smul_sum, smul_smul]
  rw [e, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h : (X.contractMatrix (x 0 - x 1) * X.coevaluation) (α 0) (α 1) = 0
  · simp [h]
  · have hw : exp l ^ (X.weight (α 0) + X.weight (α 1)) * exp l = exp l ^ n := by
      rw [contractMatrix, Matrix.sum_mul, Matrix.sum_apply] at h
      obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_apply] at h
      obtain ⟨b, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
      have h1 := X.weight_contract i _ _ (left_ne_zero_of_mul h)
      have h2 := X.weight_add_weight (right_ne_zero_of_mul h)
      rw [← pow_succ, show X.weight (α 0) + X.weight (α 1) + 1 = n by omega]
    rw [← radialKernel_add σ τ l, ← hw]
    ring

theorem contractMatrix_sub (v w : Rn n) :
    X.contractMatrix (v - w) = X.contractMatrix v - X.contractMatrix w := by
  simp [contractMatrix, sub_smul]

theorem contractMatrix_zero : X.contractMatrix 0 = 0 := by simp [contractMatrix]

theorem contractMatrix_neg_sub_neg (v w : Rn n) :
    X.contractMatrix (-v - -w) = -X.contractMatrix (v - w) := by
  simp only [contractMatrix_sub, neg_sub_neg, neg_sub]

theorem contractMatrix_anticomm (v w : Rn n) :
    X.contractMatrix v * X.contractMatrix w = -(X.contractMatrix w * X.contractMatrix v) := by
  refine eq_neg_of_add_eq_zero_left (Matrix.mulVec_injective (funext fun u => ?_))
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← contractMap_eq,
    ← contractMap_eq, ← contractMap_eq, ← contractMap_eq, contractMap_anticomm, Matrix.zero_mulVec]

theorem degreeSign_mul_contractMatrix (v : Rn n) :
    X.degreeSign * X.contractMatrix v = -(X.contractMatrix v * X.degreeSign) := by
  rw [contractMatrix, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext a b
  simp only [degreeSign, diagonal_mul, Matrix.neg_apply, mul_diagonal, Matrix.smul_apply,
    smul_eq_mul]
  by_cases h : X.contract i a b = 0
  · simp [h]
  · rw [X.degree_contract i a b h, zpow_add₀ (by norm_num), zpow_one]
    ring

/-- A contraction in both places of a kernel. -/
theorem sum_applyAt_contraction (v : Rn n → Rn n) {K : Kernel X.fields 2} {x : Fin 2 → Rn n}
    {m : Matrix (Fin N) (Fin N) ℝ} (hm : ∀ α, K x α = m (α 0) (α 1)) (α : Fin 2 → Fin N) :
    (∑ j, applyAt 1 (X.contraction v) j K) x α =
      (X.contractMatrix (v (x 0)) * m + X.degreeSign * m * (X.contractMatrix (v (x 1)))ᵀ)
        (α 0) (α 1) := by
  have h (j : Fin 2) : slotField j x α K (x j) = fun c => K x (Function.update α j c) :=
    funext fun c => by rw [slotField, Function.update_eq_self]
  rw [Fin.sum_univ_two, Pi.add_apply, Pi.add_apply, applyAt_eq, applyAt_eq, contraction,
    contraction, h, h, contractMap_eq, contractMap_eq, Matrix.add_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp [Matrix.mulVec, dotProduct, mul_apply, hm]
  · have e : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
    rw [e, Finset.sum_singleton, one_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm, degreeSign, diagonal_mul, transpose_apply, Function.update_self,
      Function.update_of_ne zero_ne_one]
    exact (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)

/-- A contraction in both places of the kernel of a BV Laplacian. -/
theorem sum_contraction_regularised (v : Rn n → Rn n) (σ : ℝ) :
    ∑ j, applyAt 1 (X.contraction v) j (X.regularised σ) = fun x α =>
      ballMeanKernel (exp σ) (x 0 - x 1) *
        (X.contractMatrix (v (x 0) - v (x 1)) * X.coevaluation) (α 0) (α 1) := by
  funext x α
  rw [X.sum_applyAt_contraction v (m := ballMeanKernel (exp σ) (x 0 - x 1) • X.coevaluation)
    fun _ => rfl]
  have h := X.contractMatrix_mul_coevaluation (v (x 1))
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    ← neg_neg (X.degreeSign * _ * _), ← h, ← sub_eq_add_neg, ← Matrix.sub_mul, ← contractMatrix_sub]
  rfl

/-- A contraction in both places of a propagator. -/
theorem sum_contraction_propagator (v : Rn n → Rn n) (σ τ : ℝ) :
    ∑ j, applyAt 1 (X.contraction v) j (X.propagator σ τ) = fun x α =>
      radialKernel σ τ (x 0 - x 1) * (X.contractMatrix (v (x 0) - v (x 1)) *
        (X.contractMatrix (x 0 - x 1) * X.coevaluation)) (α 0) (α 1) := by
  funext x α
  rw [X.sum_applyAt_contraction v (m := radialKernel σ τ (x 0 - x 1) •
    (X.contractMatrix (x 0 - x 1) * X.coevaluation)) fun _ => rfl]
  have h := X.contractMatrix_mul_coevaluation (v (x 1))
  have h1 : X.degreeSign * (X.contractMatrix (x 0 - x 1) * X.coevaluation) *
      (X.contractMatrix (v (x 1)))ᵀ =
        -(X.contractMatrix (v (x 1)) * (X.contractMatrix (x 0 - x 1) * X.coevaluation)) := by
    rw [← mul_assoc X.degreeSign, degreeSign_mul_contractMatrix, neg_mul, neg_mul, mul_assoc,
      mul_assoc, ← mul_assoc X.degreeSign, ← mul_neg, ← h, ← mul_assoc, ← mul_assoc,
      contractMatrix_anticomm, neg_mul]
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h1, ← sub_eq_add_neg,
    ← Matrix.sub_mul, ← contractMatrix_sub]
  rfl

theorem contractMatrix_mul_self (v : Rn n) : X.contractMatrix v * X.contractMatrix v = 0 :=
  Matrix.ext fun a b => self_eq_neg.1 (congrFun (congrFun (X.contractMatrix_anticomm v v) a) b)

/-- The radial vector field that points inwards annihilates the propagators. -/
theorem sum_radial_propagator (σ τ : ℝ) :
    ∑ j, applyAt 1 (X.contraction fun x => -x) j (X.propagator σ τ) = 0 := by
  rw [sum_contraction_propagator]
  funext x α
  rw [contractMatrix_neg_sub_neg, neg_mul, ← mul_assoc, contractMatrix_mul_self]
  simp

/-- Constant vector fields annihilate the propagators. -/
theorem sum_const_propagator (v : Rn n) (σ τ : ℝ) :
    ∑ j, applyAt 1 (X.contraction fun _ => v) j (X.propagator σ τ) = 0 := by
  rw [sum_contraction_propagator]
  funext x α
  simp [contractMatrix_zero]

/-- Constant vector fields annihilate the kernels of the BV Laplacians. -/
theorem sum_const_regularised (v : Rn n) (σ : ℝ) :
    ∑ j, applyAt 1 (X.contraction fun _ => v) j (X.regularised σ) = 0 := by
  rw [sum_contraction_regularised]
  funext x α
  simp [contractMatrix_zero]

/-- The propagators are smooth in the second scale too. -/
theorem contDiff_propagator (σ : ℝ) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {τ : Q → ℝ}
    (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ fun p : Q × (Fin 2 → Rn n) => X.propagator σ (τ p.1) p.2 := by
  have hz : ContDiff ℝ ∞ fun p : Q × (Fin 2 → Rn n) => p.2 0 - p.2 1 := by fun_prop
  refine contDiff_pi.2 fun α =>
    ((contDiff_radialKernel σ).comp ((hτ.comp contDiff_fst).prodMk hz)).mul ?_
  simp only [contractMatrix, Matrix.sum_mul, Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]
  exact ContDiff.sum fun i _ => ContDiff.mul (by fun_prop) contDiff_const

/-- **The derivative of the propagators** in the second scale. -/
theorem hasDerivAt_propagator (σ τ : ℝ) (x : Fin 2 → Rn n) :
    HasDerivAt (fun τ => X.propagator σ τ x)
      (-(∑ j, applyAt 1 (X.contraction fun x => -x) j (X.regularised τ)) x) τ := by
  rw [sum_contraction_regularised]
  refine hasDerivAt_pi.2 fun α => ((hasDerivAt_radialKernel σ τ _).mul_const _).congr_deriv ?_
  simp only [Pi.neg_apply, contractMatrix_neg_sub_neg, neg_mul, Matrix.neg_apply, mul_neg, neg_neg]

end BVTheory.PairedForms
