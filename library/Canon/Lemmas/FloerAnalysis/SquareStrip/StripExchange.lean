/-
Two copies of the functions on a wide strip that are exchanged behind the edges.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.CutNorms
import Canon.Lemmas.FloerAnalysis.SquareStrip.EdgeCutoffs
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Exchanged functions on a wide strip

Two copies of the functions on a wide strip have a complex structure which exchanges them behind the
edges, and multiplies them by the imaginary unit or its negative between the edges. The operators on
the strip do not commute with it. We compute the terms that remain, and bound them.

## Main definitions

* `FloerAnalysis.realMatrix B`: a real matrix as a linear map of complex vectors.
* `FloerAnalysis.IsStripExchange`: the angle of an exchange, and its matrices.
* `FloerAnalysis.exchangeStrip`: exchanged functions.
* `FloerAnalysis.exchangeTerms`: the terms that do not commute with the exchange.

## Main results

* `FloerAnalysis.IsStripExchange.isStripTest`: exchanged functions are real on the edges.
* `FloerAnalysis.IsStripExchange.wideOperator_add_exchangeStrip`: **the terms of an exchange.**
* `FloerAnalysis.IsStripExchange.norm_exchangeTerms_le`: **their bounds.**
-/

open Complex MeasureTheory Set
open FurtherProofs.InstantonKnot (SquarePaths wallField_apply)
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Matrix RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ}

/-- A real matrix as a linear map of complex vectors. -/
def realMatrix (B : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (B.map (↑))).restrictScalars ℝ

theorem realMatrix_apply (B : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    realMatrix B v i = ∑ j, B i j * v j := rfl

theorem realMatrix_smul (B : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    realMatrix B (z • v) = z • realMatrix B v :=
  map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ) (B.map (↑) : Matrix (Fin d) (Fin d) ℂ)) z v

theorem realMatrix_mul (A B : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    realMatrix (A * B) v = realMatrix A (realMatrix B v) := by
  have h1 : (A * B).map ((↑) : ℝ → ℂ) = A.map (↑) * B.map (↑) := by
    ext i j
    simp [Matrix.mul_apply]
  change Matrix.toEuclideanCLM (𝕜 := ℂ) ((A * B).map (↑) : Matrix (Fin d) (Fin d) ℂ) v = _
  rw [h1, map_mul]
  rfl

theorem realMatrix_one (v : EuclideanSpace ℂ (Fin d)) :
    realMatrix (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  ext i
  simp [realMatrix_apply, Matrix.one_apply, apply_ite ofReal, ite_mul]

theorem conjVector_realMatrix (B : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    conjVector d (realMatrix B v) = realMatrix B (conjVector d v) := by
  ext i
  simp [conjVector_apply, realMatrix_apply]

theorem inner_realMatrix (B : Matrix (Fin d) (Fin d) ℝ) (v w : EuclideanSpace ℂ (Fin d)) :
    ⟪realMatrix B v, w⟫ = ⟪v, realMatrix Bᵀ w⟫ := by
  simp only [PiLp.inner_apply, realMatrix_apply]
  simp only [sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply, ← real_smul, ← real_smul, real_inner_smul_left, real_inner_smul_right]

theorem norm_realMatrix {B : Matrix (Fin d) (Fin d) ℝ} (hB : B ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (v : EuclideanSpace ℂ (Fin d)) : ‖realMatrix B v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_realMatrix, ← realMatrix_mul,
    (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hB, realMatrix_one]

/-- How two copies of the functions on a wide strip are exchanged. At the place `x` they are
exchanged with the weight `c x` and multiplied by `υ` with the weight `s x`, the cosine and the sine
of an angle (`exchangeStrip`). Between the edges nothing is exchanged, so `c x = 0`, and behind the
numbers `p` everything, so `s x = 0`. The matrices `B` belong to the two sides of the strip, and `υ`
is the complex structure between the edges. The angle changes at most with the speed `K`. -/
structure IsStripExchange (K : ℝ) (p : Fin d → Bool → ℝ) (B : Bool → Matrix (Fin d) (Fin d) ℝ)
    (υ : ℂ) (c s : ℝ → ℝ) : Prop where
  contDiff_cos : ContDiff ℝ ∞ c
  contDiff_sin : ContDiff ℝ ∞ s
  sq_add_sq (x : ℝ) : c x ^ 2 + s x ^ 2 = 1
  abs_le (x : ℝ) : |c x * deriv s x - s x * deriv c x| ≤ K
  cos_eq_zero {x : ℝ} (hx : x ∈ Icc 0 1) : c x = 0
  sin_eq_zero {x : ℝ} {j : Fin d} (hx : x ∉ Icc (p j false) (p j true)) : s x = 0
  mem_orthogonalGroup (i : Bool) : B i ∈ Matrix.orthogonalGroup (Fin d) ℝ
  sq_eq : υ ^ 2 = -1

/-- The functions `a` and `a'` on two copies of a wide strip, exchanged: the first entry. The second
one is the negative of the same for the transposed matrices, and for `a'` and `a`. -/
def exchangeStrip (B : Bool → Matrix (Fin d) (Fin d) ℝ) (υ : ℂ) (c s : ℝ → ℝ)
    (a a' : ℂ → EuclideanSpace ℂ (Fin d)) (z : ℂ) : EuclideanSpace ℂ (Fin d) :=
  (s z.re * υ) • a z - c z.re • realMatrix (B (decide (1 / 2 < z.re)))ᵀ (a' z)

section Side

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ → ℝ}

/-- Functions that are given on both sides of the strip, and vanish between the edges. -/
private theorem eventuallyEq_side (h0 : ∀ x ∈ Icc 0 1, c x = 0) (f : Bool → F) (x : ℝ) :
    ∃ v : F, v = f (decide (1 / 2 < x)) ∧
      ∀ᶠ y in nhds x, c y • f (decide (1 / 2 < y)) = c y • v := by
  refine ⟨_, rfl, ?_⟩
  obtain hx | rfl | hx := lt_trichotomy x (1 / 2)
  · filter_upwards [Iio_mem_nhds hx] with y hy
    rw [decide_eq_false hx.not_gt, decide_eq_false (not_lt.2 (le_of_lt hy))]
  · filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with y hy
    rw [h0 y hy, zero_smul, zero_smul]
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [decide_eq_true hx, decide_eq_true (show 1 / 2 < y from hy)]

/-- These functions are smooth. -/
theorem contDiff_side (hc : ContDiff ℝ ∞ c) (h0 : ∀ x ∈ Icc 0 1, c x = 0) (f : Bool → F) :
    ContDiff ℝ ∞ fun x => c x • f (decide (1 / 2 < x)) :=
  contDiff_iff_contDiffAt.2 fun x => by
    obtain ⟨v, -, hv⟩ := eventuallyEq_side h0 f x
    exact (hc.contDiffAt.smul contDiffAt_const).congr_of_eventuallyEq hv

/-- The derivatives of these functions. -/
theorem hasDerivAt_side (hc : ContDiff ℝ ∞ c) (h0 : ∀ x ∈ Icc 0 1, c x = 0) (f : Bool → F)
    (x : ℝ) : HasDerivAt (fun x => c x • f (decide (1 / 2 < x)))
      (deriv c x • f (decide (1 / 2 < x))) x := by
  obtain ⟨v, rfl, hv⟩ := eventuallyEq_side h0 f x
  exact ((hc.differentiable (by simp) x).hasDerivAt.smul_const _).congr_of_eventuallyEq hv

end Side

variable {K : ℝ} {p : Fin d → Bool → ℝ} {B : Bool → Matrix (Fin d) (Fin d) ℝ} {υ : ℂ} {c s : ℝ → ℝ}
  {a a' : ℂ → EuclideanSpace ℂ (Fin d)} {z : ℂ}

namespace IsStripExchange

variable (h : IsStripExchange K p B υ c s)

include h

/-- The copies change their places. -/
theorem transpose : IsStripExchange K p (fun i => (B i)ᵀ) υ c s := by
  refine { h with mem_orthogonalGroup := fun i => (Matrix.mem_orthogonalGroup_iff _ _).2 ?_ }
  rw [Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 (h.mem_orthogonalGroup i)

/-- The derivatives of exchanged functions. -/
private theorem hasFDerivAt_exchangeStrip {L L' : ℂ →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (ha : HasFDerivAt a L z) (ha' : HasFDerivAt a' L' z) :
    ∃ L₁ : ℂ →L[ℝ] EuclideanSpace ℂ (Fin d), HasFDerivAt (exchangeStrip B υ c s a a') L₁ z ∧
      ∀ v, L₁ v = exchangeStrip B υ c s (fun _ => L v) (fun _ => L' v) z +
        v.re • exchangeStrip B υ (deriv c) (deriv s) a a' z := by
  have h1 : HasFDerivAt (fun z : ℂ => (s z.re * υ : ℂ))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv s z.re * υ : ℂ)).comp reCLM) z :=
    ((h.contDiff_sin.differentiable (by simp) z.re).hasDerivAt.ofReal_comp.mul_const
      υ).hasFDerivAt.comp z reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => c z.re • realMatrix (B (decide (1 / 2 < z.re)))ᵀ)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (deriv c z.re • realMatrix (B (decide (1 / 2 < z.re)))ᵀ)).comp reCLM) z :=
    (hasDerivAt_side h.contDiff_cos (fun x hx => h.cos_eq_zero hx) (fun i => realMatrix (B i)ᵀ)
      z.re).hasFDerivAt.comp z reCLM.hasFDerivAt
  refine ⟨_, (h1.smul ha).sub (h2.clm_apply ha'), fun v => ?_⟩
  simp only [exchangeStrip, sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.flip_apply, reCLM_apply, smul_assoc]
  module

/-- The operator on the wide strip at exchanged functions. -/
private theorem wideOperator_exchangeStrip (ha : DifferentiableAt ℝ a z)
    (ha' : DifferentiableAt ℝ a' z)
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (m k : Fin d → ℝ × ℝ →ᵇ ℝ) : wideOperator S m k (exchangeStrip B υ c s a a') z =
      exchangeStrip B υ c s (fun z => fderiv ℝ a z I - I • fderiv ℝ a z 1)
        (fun z => fderiv ℝ a' z I - I • fderiv ℝ a' z 1) z -
      I • exchangeStrip B υ (deriv c) (deriv s) a a' z +
        wideField S m k z (exchangeStrip B υ c s a a' z) := by
  obtain ⟨L, hL, h1⟩ := h.hasFDerivAt_exchangeStrip ha.hasFDerivAt ha'.hasFDerivAt
  rw [wideOperator, hL.fderiv, h1, h1]
  simp only [exchangeStrip, I_re, one_re, zero_smul, add_zero, one_smul, map_sub, realMatrix_smul]
  module

omit h in
/-- The operator on the wide strip is linear. -/
private theorem wideOperator_neg
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (m k : Fin d → ℝ × ℝ →ᵇ ℝ) (b : ℂ → EuclideanSpace ℂ (Fin d)) (z : ℂ) :
    wideOperator S m k (fun z => -b z) z = -wideOperator S m k b z := by
  rw [wideOperator, wideOperator, fderiv_fun_neg]
  simp only [neg_apply, map_neg, smul_neg]
  abel

/-- **The terms of an exchange** on a wide strip. -/
theorem wideOperator_add_exchangeStrip (ha : DifferentiableAt ℝ a z) (ha' : DifferentiableAt ℝ a' z)
    {S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {m k m' k' : Fin d → ℝ × ℝ →ᵇ ℝ} (hF : c z.re ≠ 0 → ∀ v,
      realMatrix (B (decide (1 / 2 < z.re)))ᵀ (wideField S' m' k' z v) =
        wideField S m k z (realMatrix (B (decide (1 / 2 < z.re)))ᵀ v)) :
    let b' (z : ℂ) := -exchangeStrip (fun i => (B i)ᵀ) υ c s a' a z
    let F := wideField S m k z
    let v := realMatrix (B (decide (1 / 2 < z.re)))ᵀ (a' z)
    wideOperator S m k a z + exchangeStrip B υ c s
        (wideOperator S m k (exchangeStrip B υ c s a a')) (wideOperator S' m' k' b') z =
      (s z.re * deriv c z.re - c z.re * deriv s z.re) • (I * υ) • v +
        s z.re ^ 2 • (F (a z) + υ • F (υ • a z)) +
          (c z.re * s z.re) • (F (υ • v) - υ • F v) := by
  intro b' F v
  have h1 : wideOperator S' m' k' b' z = -wideOperator S' m' k'
      (exchangeStrip (fun i => (B i)ᵀ) υ c s a' a) z := wideOperator_neg _ _ _ _ _
  have h2 : exchangeStrip B υ c s
      (wideOperator S m k (exchangeStrip B υ c s a a')) (wideOperator S' m' k' b') z =
      (s z.re * υ) • wideOperator S m k (exchangeStrip B υ c s a a') z -
        c z.re • realMatrix (B (decide (1 / 2 < z.re)))ᵀ (wideOperator S' m' k' b' z) := rfl
  rw [h2, h1, h.wideOperator_exchangeStrip ha ha', h.transpose.wideOperator_exchangeStrip ha' ha]
  have h3 (w) : c z.re • realMatrix (B (decide (1 / 2 < z.re)))ᵀ (wideField S' m' k' z w) =
      c z.re • wideField S m k z (realMatrix (B (decide (1 / 2 < z.re)))ᵀ w) := by
    rcases eq_or_ne (c z.re) 0 with h0 | h0
    · rw [h0, zero_smul, zero_smul]
    · rw [hF h0]
  have h4 (w) : realMatrix (B (decide (1 / 2 < z.re)))ᵀ
      (realMatrix (B (decide (1 / 2 < z.re)))ᵀᵀ w) = w := by
    rw [← realMatrix_mul, Matrix.transpose_transpose,
      (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 (h.mem_orthogonalGroup _), realMatrix_one]
  have h5 (w : EuclideanSpace ℂ (Fin d)) : wideField S m k z ((s z.re * υ : ℂ) • w) =
      s z.re • wideField S m k z (υ • w) := by
    rw [← map_smul, mul_smul]
    rfl
  have h6 : (s z.re * deriv s z.re + c z.re * deriv c z.re : ℂ) = 0 := by
    have h7 := ((h.contDiff_cos.differentiable (by simp) z.re).hasDerivAt.pow 2).add
      ((h.contDiff_sin.differentiable (by simp) z.re).hasDerivAt.pow 2)
    have h8 := h7.unique ((hasDerivAt_const z.re (1 : ℝ)).congr_of_eventuallyEq
      (.of_forall h.sq_add_sq))
    have h9 : s z.re * deriv s z.re + c z.re * deriv c z.re = 0 := by
      norm_num at h8
      linarith
    exact_mod_cast h9
  have h7 : (c z.re ^ 2 + s z.re ^ 2 : ℂ) = 1 := by exact_mod_cast h.sq_add_sq z.re
  have h8 := h.sq_eq
  simp only [exchangeStrip, map_neg, map_add, map_sub, map_smul, realMatrix_smul, smul_add,
    smul_sub, smul_neg, h3, h4, h5, wideOperator, F, v]
  generalize realMatrix (B (decide (1 / 2 < z.re)))ᵀ (a' z) = w
  match_scalars <;> try simp only [coe_algebraMap]
  · linear_combination (s z.re : ℂ) ^ 2 * h8 - h7
  · linear_combination -I * ((s z.re : ℂ) ^ 2 * h8 - h7)
  · linear_combination -h7
  · ring
  · ring
  · linear_combination I * h6 - (s z.re : ℂ) * (deriv s z.re : ℝ) * I * h8
  all_goals ring

end IsStripExchange

/-- Exchanged functions are smooth, and real on the edges of the wide strip. -/
theorem IsStripExchange.isStripTest (h : IsStripExchange K p B υ c s) {α β : ℝ} (hα : s α = 0)
    (hβ : s β = 0) (ha : IsStripTest α β a) (ha' : IsStripTest α β a') :
    IsStripTest α β (exchangeStrip B υ c s a a') where
  contDiff := by
    have h1 : ContDiff ℝ ∞ fun z : ℂ => (s z.re * υ : ℂ) :=
      (ofRealCLM.contDiff.comp (h.contDiff_sin.comp reCLM.contDiff)).mul contDiff_const
    have h2 : ContDiff ℝ ∞ fun z : ℂ => c z.re • realMatrix (B (decide (1 / 2 < z.re)))ᵀ :=
      (contDiff_side h.contDiff_cos (fun x hx => h.cos_eq_zero hx)
        fun i => realMatrix (B i)ᵀ).comp reCLM.contDiff
    exact (h1.smul ha.contDiff).sub (h2.clm_apply ha'.contDiff)
  hasCompactSupport := .of_support_subset_isCompact
    (ha.hasCompactSupport.union ha'.hasCompactSupport) fun z hz => by
      by_contra h1
      rw [mem_union, not_or] at h1
      refine hz ?_
      rw [exchangeStrip, image_eq_zero_of_notMem_tsupport h1.1,
        image_eq_zero_of_notMem_tsupport h1.2]
      simp
  left t := by
    simp [exchangeStrip, hα, conjVector_realMatrix, ha'.left]
  right t := by
    simp [exchangeStrip, hβ, conjVector_realMatrix, ha'.right]

/-- The terms of the operators `D` and `D'` on two copies of a wide strip that do not commute with
the exchange of the copies: the first entry. -/
def exchangeTerms (B : Bool → Matrix (Fin d) (Fin d) ℝ) (υ : ℂ) (c s : ℝ → ℝ)
    (D D' : (ℂ → EuclideanSpace ℂ (Fin d)) → ℂ → EuclideanSpace ℂ (Fin d))
    (a a' : ℂ → EuclideanSpace ℂ (Fin d)) (z : ℂ) : EuclideanSpace ℂ (Fin d) :=
  D a z + exchangeStrip B υ c s (D (exchangeStrip B υ c s a a'))
    (D' fun z => -exchangeStrip (fun i => (B i)ᵀ) υ c s a' a z) z

/-- The second entry is the first one for the copies in the other order. -/
theorem exchangeTerms_transpose
    (S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (m k m' k' : Fin d → ℝ × ℝ →ᵇ ℝ) :
    exchangeTerms (fun i => (B i)ᵀ) υ c s (wideOperator S' m' k') (wideOperator S m k) a' a z =
      wideOperator S' m' k' a' z - exchangeStrip (fun i => (B i)ᵀ) υ c s
        (wideOperator S' m' k' fun z => -exchangeStrip (fun i => (B i)ᵀ) υ c s a' a z)
        (wideOperator S m k (exchangeStrip B υ c s a a')) z := by
  have h1 (U V : ℂ → EuclideanSpace ℂ (Fin d)) : exchangeStrip (fun i => (B i)ᵀ) υ c s U V z =
      (s z.re * υ) • U z - c z.re • realMatrix (B (decide (1 / 2 < z.re)))ᵀᵀ (V z) := rfl
  rw [exchangeTerms, h1, h1, IsStripExchange.wideOperator_neg, IsStripExchange.wideOperator_neg,
    map_neg]
  simp only [Matrix.transpose_transpose]
  module

/-- The bound of the terms, for any term of order zero. -/
private theorem IsStripExchange.exchangeTerms_eq_zero_or_of_field (h : IsStripExchange K p B υ c s)
    {S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {m k m' k' : Fin d → ℝ × ℝ →ᵇ ℝ}
    (hS : z.re ∈ Icc 0 1 → ∀ v, wideField S m k z (I • v) = I • wideField S m k z v)
    (hm : z.re ∉ Icc 0 1 → s z.re ≠ 0 → ‖wideField S m k z‖ ≤ K)
    (hF : c z.re ≠ 0 → ∀ v, realMatrix (B (decide (1 / 2 < z.re)))ᵀ (wideField S' m' k' z v) =
      wideField S m k z (realMatrix (B (decide (1 / 2 < z.re)))ᵀ v))
    (ha : DifferentiableAt ℝ a z) (ha' : DifferentiableAt ℝ a' z) :
    let e := exchangeTerms B υ c s (wideOperator S m k) (wideOperator S' m' k') a a'
    e z = 0 ∨ z.re ∉ Icc 0 1 ∧ (∀ j, z.re ∈ Icc (p j false) (p j true)) ∧
      ‖e z‖ ≤ 2 * K * (‖a z‖ + ‖a' z‖) := by
  intro e
  have he := h.wideOperator_add_exchangeStrip ha ha' hF
  change e z = _ at he
  have hK : 0 ≤ K := (abs_nonneg _).trans (h.abs_le 0)
  by_cases hz : z.re ∈ Icc 0 1
  · have h1 : deriv c z.re = 0 := by
      have h1 := (h.contDiff_cos.differentiable (by simp) z.re).hasDerivAt.hasDerivWithinAt
        (s := Icc 0 1)
      exact (uniqueDiffOn_Icc zero_lt_one z.re hz).eq_deriv _ h1 ((hasDerivWithinAt_const z.re _
        (0 : ℝ)).congr (fun x hx => h.cos_eq_zero hx) (h.cos_eq_zero hz))
    refine .inl (he.trans ?_)
    have h2 (v) : wideField S m k z (υ • v) = υ • wideField S m k z v := by
      have h3 : (υ - I) * (υ + I) = 0 := by linear_combination h.sq_eq - I_sq
      obtain h3 | h3 := mul_eq_zero.1 h3
      · rw [sub_eq_zero.1 h3, hS hz]
      · rw [eq_neg_of_add_eq_zero_left h3, neg_smul, map_neg, hS hz, neg_smul]
    rw [h1, h.cos_eq_zero hz, h2, smul_smul, ← sq, h.sq_eq]
    simp
  by_cases hp : ∀ j, z.re ∈ Icc (p j false) (p j true)
  · refine .inr ⟨hz, hp, ?_⟩
    rw [he]
    set v := realMatrix (B (decide (1 / 2 < z.re)))ᵀ (a' z)
    set F := wideField S m k z
    have hv : ‖v‖ = ‖a' z‖ := norm_realMatrix (h.transpose.mem_orthogonalGroup _) _
    have hυ : ‖υ‖ = 1 := by
      have h1 := congrArg norm h.sq_eq
      rw [norm_pow, norm_neg, norm_one] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    have h1 (w : EuclideanSpace ℂ (Fin d)) : ‖υ • w‖ = ‖w‖ := by rw [norm_smul, hυ, one_mul]
    have hsF : |s z.re| * ‖F‖ ≤ |s z.re| * K := by
      rcases eq_or_ne (s z.re) 0 with h2 | h2
      · simp [h2]
      · gcongr
        exact hm hz h2
    have hF (w w' : EuclideanSpace ℂ (Fin d)) (hw : ‖w‖ = ‖w'‖) : |s z.re| * ‖F w‖ ≤
        |s z.re| * (K * ‖w'‖) := by
      have h2 := mul_le_mul_of_nonneg_left (F.le_opNorm w) (abs_nonneg (s z.re))
      rw [← hw]
      nlinarith [norm_nonneg w]
    have h2 : ‖(s z.re * deriv c z.re - c z.re * deriv s z.re) • (I * υ) • v‖ ≤ K * ‖a' z‖ := by
      rw [norm_smul, mul_smul, norm_smul, h1, norm_I, one_mul, hv, Real.norm_eq_abs, abs_sub_comm]
      gcongr
      exact h.abs_le _
    have hcs := h.sq_add_sq z.re
    have h3 : ‖s z.re ^ 2 • (F (a z) + υ • F (υ • a z))‖ ≤ 2 * K * ‖a z‖ := by
      have h3 : |s z.re| * ‖F (a z) + υ • F (υ • a z)‖ ≤ |s z.re| * (2 * K * ‖a z‖) := by
        have h3 := mul_le_mul_of_nonneg_left (norm_add_le (F (a z)) (υ • F (υ • a z)))
          (abs_nonneg (s z.re))
        rw [h1] at h3
        linarith [hF (a z) (a z) rfl, hF (υ • a z) (a z) (h1 _)]
      rw [norm_smul, norm_pow, Real.norm_eq_abs, sq, mul_assoc]
      refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans ?_
      rw [← mul_assoc, abs_mul_abs_self]
      exact mul_le_of_le_one_left (by positivity) (by nlinarith [sq_nonneg (c z.re)])
    have h4 : ‖(c z.re * s z.re) • (F (υ • v) - υ • F v)‖ ≤ K * ‖a' z‖ := by
      have h4 : |s z.re| * ‖F (υ • v) - υ • F v‖ ≤ |s z.re| * (2 * K * ‖a' z‖) := by
        have h4 := mul_le_mul_of_nonneg_left (norm_sub_le (F (υ • v)) (υ • F v))
          (abs_nonneg (s z.re))
        rw [h1] at h4
        linarith [hF (υ • v) (a' z) ((h1 _).trans hv), hF v (a' z) hv]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
      refine (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans ?_
      have h5 : 2 * (|c z.re| * |s z.re|) ≤ 1 := by
        rw [← hcs, ← sq_abs (c z.re), ← sq_abs (s z.re)]
        linarith [two_mul_le_add_sq |c z.re| |s z.re|]
      calc |c z.re| * (|s z.re| * (2 * K * ‖a' z‖)) =
          2 * (|c z.re| * |s z.re|) * (K * ‖a' z‖) := by ring
        _ ≤ K * ‖a' z‖ := mul_le_of_le_one_left (by positivity) h5
    exact (norm_add₃_le.trans (add_le_add (add_le_add h2 h3) h4)).trans_eq (by ring)
  · push Not at hp
    obtain ⟨j, hj⟩ := hp
    have h1 : s =ᶠ[nhds z.re] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hj] with x hx using h.sin_eq_zero hx
    refine .inl (he.trans ?_)
    rw [h1.deriv_eq, h1.eq_of_nhds]
    simp

/-- Paths of functions that are smaller than two others. -/
private theorem IsPlanePath.norm_le_add {α β : ℝ} {e u v : ℂ → EuclideanSpace ℂ (Fin d)}
    {x : SquarePaths (IntervalFunctions d α β)} (hx : IsPlanePath e x) (hK : 0 ≤ K)
    (hu : Continuous u) (huc : HasCompactSupport u) (hv : Continuous v) (hvc : HasCompactSupport v)
    (h : ∀ z, ‖e z‖ ≤ K * (‖u z‖ + ‖v z‖)) :
    ‖x‖ ≤ K * (√(∫ z, ‖u z‖ ^ 2) + √(∫ z, ‖v z‖ ^ 2)) := by
  obtain ⟨w, hw, hw'⟩ : ∃ w : EuclideanSpace ℂ (Fin d), ‖w‖ ≤ 1 ∧
      ∀ y : EuclideanSpace ℂ (Fin d), ‖y‖ ≤ ‖y‖ * ‖w‖ := by
    rcases subsingleton_or_nontrivial (EuclideanSpace ℂ (Fin d)) with h1 | h1
    · exact ⟨0, by simp, fun y => by simp [Subsingleton.elim y 0]⟩
    · obtain ⟨w, hw⟩ := exists_norm_eq (EuclideanSpace ℂ (Fin d)) zero_le_one
      exact ⟨w, hw.le, fun y => by rw [hw, mul_one]⟩
  have key {u : ℂ → EuclideanSpace ℂ (Fin d)} (hu : Continuous u) (huc : HasCompactSupport u) :
      ∃ y : SquarePaths (IntervalFunctions d α β), IsPlanePath (fun z => (K * ‖u z‖) • w) y ∧
        ‖y‖ ≤ K * √(∫ z, ‖u z‖ ^ 2) := by
    have h1 : Continuous fun z => (K * ‖u z‖) • w := by fun_prop
    obtain ⟨y, hy⟩ := exists_isPlanePath (α := α) (β := β) h1
      (huc.norm.mul_left.smul_right (f' := fun _ => w))
    refine ⟨y, hy, le_of_sq_le_sq ?_ (by positivity)⟩
    have h2 : Integrable fun z => ‖u z‖ ^ 2 :=
      Continuous.integrable_of_hasCompactSupport (hu.norm.pow 2)
        (huc.mono fun z hz h => hz (by simp [h]))
    rw [hy.norm_sq_eq h1.aestronglyMeasurable, mul_pow, Real.sq_sqrt (by positivity),
      ← integral_const_mul]
    refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) (h2.const_mul _).restrict
      (.of_forall fun z => ?_)).trans (setIntegral_le_integral (h2.const_mul (K ^ 2))
        (.of_forall fun z => by positivity))
    change ‖(K * ‖u z‖) • w‖ ^ 2 ≤ K ^ 2 * ‖u z‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) hw) 2
  obtain ⟨y, hy, h1⟩ := key hu huc
  obtain ⟨y', hy', h2⟩ := key hv hvc
  refine ((hy.add hy').norm_le hx fun z => ?_).trans ((norm_add_le y y').trans ?_)
  · rw [← add_smul, ← mul_add, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (hw' _).trans (mul_le_mul_of_nonneg_right (h z) (norm_nonneg w))
  · rw [mul_add]
    exact add_le_add h1 h2

/-- The term of order zero between the edges. -/
private theorem wideField_of_mem
    {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {m k : Fin d → ℝ × ℝ →ᵇ ℝ} (hz : z.re ∈ Icc 0 1)
    (h0 : ∀ j, m j (z.re, z.im) = 0 ∧ k j (z.re, z.im) = 0) :
    wideField S m k z = S (z.re, z.im) := by
  have h1 : wallMap (fun j => m j (z.re, z.im)) (fun j => k j (z.re, z.im)) = 0 :=
    ContinuousLinearMap.ext fun v => PiLp.ext fun j => by
      rw [wallMap_apply, (h0 j).1, (h0 j).2]
      simp
  rw [wideField, indicator_of_mem (show z ∈ {z : ℂ | z.re ∈ Icc 0 1} from hz), wallField_apply, h1,
    add_zero]

/-- The term of order zero behind the edges. -/
private theorem wideField_of_notMem
    {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {m k : Fin d → ℝ × ℝ →ᵇ ℝ} (hz : z.re ∉ Icc 0 1) : wideField S m k z =
      wallMap (fun j => m j (z.re, z.im)) fun j => k j (z.re, z.im) := by
  rw [wideField, indicator_of_notMem (show z ∉ {z : ℂ | z.re ∈ Icc 0 1} from hz), wallField_apply,
    zero_add]

/-- The size of the walls. -/
private theorem norm_wallMap_le {m k : Fin d → ℝ} (hK : 0 ≤ K) (h : ∀ j, |m j| + 2 * |k j| ≤ K) :
    ‖wallMap m k‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow, wallMap_apply, norm_mul, norm_I, one_mul]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
  have h1 : ‖(m j : ℂ) * conj (v j)‖ = |m j| * ‖v j‖ := by simp
  have h2 : ‖(2 * k j * (v j).im : ℂ)‖ = 2 * |k j| * |(v j).im| := by simp
  rw [h1, h2]
  have h3 := mul_le_mul_of_nonneg_left (abs_im_le_norm (v j)) (by positivity : 0 ≤ 2 * |k j|)
  nlinarith [mul_le_mul_of_nonneg_right (h j) (norm_nonneg (v j))]

/-- Equal walls. -/
private theorem realMatrix_wallMap {A : Matrix (Fin d) (Fin d) ℝ} {m k m' k' : Fin d → ℝ}
    (h : ∀ i j, A i j ≠ 0 → m' i = m j ∧ k' i = k j) (v : EuclideanSpace ℂ (Fin d)) :
    realMatrix Aᵀ (wallMap m' k' v) = wallMap m k (realMatrix Aᵀ v) := by
  ext j
  simp only [realMatrix_apply, wallMap_apply, Matrix.transpose_apply, map_sum, map_mul, conj_ofReal,
    im_sum, im_ofReal_mul, ofReal_sum, ofReal_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_ne (A i j) 0 with h0 | h0
  · simp [h0]
  · rw [(h i j h0).1, (h i j h0).2]
    ring

/-- **The terms of an exchange are bounded**, by the speed of its angle and by the walls where the
copies are not exchanged. Between the edges, and behind the numbers `p`, there are no terms. -/
theorem IsStripExchange.exchangeTerms_eq_zero_or (h : IsStripExchange K p B υ c s)
    {S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {m k m' k' : Fin d → ℝ × ℝ →ᵇ ℝ}
    (hS : ∀ q, q.1 ∈ Icc 0 1 → ∀ v, S q (I • v) = I • S q v)
    (h0 : ∀ j q, q.1 ∈ Icc 0 1 → m j q = 0 ∧ k j q = 0)
    (hm : ∀ j q, q.1 ∉ Icc 0 1 → s q.1 ≠ 0 → |m j q| + 2 * |k j q| ≤ K)
    (hB : ∀ i j q, c q.1 ≠ 0 → B (decide (1 / 2 < q.1)) i j ≠ 0 → m' i q = m j q ∧ k' i q = k j q)
    (ha : DifferentiableAt ℝ a z) (ha' : DifferentiableAt ℝ a' z) :
    let e := exchangeTerms B υ c s (wideOperator S m k) (wideOperator S' m' k') a a'
    e z = 0 ∨ z.re ∉ Icc 0 1 ∧ (∀ j, z.re ∈ Icc (p j false) (p j true)) ∧
      ‖e z‖ ≤ 2 * K * (‖a z‖ + ‖a' z‖) := by
  refine h.exchangeTerms_eq_zero_or_of_field (fun hz v => ?_) (fun hz hs => ?_) (fun hc v => ?_) ha
    ha'
  · rw [wideField_of_mem hz fun j => h0 j (z.re, z.im) hz]
    exact hS (z.re, z.im) hz v
  · rw [wideField_of_notMem hz]
    exact norm_wallMap_le ((abs_nonneg _).trans (h.abs_le 0)) fun j => hm j (z.re, z.im) hz hs
  · have hz : z.re ∉ Icc 0 1 := fun hz => hc (h.cos_eq_zero hz)
    rw [wideField_of_notMem hz, wideField_of_notMem hz]
    exact realMatrix_wallMap (fun i j hij => hB i j (z.re, z.im) hc hij) v

/-- **The terms of an exchange as paths.** They are in the part of the strip where functions are not
cut off, and they are bounded there. -/
theorem IsStripExchange.norm_exchangeTerms_le (h : IsStripExchange K p B υ c s)
    {q q' : Fin d → Bool → ℝ} {η η' : Fin d → ℝ → ℝ} (hη : IsEdgeCutoff p q η)
    (hη' : IsEdgeCutoff p q' η') {τ τ' : ℂ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ' : ContDiff ℝ ∞ τ')
    (hτ1 : ∀ z, z.re ∉ Icc 0 1 → τ z = 1 ∧ τ' z = 1)
    {S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {m k m' k' : Fin d → ℝ × ℝ →ᵇ ℝ}
    (hS : ∀ q, q.1 ∈ Icc 0 1 → ∀ v, S q (I • v) = I • S q v)
    (h0 : ∀ j q, q.1 ∈ Icc 0 1 → m j q = 0 ∧ k j q = 0)
    (hm : ∀ j q, q.1 ∉ Icc 0 1 → s q.1 ≠ 0 → |m j q| + 2 * |k j q| ≤ K)
    (hB : ∀ i j q, c q.1 ≠ 0 → B (decide (1 / 2 < q.1)) i j ≠ 0 → m' i q = m j q ∧ k' i q = k j q)
    {α β : ℝ} (ha : IsStripTest α β a) (ha' : IsStripTest α β a') :
    let e := exchangeTerms B υ c s (wideOperator S m k) (wideOperator S' m' k') a a'
    cutStrip η τ e = e ∧ ∀ x : SquarePaths (IntervalFunctions d α β), IsPlanePath e x →
      ‖x‖ ≤ 2 * K * (√(∫ z, ‖cutStrip η τ a z‖ ^ 2) + √(∫ z, ‖cutStrip η' τ' a' z‖ ^ 2)) := by
  intro e
  have hK : 0 ≤ K := (abs_nonneg _).trans (h.abs_le 0)
  have h1 (z) : e z = 0 ∨ z.re ∉ Icc 0 1 ∧ (∀ j, z.re ∈ Icc (p j false) (p j true)) ∧
      ‖e z‖ ≤ 2 * K * (‖a z‖ + ‖a' z‖) :=
    h.exchangeTerms_eq_zero_or hS h0 hm hB (ha.contDiff.differentiable (by simp) z)
      (ha'.contDiff.differentiable (by simp) z)
  have hcut {q η τ} (hη : IsEdgeCutoff p q η) {z : ℂ} (hz : ∀ j, z.re ∈ Icc (p j false) (p j true))
      (hτ : τ z = 1) (b : ℂ → EuclideanSpace ℂ (Fin d)) : cutStrip η τ b z = b z := by
    ext j
    change (η j z.re * τ z) • b z j = b z j
    rw [hη.eq_one (hz j), hτ, one_mul, one_smul]
  have hcont {q η τ} (hη : IsEdgeCutoff p q η) (hτ : ContDiff ℝ ∞ τ)
      {b : ℂ → EuclideanSpace ℂ (Fin d)} (hb : IsStripTest α β b) :
      Continuous (cutStrip η τ b) ∧ HasCompactSupport (cutStrip η τ b) := by
    refine ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_),
      hb.hasCompactSupport.mono fun z hz h => hz (PiLp.ext fun j => ?_)⟩
    · exact (((hη.contDiff j).continuous.comp continuous_re).mul hτ.continuous).smul
        ((PiLp.continuous_apply 2 _ j).comp hb.contDiff.continuous)
    · change (η j z.re * τ z) • b z j = 0
      rw [h]
      exact smul_zero _
  refine ⟨funext fun z => ?_, fun x hx => hx.norm_le_add (by positivity) (hcont hη hτ ha).1
    (hcont hη hτ ha).2 (hcont hη' hτ' ha').1 (hcont hη' hτ' ha').2 fun z => ?_⟩
  · obtain h2 | ⟨h2, h3, -⟩ := h1 z
    · ext j
      change (η j z.re * τ z) • e z j = e z j
      rw [h2]
      exact smul_zero _
    · exact hcut hη h3 (hτ1 z h2).1 e
  · obtain h2 | ⟨h2, h3, h4⟩ := h1 z
    · rw [h2, norm_zero]
      positivity
    · rwa [hcut hη h3 (hτ1 z h2).1, hcut hη' h3 (hτ1 z h2).2]

end FloerAnalysis
