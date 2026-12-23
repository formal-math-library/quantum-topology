import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace

/-!
# The Killing form and two real forms of `𝔰𝔩_n`

The Killing form of the Lie algebra of traceless `n × n` matrices over a field is `2 n` times the
trace form. The real matrices and the skew-Hermitian ones are real forms of `𝔰𝔩_n(ℂ)`.

## Main results

* `ComplementaryLemmas.killingForm_sl`: `B(x, y) = 2 n tr (x y)` on `𝔰𝔩_n`.
* `ComplementaryLemmas.slReal`, `ComplementaryLemmas.slSkew`: the real forms `𝔰𝔩_n(ℝ)` and `𝔰𝔲(n)` of `𝔰𝔩_n(ℂ)`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra.SpecialLinear

namespace ComplementaryLemmas

variable {n K : Type*} [DecidableEq n] [Fintype n]

/-- The commutators with two matrices compose to an operator of trace
`2 n tr (x y) - 2 tr x tr y`. -/
theorem trace_commutator_comp [CommRing K] (x y : Matrix n n K) :
    LinearMap.trace K _ (LieAlgebra.ad K (Matrix n n K) x ∘ₗ LieAlgebra.ad K (Matrix n n K) y) =
      2 * Fintype.card n * (x * y).trace - 2 * x.trace * y.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Matrix.stdBasis K n n), Matrix.trace]
  have key : ∀ i j : n,
      (LieAlgebra.ad K (Matrix n n K) x ∘ₗ LieAlgebra.ad K (Matrix n n K) y)
        (Matrix.single i j 1) i j =
          (x * y) i i + (y * x) j j - x i i * y j j - y i i * x j j := fun i j ↦ by
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, Ring.lie_def]
    simp [Matrix.mul_apply, Matrix.single, Finset.sum_ite_eq, ite_and, mul_sub, sub_mul]
    ring
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_prod_type,
    Matrix.stdBasis_eq_single]
  simp only [show ∀ (M : Matrix n n K) i j, (Matrix.stdBasis K n n).repr M (i, j) = M i j from
      fun M i j ↦ by simp [Matrix.stdBasis], key, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hxy : (y * x).trace = (x * y).trace := Matrix.trace_mul_comm y x
  simp only [Matrix.trace, Matrix.diag_apply] at hxy ⊢
  linear_combination (Fintype.card n : K) * hxy

/-- The Killing form of `𝔰𝔩_n` is `2 n` times the trace form. -/
theorem killingForm_sl [Field K] (x y : sl n K) :
    killingForm K (sl n K) x y =
      2 * Fintype.card n * ((x : Matrix n n K) * (y : Matrix n n K)).trace := by
  have hx : (x : Matrix n n K).trace = 0 := x.2
  have h := trace_commutator_comp (x : Matrix n n K) (y : Matrix n n K)
  rw [hx, mul_zero, zero_mul, sub_zero] at h
  rw [killingForm_apply_apply, ← h]
  exact LinearMap.trace_restrict_eq_of_forall_mem (sl n K).toSubmodule
    (LieAlgebra.ad K (Matrix n n K) x ∘ₗ LieAlgebra.ad K (Matrix n n K) y) fun z =>
      LieAlgebra.matrix_trace_commutator_zero n K _ _

open Matrix

/-- The real matrices in `𝔰𝔩_n(ℂ)`, the Lie algebra `𝔰𝔩_n(ℝ)` of `SL_n(ℝ)`. -/
def slReal (n : Type*) [DecidableEq n] [Fintype n] : Submodule ℝ (sl n ℂ) where
  carrier := {A | ∀ i j, ((A : Matrix n n ℂ) i j).im = 0}
  add_mem' {A B} hA hB i j := by
    change ((A : Matrix n n ℂ) i j + (B : Matrix n n ℂ) i j).im = 0
    rw [Complex.add_im, hA, hB, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c A hA i j := by
    change (c • (A : Matrix n n ℂ) i j).im = 0
    rw [Complex.smul_im, hA, smul_zero]

theorem mem_slReal_iff (A : sl n ℂ) : A ∈ slReal n ↔ ∀ i j, ((A : Matrix n n ℂ) i j).im = 0 :=
  Iff.rfl

/-- The real matrices in `𝔰𝔩_n(ℂ)` are closed under the commutator. -/
theorem lie_mem_slReal {A B : sl n ℂ} (hA : A ∈ slReal n) (hB : B ∈ slReal n) :
    ⁅A, B⁆ ∈ slReal n := fun i j => by
  change (((A : Matrix n n ℂ) * B - (B : Matrix n n ℂ) * A) i j).im = 0
  rw [mem_slReal_iff] at hA hB
  simp [Matrix.mul_apply, Complex.im_sum, hA, hB]

/-- Every traceless complex matrix is `X + iY` with traceless real matrices `X` and `Y`. -/
theorem span_slReal_eq_top : Submodule.span ℂ (slReal n : Set (sl n ℂ)) = ⊤ := by
  refine eq_top_iff.2 fun A _ => ?_
  have hA : (A : Matrix n n ℂ).trace = 0 := A.2
  have hf : ∀ f : ℂ →ₗ[ℝ] ℝ, (A : Matrix n n ℂ).map (fun z => (f z : ℂ)) ∈ sl n ℂ := fun f => by
    have h := congrArg f hA
    rw [Matrix.trace, map_sum, map_zero] at h
    change Matrix.trace _ = 0
    rw [Matrix.trace]
    simp only [diag_apply, map_apply] at h ⊢
    exact_mod_cast h
  have h : (⟨_, hf Complex.reLm⟩ : sl n ℂ) + Complex.I • (⟨_, hf Complex.imLm⟩ : sl n ℂ) = A := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    change (((A : Matrix n n ℂ) i j).re : ℂ) + Complex.I * (((A : Matrix n n ℂ) i j).im : ℂ) = _
    rw [mul_comm]
    exact Complex.re_add_im _
  rw [← h]
  exact add_mem (Submodule.subset_span fun _ _ => Complex.ofReal_im _)
    (Submodule.smul_mem _ _ (Submodule.subset_span fun _ _ => Complex.ofReal_im _))

/-- The skew-Hermitian matrices in `𝔰𝔩_n(ℂ)`, the Lie algebra `𝔰𝔲(n)` of the compact group
`SU(n)`. -/
def slSkew (n : Type*) [DecidableEq n] [Fintype n] : Submodule ℝ (sl n ℂ) where
  carrier := {A | (A : Matrix n n ℂ)ᴴ = -(A : Matrix n n ℂ)}
  add_mem' {A B} hA hB := by
    change ((A : Matrix n n ℂ) + (B : Matrix n n ℂ))ᴴ = -((A : Matrix n n ℂ) + B)
    rw [conjTranspose_add, hA, hB, neg_add]
  zero_mem' := by
    change (0 : Matrix n n ℂ)ᴴ = -0
    rw [conjTranspose_zero, neg_zero]
  smul_mem' c A hA := by
    change (c • (A : Matrix n n ℂ))ᴴ = -(c • (A : Matrix n n ℂ))
    rw [conjTranspose_smul, hA, star_trivial, smul_neg]

/-- The skew-Hermitian matrices in `𝔰𝔩_n(ℂ)` are closed under the commutator. -/
theorem lie_mem_slSkew {A B : sl n ℂ} (hA : A ∈ slSkew n) (hB : B ∈ slSkew n) :
    ⁅A, B⁆ ∈ slSkew n := by
  change ((A : Matrix n n ℂ) * (B : Matrix n n ℂ) - (B : Matrix n n ℂ) * (A : Matrix n n ℂ))ᴴ =
    -((A : Matrix n n ℂ) * (B : Matrix n n ℂ) - (B : Matrix n n ℂ) * (A : Matrix n n ℂ))
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA, hB, neg_mul_neg, neg_mul_neg,
    neg_sub]

/-- Every traceless complex matrix is `X + iY` with traceless skew-Hermitian matrices `X`, `Y`. -/
theorem span_slSkew_eq_top : Submodule.span ℂ (slSkew n : Set (sl n ℂ)) = ⊤ := by
  refine eq_top_iff.2 fun A _ => ?_
  have hA : (A : Matrix n n ℂ)ᴴ ∈ sl n ℂ := by
    have h : (A : Matrix n n ℂ).trace = 0 := A.2
    change Matrix.trace _ = 0
    rw [trace_conjTranspose, h, star_zero]
  let A' : sl n ℂ := ⟨_, hA⟩
  have h1 : A - A' ∈ slSkew n := by
    change ((A : Matrix n n ℂ) - (A : Matrix n n ℂ)ᴴ)ᴴ = -((A : Matrix n n ℂ) - Aᴴ)
    rw [conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]
  have h2 : Complex.I • (A + A') ∈ slSkew n := by
    change (Complex.I • ((A : Matrix n n ℂ) + (A : Matrix n n ℂ)ᴴ))ᴴ =
      -(Complex.I • ((A : Matrix n n ℂ) + Aᴴ))
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm,
      Complex.star_def, Complex.conj_I, neg_smul]
  have h3 : A = (2⁻¹ : ℂ) • (A - A') + (-Complex.I * 2⁻¹) • Complex.I • (A + A') := by
    rw [smul_smul, show -Complex.I * 2⁻¹ * Complex.I = 2⁻¹ by
      linear_combination (-2⁻¹ : ℂ) * Complex.I_mul_I]
    module
  rw [h3]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span h1))
    (Submodule.smul_mem _ _ (Submodule.subset_span h2))

end ComplementaryLemmas
