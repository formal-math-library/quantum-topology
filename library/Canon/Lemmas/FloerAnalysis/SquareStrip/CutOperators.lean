/-
Cutting off as an operator on paths.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.EdgeCutoffs

/-!
# Cut-off functions as operators on paths

The functions on a wide strip that cut off near points and behind the edges act on square integrable
paths by symmetric operators.

## Main result

* `FloerAnalysis.exists_cutOperator_of_continuous`, `FloerAnalysis.exists_cutOperator`: the
  operators of cut-off functions.
-/

open MeasureTheory Set
open scoped BoundedContinuousFunction RealInnerProductSpace
open FurtherProofs.InstantonKnot (SquarePaths)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

section Multiplication

variable {A V : Type*} [TopologicalSpace A] [SecondCountableTopology A] [MeasurableSpace A]
  [OpensMeasurableSpace A] {μ : Measure A} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : A →ᵇ V →L[ℝ] V}

/-- Multiplication by symmetric maps is symmetric. -/
private theorem inner_fibreMul (h : ∀ a x y, ⟪M a x, y⟫ = ⟪x, M a y⟫) (f g : Lp V 2 μ) :
    ⟪fibreMul μ 2 M f, g⟫ = ⟪f, fibreMul μ 2 M g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fibreMul (p := 2) M f, coeFn_fibreMul (p := 2) M g] with a h1 h2
  rw [h1, h2, h]

/-- Multiplication by maps with `M² ≤ M`. -/
private theorem norm_fibreMul_sq_le (h : ∀ a x, ‖M a x‖ ^ 2 ≤ ⟪M a x, x⟫) (f : Lp V 2 μ) :
    ‖fibreMul μ 2 M f‖ ^ 2 ≤ ⟪fibreMul μ 2 M f, f⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
  filter_upwards [coeFn_fibreMul (p := 2) M f] with a h1
  rw [h1, real_inner_self_eq_norm_sq]
  exact h a _

end Multiplication

variable {d : ℕ} {α β : ℝ}

/-- Multiplication of the components by real numbers. -/
private def diagonalMap (d : ℕ) :
    (Fin d → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun e := LinearMap.toContinuousLinearMap
        { toFun v := .toLp 2 fun j => e j • v j
          map_add' v w := by ext j; simp
          map_smul' x v := by ext j; simp [mul_left_comm] }
      map_add' e e' := by ext v j; simp [add_mul]
      map_smul' x e := by ext v j; simp [mul_assoc] }

private theorem diagonalMap_apply (e : Fin d → ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    diagonalMap d e v = .toLp 2 fun j => e j • v j := rfl

private theorem inner_diagonalMap (e : Fin d → ℝ) (v w : EuclideanSpace ℂ (Fin d)) :
    ⟪diagonalMap d e v, w⟫ = ⟪v, diagonalMap d e w⟫ := by
  simp only [PiLp.inner_apply, diagonalMap_apply, real_inner_smul_left, real_inner_smul_right]

private theorem norm_diagonalMap_sq_le {e : Fin d → ℝ} (he : ∀ j, e j ∈ Icc (0 : ℝ) 1)
    (v : EuclideanSpace ℂ (Fin d)) : ‖diagonalMap d e v‖ ^ 2 ≤ ⟪diagonalMap d e v, v⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, diagonalMap_apply, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (he j).1
  exact mul_le_of_le_one_left real_inner_self_nonneg (he j).2

/-- The cut-off functions as a bounded continuous function on the strip. -/
private theorem exists_cutField {η : Fin d → ℝ → ℝ} {τ : ℂ → ℝ} (hη : ∀ j, Continuous (η j))
    (hη1 : ∀ j s, η j s ∈ Icc (0 : ℝ) 1) (hτ : Continuous τ) (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) :
    ∃ D : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d),
      ∀ s t, D (s, t) = diagonalMap d fun j => η j s * τ ⟨s, t⟩ := by
  have h1 : Continuous fun x : ℝ × ℝ => fun j => η j x.1 * τ ⟨x.1, x.2⟩ :=
    continuous_pi fun j => ((hη j).comp continuous_fst).mul
      (hτ.comp Complex.equivRealProdCLM.symm.continuous)
  refine ⟨.ofNormedAddCommGroup _ ((diagonalMap d).continuous.comp h1) ‖diagonalMap d‖ fun x => ?_,
    fun _ _ => rfl⟩
  refine ((diagonalMap d).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  have h2 := unitInterval.mul_mem (hη1 j x.1) (hτ1 ⟨x.1, x.2⟩)
  exact (Real.norm_of_nonneg h2.1).trans_le h2.2

/-- **Cutting off** by continuous functions is a symmetric operator on paths. -/
theorem exists_cutOperator_of_continuous {η : Fin d → ℝ → ℝ} {τ : ℂ → ℝ}
    (hη : ∀ j, Continuous (η j)) (hη1 : ∀ j s, η j s ∈ Icc (0 : ℝ) 1) (hτ : Continuous τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) :
    ∃ χ : SquarePaths (IntervalFunctions d α β) →L[ℝ] SquarePaths (IntervalFunctions d α β),
      (∀ x y, ⟪χ x, y⟫ = ⟪x, χ y⟫) ∧ (∀ x, ‖χ x‖ ^ 2 ≤ ⟪χ x, x⟫) ∧
        ∀ a x, IsPlanePath a x → IsPlanePath (cutStrip η τ a) (χ x) := by
  obtain ⟨D, hD⟩ := exists_cutField hη hη1 hτ hτ1
  refine ⟨fibreMul volume 2 (sliceTerm α β D),
    inner_fibreMul fun t => inner_fibreMul fun s x y => ?_,
    norm_fibreMul_sq_le fun t => norm_fibreMul_sq_le fun s x => ?_, fun a x hx => ?_⟩
  · rw [timeSlice_apply, hD, inner_diagonalMap]
  · rw [timeSlice_apply, hD]
    exact norm_diagonalMap_sq_le (fun j => unitInterval.mul_mem (hη1 j s) (hτ1 ⟨s, t⟩)) x
  · filter_upwards [hx, coeFn_fibreMul (p := 2) (sliceTerm α β D) x] with t h1 h2
    rw [h2, sliceTerm_apply]
    filter_upwards [h1, coeFn_fibreMul (p := 2) (timeSlice D t) (x t)] with s h3 h4
    rw [h4, h3, timeSlice_apply, hD, diagonalMap_apply]
    rfl

/-- **Cutting off** is a symmetric operator on paths. -/
theorem exists_cutOperator {p q : Fin d → Bool → ℝ} {η : Fin d → ℝ → ℝ} {δ : ℝ} {Z : Set ℂ}
    {τ : ℂ → ℝ} (hη : IsEdgeCutoff p q η) (hτ : IsPointCutoff δ Z τ) :
    ∃ χ : SquarePaths (IntervalFunctions d α β) →L[ℝ] SquarePaths (IntervalFunctions d α β),
      (∀ x y, ⟪χ x, y⟫ = ⟪x, χ y⟫) ∧ (∀ x, ‖χ x‖ ^ 2 ≤ ⟪χ x, x⟫) ∧
        ∀ a x, IsPlanePath a x → IsPlanePath (cutStrip η τ a) (χ x) :=
  exists_cutOperator_of_continuous (fun j => (hη.contDiff j).continuous) hη.mem_Icc
    hτ.contDiff.continuous hτ.mem_Icc

end FloerAnalysis
