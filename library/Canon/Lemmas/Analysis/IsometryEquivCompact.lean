/-
Linear isometric equivalences between finite-dimensional spaces: pointwise convergence,
compactness, and the scalars of norm one.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Linear isometric equivalences in finite dimension

* `ContinuousLinearMap.isInducing_coeFn_of_finiteDimensional`: between finite-dimensional spaces
  the operator norm topology is the topology of pointwise convergence.
* `LinearIsometryEquiv.isCompact_range_toContinuousLinearMap`: the linear isometric equivalences
  form a compact set of linear maps.
* `LinearIsometryEquiv.unitSMul`: multiplication by a scalar of norm one.
* `Complex.exists_seq_norm_eq_one_tendsto_one`: complex numbers of norm one, other than `1`,
  that converge to `1`.
-/

open Topology Filter

section Pointwise

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 E]
  [FiniteDimensional 𝕜 F]

/-- Between finite-dimensional spaces the topology of the operator norm on the continuous linear
maps is the topology of pointwise convergence. -/
theorem ContinuousLinearMap.isInducing_coeFn_of_finiteDimensional :
    IsInducing fun (A : E →L[𝕜] F) (x : E) => A x := by
  let Φ : (E →L[𝕜] F) →ₗ[𝕜] E → F :=
    LinearMap.pi fun x => (ContinuousLinearMap.apply 𝕜 F x).toLinearMap
  have hΦ : LinearMap.ker Φ = ⊥ :=
    LinearMap.ker_eq_bot.2 fun A B h => ContinuousLinearMap.ext fun x => congrFun h x
  exact (LinearMap.isClosedEmbedding_of_injective hΦ).isInducing

end Pointwise

namespace LinearIsometryEquiv

section Compact

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- Between finite-dimensional spaces over a locally compact field the linear isometric
equivalences form a compact set of continuous linear maps. -/
theorem isCompact_range_toContinuousLinearMap :
    IsCompact (Set.range fun f : E ≃ₗᵢ[𝕜] F => f.toLinearIsometry.toContinuousLinearMap) := by
  have : ProperSpace (E →L[𝕜] F) := FiniteDimensional.proper 𝕜 (E →L[𝕜] F)
  by_cases h : Module.finrank 𝕜 E = Module.finrank 𝕜 F
  · have hr : (Set.range fun f : E ≃ₗᵢ[𝕜] F => f.toLinearIsometry.toContinuousLinearMap) =
        ⋂ x : E, {A : E →L[𝕜] F | ‖A x‖ = ‖x‖} := by
      ext A
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨f, rfl⟩ x
        exact f.norm_map x
      · intro hA
        have hinj : Function.Injective A.toLinearMap :=
          (injective_iff_map_eq_zero A.toLinearMap).2 fun x hx =>
            norm_eq_zero.1 (by rw [← hA x]; exact norm_eq_zero.2 hx)
        have hbij : Function.Bijective A.toLinearMap :=
          ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hinj⟩
        exact ⟨⟨LinearEquiv.ofBijective A.toLinearMap hbij, hA⟩,
          ContinuousLinearMap.ext fun _ => rfl⟩
    rw [hr]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_iInter fun x => ?_) ?_
    · exact isClosed_eq ((ContinuousLinearMap.apply 𝕜 F x).continuous.norm) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : E →L[𝕜] F)) (r := 1)).subset fun A hA => ?_
      rw [mem_closedBall_zero_iff]
      exact A.opNorm_le_bound zero_le_one fun x => by
        rw [one_mul, Set.mem_iInter.1 hA x]
  · have hr : (Set.range fun f : E ≃ₗᵢ[𝕜] F => f.toLinearIsometry.toContinuousLinearMap) = ∅ := by
      rw [Set.range_eq_empty_iff]
      exact ⟨fun f => h f.toLinearEquiv.finrank_eq⟩
    rw [hr]
    exact isCompact_empty

end Compact

section Scalar

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Multiplication by a scalar of norm one, as a linear isometric equivalence. -/
def unitSMul (z : 𝕜) (hz : ‖z‖ = 1) : E ≃ₗᵢ[𝕜] E where
  toLinearEquiv := LinearEquiv.smulOfNeZero 𝕜 E z (norm_pos_iff.1 (hz ▸ one_pos))
  norm_map' x := by
    show ‖z • x‖ = ‖x‖
    rw [norm_smul, hz, one_mul]

/-- The isometric equivalence `unitSMul z hz` sends `x` to `z • x`. -/
theorem unitSMul_apply (z : 𝕜) (hz : ‖z‖ = 1) (x : E) : unitSMul z hz x = z • x := rfl

end Scalar

end LinearIsometryEquiv

/-- There are complex numbers of norm one other than `1` that converge to `1`. -/
theorem Complex.exists_seq_norm_eq_one_tendsto_one :
    ∃ z : ℕ → ℂ, (∀ n, ‖z n‖ = 1) ∧ (∀ n, z n ≠ 1) ∧ Tendsto z atTop (𝓝 1) := by
  refine ⟨fun n => Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I), fun n => ?_,
    fun n => ?_, ?_⟩
  · exact Complex.norm_exp_ofReal_mul_I _
  · intro h
    have him := congrArg Complex.im h
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have := Real.sin_pos_of_pos_of_le_one hpos hle
    linarith
  · have h0 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.mul_const Complex.I
    have h2 := (Complex.continuous_exp.tendsto 0).comp h0
    rw [Complex.exp_zero] at h2
    exact h2
