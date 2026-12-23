/-
Two forms with the same integral class differ by an exact form that vanishes on the boundary.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ClosedForms
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PeriodForms

/-!
# Forms with the same integral class relative to the boundary

On a compact manifold with boundary the smooth forms with the values of a given integral class
relative to the boundary are those of one coset: two of them differ by the exterior derivative of a
smooth form which vanishes on the vectors tangent to the boundary.

## Main results

* `ComparisonTheorems.FramingNumber.forall_chainIntegral_eq_iff`: the forms with the values of a class.
-/

open AlgebraicTopology Manifold Manifold.DeRhamPeriods Manifold.LocalCohomology Set
open scoped Manifold ContDiff

namespace ComparisonTheorems.FramingNumber

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] {q : ℕ}

/-- The smooth forms that vanish on the vectors tangent to the boundary, as the forms smooth on the
whole manifold with this condition. -/
theorem mem_smoothFormsOn_univ_iff {θ : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ} :
    θ ∈ smoothFormsOn (tangentialZero ((𝓡∂ n).boundary M)) univ q ↔
      IsSmoothForm (𝓡∂ n) θ ∧ ∀ x ∈ (𝓡∂ n).boundary M, ∀ v : Fin q → EuclideanSpace ℝ (Fin n),
        (∀ j, v j 0 = 0) → θ x v = 0 :=
  ⟨fun h => ⟨isSmoothForm_of_forall_contDiffWithinAt fun x => (h x trivial).1,
    fun x => (h x trivial).2⟩, fun h x _ => ⟨h.1.contDiffWithinAt x, h.2 x⟩⟩

variable [T2Space M] [CompactSpace M]

/-- **The forms with the values of an integral class relative to the boundary**: if `η` is one of
them, the others are the sums of `η` and the exterior derivative of a smooth form that vanishes on
the vectors tangent to the boundary. -/
theorem forall_chainIntegral_eq_iff
    {η η' : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {c : relativeCohomology ℤ M ℤ ((𝓡∂ n).boundary M) (q + 1)} (hη : IsSmoothForm (𝓡∂ n) η)
    (h : ∀ (z : SmoothSimplex (𝓡∂ n) M (q + 1) →₀ ℤ)
      (hz : singularChainBoundary M (q + 1) (toSingularChain (q + 1) z) ∈
        singularChainsIn M ((𝓡∂ n).boundary M) (q + 1 - 1)),
      chainIntegral (𝓡∂ n) η z =
        relativeCohomology.evalChain ℤ ℤ (toSingularChain (q + 1) z) hz c) :
    (IsSmoothForm (𝓡∂ n) η' ∧ ∀ (z : SmoothSimplex (𝓡∂ n) M (q + 1) →₀ ℤ)
      (hz : singularChainBoundary M (q + 1) (toSingularChain (q + 1) z) ∈
        singularChainsIn M ((𝓡∂ n).boundary M) (q + 1 - 1)),
      chainIntegral (𝓡∂ n) η' z =
        relativeCohomology.evalChain ℤ ℤ (toSingularChain (q + 1) z) hz c) ↔
      ∃ θ : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm (𝓡∂ n) θ ∧
        (∀ x ∈ (𝓡∂ n).boundary M, ∀ v : Fin q → EuclideanSpace ℝ (Fin n),
          (∀ j, v j 0 = 0) → θ x v = 0) ∧ η' = η + Manifold.extDeriv (𝓡∂ n) θ := by
  have D := isPeriodDetermined_boundary n M
  have hv := integralVanishesOn_tangentialZero (subset_refl ((𝓡∂ n).boundary M))
  have k : η ∈ cocyclesOn (tangentialZero ((𝓡∂ n).boundary M)) univ (q + 1) :=
    ⟨mem_smoothFormsOn_univ_iff.2 ⟨hη, fun x hx v => apply_eq_zero_of_periods hη h hx⟩,
      fun x _ => congrFun (extDeriv_eq_zero_of_periods hη h) x⟩
  refine ⟨fun ⟨hη', h'⟩ => ?_, ?_⟩
  · have k' : η' ∈ cocyclesOn (tangentialZero ((𝓡∂ n).boundary M)) univ (q + 1) :=
      ⟨mem_smoothFormsOn_univ_iff.2 ⟨hη', fun x hx v => apply_eq_zero_of_periods hη' h' hx⟩,
        fun x _ => congrFun (extDeriv_eq_zero_of_periods hη' h') x⟩
    obtain ⟨θ, hθ, hd⟩ := D.mem_coboundariesOn_univ (sub_mem k' k) fun z hz => by
      have e := schainIntegral_add isOpen_univ (sub_mem k' k).1 k.1 (relCycles_le_smoothIn hz).1
        (relCycles_le_smoothIn hz).2
      rw [sub_add_cancel, ← hasPeriods_realClass_iff.2 h' z hz,
        ← hasPeriods_realClass_iff.2 h z hz] at e
      exact right_eq_add.1 e
    exact ⟨θ, (mem_smoothFormsOn_univ_iff.1 hθ).1, (mem_smoothFormsOn_univ_iff.1 hθ).2,
      funext fun x => (add_eq_of_eq_sub' (hd x trivial)).symm⟩
  · rintro ⟨θ, hθ, h0, rfl⟩
    have hθ' := mem_smoothFormsOn_univ_iff.2 ⟨hθ, h0⟩
    refine ⟨hη.add hθ.extDeriv, hasPeriods_realClass_iff.1 fun z hz => ?_⟩
    rw [schainIntegral_add isOpen_univ k.1 (extDeriv_mem_cocyclesOn
        (isStableUnderExtDeriv_tangentialZero subset_rfl fun _ _ => .of_forall fun _ hy => hy)
        isOpen_univ hθ').1 (relCycles_le_smoothIn hz).1 (relCycles_le_smoothIn hz).2,
      schainIntegral_eq_zero_of_mem_coboundariesOn hv isOpen_univ
        (show _ ∈ coboundariesOn _ _ (q + 1) from ⟨θ, hθ', fun _ _ => rfl⟩) hz, add_zero]
    exact hasPeriods_realClass_iff.2 h z hz

end ComparisonTheorems.FramingNumber
