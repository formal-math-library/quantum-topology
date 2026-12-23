/-
Fredholm operators on closed subspaces.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation

/-!
# Restrictions of Fredholm operators

A Fredholm operator that carries a closed subspace `p` to the closure of a subspace `D` restricts to
a Fredholm operator of these spaces if it takes each of its values in `D` on `p`.

## Main results

* `FloerAnalysis.isFredholm_restrict`: restrictions of Fredholm operators are Fredholm operators.
* `FloerAnalysis.continuous_restrict`: restrictions depend continuously on the operator.
-/

open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- Restrictions of operators depend continuously on the operators. -/
theorem continuous_restrict {Θ : Type*} [TopologicalSpace Θ] {L : Θ → X →L[ℝ] Y}
    (hL : Continuous L) {p : Submodule ℝ X} {q : Submodule ℝ Y} (h : ∀ τ, ∀ x ∈ p, L τ x ∈ q) :
    Continuous fun τ => (L τ).restrict (h τ) := by
  refine continuous_iff_continuousAt.2 fun τ => (tendsto_iff_dist_tendsto_zero (α := p →L[ℝ] q)).2
    (squeeze_zero (fun _ => dist_nonneg) (fun σ => ?_)
      (tendsto_iff_dist_tendsto_zero.1 (hL.tendsto τ)))
  rw [dist_eq_norm_sub ((L σ).restrict (h σ)), dist_eq_norm_sub (L σ)]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => (L σ - L τ).le_opNorm x

variable [CompleteSpace X] [CompleteSpace Y]

/-- **A Fredholm operator restricts to a Fredholm operator** from a closed subspace `p` to the
closure of a subspace `D` when it takes each of its values in `D` on `p`. -/
theorem isFredholm_restrict {L : X →L[ℝ] Y} (hL : IsFredholm L) {p : Submodule ℝ X}
    (hp : IsClosed (p : Set X)) {D : Submodule ℝ Y} (h : ∀ x ∈ p, L x ∈ D.topologicalClosure)
    (hD : ∀ x, L x ∈ D → ∃ y ∈ p, L y = L x) : IsFredholm (L.restrict h) := by
  have := hp.completeSpace_coe
  have := D.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨v, hv, -⟩ := hL.exists_isQuasiInverse
  set K := v.comp L - ContinuousLinearMap.id ℝ X
  have hK : IsCompactOperator K := isCompactOperator_sub_of_equiv
    (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 hv)
  obtain ⟨hker, hcl⟩ := semiFredholm_of_norm_le (L.restrict h) (K.comp p.subtypeL)
    (hK.comp_clm _) (C := ‖v‖ + 1) fun x => by
      have h1 : (x : X) = v (L x) - K x := by simp [K]
      calc ‖(x : X)‖ ≤ ‖v (L x)‖ + ‖K x‖ := by
            conv_lhs => rw [h1]
            exact norm_sub_le _ _
        _ ≤ ‖v‖ * ‖L x‖ + ‖K x‖ := by gcongr; exact v.le_opNorm _
        _ ≤ (‖v‖ + 1) * (‖L x‖ + ‖K x‖) := by
            nlinarith [norm_nonneg v, norm_nonneg (L x), norm_nonneg (K x)]
  refine isFredholm_of_semiFredholm hker hcl ?_
  have := hL.finite_coker
  let ψ : D →ₗ[ℝ] D.topologicalClosure ⧸ (L.restrict h).range :=
    (L.restrict h).range.mkQ ∘ₗ Submodule.inclusion D.le_topologicalClosure
  have hψ : LinearMap.ker (L.range.mkQ ∘ₗ D.subtype) ≤ LinearMap.ker ψ := fun y hy => by
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
    obtain ⟨x', hx', h1⟩ := hD x (hx.symm ▸ y.2)
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨x', hx'⟩, Subtype.ext (h1.trans hx)⟩
  have := (LinearMap.quotKerEquivRange (L.range.mkQ ∘ₗ D.subtype)).symm.finiteDimensional
  have : FiniteDimensional ℝ (D ⧸ LinearMap.ker ψ) :=
    Module.Finite.of_surjective _ (Submodule.factor_surjective hψ)
  have : FiniteDimensional ℝ (LinearMap.range ψ) :=
    (LinearMap.quotKerEquivRange ψ).finiteDimensional
  have : IsClosed ((L.restrict h).range : Set D.topologicalClosure) := hcl
  have h1 : DenseRange ψ := (Submodule.mkQ_surjective _).denseRange.comp
    ((denseRange_inclusion_iff D.le_topologicalClosure).2 subset_rfl) (Submodule.continuous_mkQ _)
  have h2 : LinearMap.range ψ = ⊤ := SetLike.coe_injective
    ((LinearMap.range ψ).closed_of_finiteDimensional.closure_eq.symm.trans h1.closure_eq)
  exact ((LinearEquiv.ofEq _ _ h2).trans Submodule.topEquiv).finiteDimensional

end FloerAnalysis
