/-
Equivalence of states is an order.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.ExactChange

/-!
# Reflexivity and transitivity of the equivalence of states

## Main results

* `BVBFV.AreEquivalent.refl`, `BVBFV.AreEquivalent.trans`
* `BVBFV.AreEquivalent.smul_sign`: a global sign does not matter.
* `BVBFV.AreCohomologous.refl`, `BVBFV.AreCohomologous.trans`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {ħ : ℝ}

/-- Every state is equivalent to itself. -/
theorem AreEquivalent.refl (hb : IsOddSymplectic b)
    (Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    AreEquivalent b ħ Ψ Ψ := by
  refine ⟨1, Or.inl rfl, fun _ => 0, ⟨fun _ _ => (smul_zero _).symm, fun _ =>
    isDistributional_zero⟩,
    fun _ _ _ => rfl, fun e => ?_⟩
  rw [one_smul, sub_self]
  simpa using (quantumOperator_smul hb ħ 0 0).symm

/-- Equivalence of states is transitive. -/
theorem AreEquivalent.trans (hb : IsOddSymplectic b)
    {Ψ Ψ' Ψ'' : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (h : AreEquivalent b ħ Ψ Ψ') (h' : AreEquivalent b ħ Ψ' Ψ'') : AreEquivalent b ħ Ψ Ψ'' := by
  obtain ⟨ε, hε, χ, hχ, hdeg, heq⟩ := h
  obtain ⟨ε', hε', χ', hχ', hdeg', heq'⟩ := h'
  refine ⟨ε' * ε, ?_, fun e => χ' e + ε' • χ e, ⟨fun e e' => ?_, fun e => ?_⟩, fun e l hl => ?_,
    fun e => ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  · show χ' e' + ε' • χ e' = _ • (χ' e + ε' • χ e)
    rw [hχ.1 e e', hχ'.1 e e', smul_add, smul_comm ε']
  · exact (hχ'.2 e).add ((hχ.2 e).smul ε')
  · show χ' e l + ε' * χ e l = 0
    rw [hdeg e l hl, hdeg' e l hl, mul_zero, add_zero]
  · show Ψ'' e - (ε' * ε) • Ψ e = _
    rw [quantumOperator_add hb, quantumOperator_smul hb, ← heq, ← heq']
    module

/-- A global sign of the second state does not matter. -/
theorem AreEquivalent.smul_sign (hb : IsOddSymplectic b)
    {Ψ Ψ' : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (h : AreEquivalent b ħ Ψ Ψ') {δ : ℂ} (hδ : δ = 1 ∨ δ = -1) :
    AreEquivalent b ħ Ψ fun e => δ • Ψ' e := by
  obtain ⟨ε, hε, χ, hχ, hdeg, heq⟩ := h
  refine ⟨δ * ε, ?_, fun e => δ • χ e, ⟨fun e e' => ?_, fun e => (hχ.2 e).smul δ⟩,
    fun e => (hdeg e).smul δ, fun e => ?_⟩
  · rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  · show δ • χ e' = _ • δ • χ e
    rw [hχ.1 e e', smul_comm]
  · show δ • Ψ' e - (δ * ε) • Ψ e = _
    rw [mul_smul, ← smul_sub, heq e, quantumOperator_smul hb]

/-- Every half-density is cohomologous to itself. -/
theorem AreCohomologous.refl (hb : IsOddSymplectic b)
    (Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    AreCohomologous b ħ Ψ Ψ := by
  refine ⟨fun _ => 0, fun _ _ => (smul_zero _).symm, fun _ => ⟨(isRegular_iff _).2
    ⟨Submodule.zero_mem _, hasKernels_zero⟩, fun _ _ => rfl⟩, fun e => ?_⟩
  rw [sub_self]
  simpa using (quantumOperator_smul hb ħ 0 0).symm

/-- To be cohomologous is transitive. -/
theorem AreCohomologous.trans (hb : IsOddSymplectic b)
    {Ψ Ψ' Ψ'' : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (h : AreCohomologous b ħ Ψ Ψ') (h' : AreCohomologous b ħ Ψ' Ψ'') :
    AreCohomologous b ħ Ψ Ψ'' := by
  obtain ⟨χ, hχ, hreg, heq⟩ := h
  obtain ⟨χ', hχ', hreg', heq'⟩ := h'
  refine ⟨fun e => χ' e + χ e, fun e e' => ?_, fun e => ⟨(isRegular_iff _).2
    ⟨Submodule.add_mem _ (hreg' e).1.1 (hreg e).1.1, ((isRegular_iff _).1 (hreg' e).1).2.add
      ((isRegular_iff _).1 (hreg e).1).2⟩, (hreg' e).2.add (hreg e).2⟩, fun e => ?_⟩
  · show χ' e' + χ e' = _ • (χ' e + χ e)
    rw [hχ e e', hχ' e e', smul_add]
  · rw [quantumOperator_add hb, ← heq, ← heq', sub_add_sub_cancel]

end BVBFV
