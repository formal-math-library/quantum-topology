/-
Fredholm operators between Banach spaces from an estimate on the operator and one on the
annihilator of its range.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Fredholm operators from estimates on the annihilator of the range

For a bounded operator between Banach spaces with an estimate up to a compact term, the cokernel
injects in its bidual, and the dual of the cokernel in the annihilator of the range.  So when the
norm of the annihilator is bounded by a compact operator, the operator is Fredholm.  No inner
product is needed, which suits spaces of `L²` classes of values in a normed space.

## Main results

* `NahmPole.isFredholm_of_annihilator_estimate`: the criterion.
-/

open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace NahmPole

variable {𝕜 X Y Z Z' : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [NormedAddCommGroup Z'] [NormedSpace 𝕜 Z']

/-- **The criterion.**  A bounded operator between Banach spaces with an estimate up to a compact
term, such that a compact operator bounds the norm of the functionals vanishing on its range, is
Fredholm. -/
theorem isFredholm_of_annihilator_estimate (D : X →L[𝕜] Y) (K : X →L[𝕜] Z)
    (hK : IsCompactOperator K) {C : ℝ} (h : ∀ x, ‖x‖ ≤ C * (‖D x‖ + ‖K x‖))
    (A : Submodule 𝕜 (StrongDual 𝕜 Y)) (hA : ∀ ℓ, ℓ ∈ A ↔ ℓ.comp D = 0) (K' : A →L[𝕜] Z')
    (hK' : IsCompactOperator K') {C' : ℝ} (h' : ∀ ℓ : A, ‖ℓ‖ ≤ C' * ‖K' ℓ‖) :
    IsFredholm D := by
  obtain ⟨hker, hclosed⟩ := FloerAnalysis.semiFredholm_of_norm_le D K hK h
  have hAker : A = (ContinuousLinearMap.precomp 𝕜 D).ker := by
    ext ℓ; exact hA ℓ
  have : CompleteSpace A := by
    rw [hAker]; exact (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
  have hfin : FiniteDimensional 𝕜 A := by
    obtain ⟨hfin, -⟩ := FloerAnalysis.semiFredholm_of_norm_le (𝕜 := 𝕜) (X := A) (Y := A)
      (0 : A →L[𝕜] A) K' hK' (C := C') fun ℓ => by
      convert h' ℓ using 2; simp
    have hker0 : (0 : A →L[𝕜] A).ker = ⊤ := LinearMap.ker_zero
    rw [hker0] at hfin
    exact Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := A))
  have : IsClosed (D.range : Set Y) := hclosed
  have hdual : FiniteDimensional 𝕜 (StrongDual 𝕜 (Y ⧸ D.range)) := by
    let π : StrongDual 𝕜 (Y ⧸ D.range) →L[𝕜] StrongDual 𝕜 Y :=
      ContinuousLinearMap.precomp 𝕜 D.range.mkQL
    have hmem : ∀ φ, π φ ∈ A := fun φ => (hA _).2 <| by
      ext x
      have : D.range.mkQ (D x) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
      simpa [π] using congrArg φ this
    let π' : StrongDual 𝕜 (Y ⧸ D.range) →ₗ[𝕜] A :=
      LinearMap.codRestrict A (π : StrongDual 𝕜 (Y ⧸ D.range) →ₗ[𝕜] StrongDual 𝕜 Y) hmem
    refine FiniteDimensional.of_injective (K := 𝕜) (V₂ := A) π' fun φ ψ he => ?_
    ext q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congrArg (fun ℓ : A => (ℓ : StrongDual 𝕜 Y) y) he
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 (Y ⧸ D.range))) :=
    Module.Finite.equiv LinearMap.toContinuousLinearMap
  refine FloerAnalysis.isFredholm_of_semiFredholm hker hclosed ?_
  let ι : (Y ⧸ D.range) →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 (Y ⧸ D.range)) :=
    NormedSpace.inclusionInDoubleDualLi 𝕜
  exact FiniteDimensional.of_injective (K := 𝕜)
    (V₂ := StrongDual 𝕜 (StrongDual 𝕜 (Y ⧸ D.range)))
    ι.toLinearMap ι.injective

end NahmPole
