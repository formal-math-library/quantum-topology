import Canon.FieldTheory.BVBFV.AbelianBFState
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.Distributional

/-!
# The space of states of abelian BF theory

The states of abelian BF theory are the products of half-densities on the residual fields with the
functionals of the boundary fields that distributional forms on powers of the boundary give.

## Main results

* `BVBFV.isState_iff_exists_current`
-/

open Manifold

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)]

/-- **The space of states** is the tensor product of the space of functionals with distributional
kernels and the line of half-densities: `Ψ` is a state exactly when it is the product of a
half-density `μ` on the residual fields and a formal function `f` whose values at boundary fields
`β₁, …, βₘ` of given kinds are `∫ γ π₁*β₁ ⋯ πₘ*βₘ` for a distributional form `γ` on `N ^ m`. -/
theorem isState_iff_exists_current
    {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ} :
    IsState Ψ ↔
      ∃ μ : GradedBasis V → ℝ, IsHalfDensity μ ∧
        ∃ f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ,
          (∀ (r : List (GradedSpace.ofDegrees V).Point) (m : ℕ)
            (i : Fin m → (boundaryFields P).Index),
            ∃ γ : FormSpace (.pi fun _ : Fin m => 𝓡 n) (Fin m → P.N)
                (∑ k, boundaryDegree (i k)) →L[ℝ] ℂ,
              ∀ β : ∀ k, (boundaryFields P).space (i k),
                f (r.map (fun x => ⟨Sum.inl x.1, x.2⟩) ++
                  List.ofFn fun k => ⟨Sum.inr (i k), β k⟩) = γ (fieldProduct i β)) ∧
          ∀ e, Ψ e = μ e • f := by
  constructor
  · rintro ⟨h, hd⟩
    by_cases h₀ : ∃ e₀, Ψ e₀ ≠ 0
    · obtain ⟨e₀, h₀⟩ := h₀
      obtain ⟨hf, hc⟩ := (isDistributional_iff_exists_current _).1 (hd e₀)
      refine ⟨fun e => |berezinian e₀ e| ^ (1 / 2 : ℝ), fun e e' => ?_, _, hf, hc, h e₀⟩
      refine smul_left_injective ℝ h₀ ?_
      change _ • Ψ e₀ = (_ • _) • Ψ e₀
      rw [smul_assoc, ← h, ← h, ← h]
    · push Not at h₀
      obtain ⟨hf, hc⟩ := (isDistributional_iff_exists_current (P := P) (V := V) 0).1
        isDistributional_zero
      exact ⟨0, fun _ _ => (smul_zero _).symm, _, hf, hc, fun e => by rw [h₀, smul_zero]⟩
  · rintro ⟨μ, hμ, f, hf, hc, hΨ⟩
    refine ⟨fun e e' => ?_, fun e => ?_⟩
    · rw [hΨ, hΨ, hμ e e', smul_assoc]
    · rw [hΨ, ← Complex.coe_smul]
      exact ((isDistributional_iff_exists_current f).2 ⟨hf, hc⟩).smul _

end BVBFV

end
