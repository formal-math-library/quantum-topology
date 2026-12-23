import Canon.Lemmas.FurtherTheorems.DualSurface.Components
import Canon.Lemmas.FurtherTheorems.DualSurface.Submanifold
import Canon.Manifold3.ThurstonSeminorm.Proofs.SeminormExists
import Canon.FurtherTheorems.DualSurface.Statements

/-!
# The null space of the Thurston seminorm: proof

## Main result

* `FurtherTheorems.DualSurface.preimage_zero_thurstonSeminorm_eq_span_proved`
-/

open Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.DualSurface

/-- A class has Thurston norm zero exactly when it is dual to a properly embedded surface all of
whose components have non-negative Euler characteristic. -/
theorem thurstonNormOfHom_eq_zero_iff {M : Type} [TopologicalSpace M] {x₀ : M}
    {φ : IntegralFirstCohomology M x₀} :
    thurstonNormOfHom φ = 0 ↔ ∃ S : Set M, IsProperDual φ S ∧
      ∀ s : S, 0 ≤ AlgebraicTopology.eulerCharacteristic (connectedComponent s) := by
  have h0 : thurstonNormOfHom φ = 0 ↔ ∃ S : Set M, IsDualSurface φ S ∧ Surface.HasChiMinus S 0 := by
    simp [thurstonNormOfHom, ENat.iInf_eq_zero, and_comm]
  rw [h0]
  refine exists_congr fun S => ⟨fun ⟨hd, h⟩ => ?_, fun ⟨⟨hc, _, hd⟩, h⟩ => ?_⟩
  · exact ⟨⟨⟨0, h⟩, isProperSubmanifold_of_isDualSurface hd h, hd⟩, (hasChiMinus_zero_iff.1 h).2⟩
  · exact ⟨hd, hasChiMinus_zero_iff.2 ⟨hc, h⟩⟩

/-- **The null space of the Thurston seminorm.**

Route: Thurston's argument. The seminorm and its null space come from
`Manifold3.existsUnique_thurstonSeminorm_proved`: the null space is cut out by finitely many
integral functionals, so it is spanned by integral classes of norm zero. The least complexity is
attained, and complexity zero means that no component has negative Euler characteristic
(`FurtherTheorems.DualSurface.hasChiMinus_zero_iff`). A dual surface is properly embedded by its
product neighbourhood (`FurtherTheorems.DualSurface.isProperSubmanifold_of_isDualSurface`). -/
theorem preimage_zero_thurstonSeminorm_eq_span_proved
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M) :
    ∃ p : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm q → q = p) ∧
      p ⁻¹' {0} = Submodule.span ℝ {v | ∃ (φ : IntegralFirstCohomology M x₀) (S : Set M),
        v = realClass φ ∧ IsProperDual φ S ∧
          ∀ s : S, 0 ≤ AlgebraicTopology.eulerCharacteristic (connectedComponent s)} := by
  obtain ⟨-, -, -, p, hp, huniq, -, hzero, -⟩ := existsUnique_thurstonSeminorm_proved o x₀
  refine ⟨p, hp, huniq, ?_⟩
  rw [hzero]
  congr 2
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, thurstonNormOfHom_eq_zero_iff]
  exact ⟨fun ⟨φ, ⟨S, hS⟩, h⟩ => ⟨φ, S, h.symm, hS⟩, fun ⟨φ, S, h, hS⟩ => ⟨φ, ⟨S, hS⟩, h.symm⟩⟩

end FurtherTheorems.DualSurface
