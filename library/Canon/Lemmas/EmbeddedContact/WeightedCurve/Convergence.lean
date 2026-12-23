/-
Convergence of almost complex structures on the product of a contact three-manifold with the line.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Structure

/-!
# Convergence of tamed structures

A sequence of contact forms with tamed almost complex structures may change less and less along the
sequence, as when a structure is made flat in thinner and thinner tubes about closed orbits.

## Main definitions

* `EmbeddedContact.TendstoStructure α X α' X'`: the pairs of `α' n` and `X' n` tend to `α` and `X`.
-/

universe u

open scoped Manifold ContDiff
open Filter FarFloer.Taubes

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (X : M → ℝ × Space →L[ℝ] ℝ × Space)

/-- The forms `α' n`, their derivatives and the almost complex structures `X' n` tend to those of
`α` and `X`, and the structures `X' n` have one Lipschitz constant on compact sets. -/
structure TendstoStructure (α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space) : Prop where
  tendsto_form (x₀ : M) : TendstoLocallyUniformlyOn
    (fun n => Manifold.formInChartB (𝓡 3) x₀ (α' n)) (Manifold.formInChartB (𝓡 3) x₀ α) atTop
    (extChartAt (𝓡 3) x₀).target
  tendsto_extDeriv (x₀ : M) : TendstoLocallyUniformlyOn
    (fun n => Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) (α' n)))
    (Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) α)) atTop
    (extChartAt (𝓡 3) x₀).target
  tendsto_structure (x₀ : M) : TendstoLocallyUniformlyOn (fun n => chartStructure (X' n) x₀)
    (chartStructure X x₀) atTop (extChartAt (𝓡 3) x₀).target
  exists_lipschitzOnWith (x₀ : M) (K : Set Space) : IsCompact K → K ⊆ (extChartAt (𝓡 3) x₀).target →
    ∃ C, ∀ n, LipschitzOnWith C (chartStructure (X' n) x₀) K

end EmbeddedContact
