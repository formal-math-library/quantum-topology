import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.PerfectTransforms
import Canon.FurtherTheorems.PerfectStacks.PerfectComplexes.Statements

/-!
# Perfect complexes on a product are functors: proof

* `FurtherTheorems.PerfectStacks.perf_product_linearFunctors_proved`: for a smooth and proper perfect
  stack `X` and a perfect stack `X'`, integral transforms are an equivalence from the perfect
  complexes on `X ×_k X'` to the exact linear functors from those on `X` to those on `X'`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open FurtherTheorems.IntegralTransforms
open FurtherTheory.SimplicialModules

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k]

/-- **Perfect complexes on a product are functors**, proved.

Route: as in the source, the result for perfect complexes comes from the one for all sheaves, by
smoothness and properness.  That the transform of all sheaves is an equivalence onto the
colimit-preserving linear functors is
`FurtherTheorems.PerfectStacks.isEquivalence_of_restricted_kernelTransform`.  Properness gives
free generators with perfect values
(`FurtherTheorems.IntegralTransforms.exists_free_generators_of_isSmoothProper`), and smoothness makes
the identity functor compact
(`FurtherTheorems.IntegralTransforms.exists_isCardinalCompact_id_of_isSmoothProper`).  Departure: the
source deduces the equivalence from the duality of perfect complexes over perfect modules; here
colimit-preserving linear functors are restricted to the perfect complexes
(`FurtherTheorems.IntegralTransforms.restriction_of_isSmoothProper`), and the perfect complexes on the
product are found to be the compact functors
(`FurtherTheorems.PerfectStacks.isEquivalence_of_isPerfectTransform`). -/
theorem perf_product_linearFunctors_proved {X X' : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X ∧ IsSmoothProper X)
    (hX' : IsDerivedStack X'.obj ∧ IsPerfectQC X') :
    (∃ Φ Ψ, IsPerfectTransform (toPoint X) (toPoint X') Φ Ψ) ∧
      ∀ Φ Ψ, IsPerfectTransform (toPoint X) (toPoint X') Φ Ψ →
        InfinityCat.IsEquivalence Ψ := by
  refine ⟨?_, fun _ _ => isEquivalence_of_isPerfectTransform hX hX'.2⟩
  have hpt := FurtherTheory.isPerfectQC_point k
  have hf := isPerfectMorphism_of_isPerfectQC hX.2.1 hpt (toPoint X)
  obtain ⟨Φ₀, T, Φ, hΦ₀, hT, hΦ⟩ := exists_restricted_kernelTransform hf (toPoint X')
  obtain ⟨S, hS⟩ := exists_isModuleInclusion (toPoint X)
  obtain ⟨R, Ψ, hR, hΨ⟩ := exists_isRestrictedFamily_perfKernels hS (isDualisable_transform hX hX'.2
    hS (isEquivalence_of_restricted_kernelTransform hf hpt.1 hΦ₀ hT hΦ))
  exact ⟨Φ, Ψ, ⟨Φ₀, T, hΦ₀, hT, hΦ⟩, S, R, hS, hR, hΨ⟩

end FurtherTheorems.PerfectStacks
