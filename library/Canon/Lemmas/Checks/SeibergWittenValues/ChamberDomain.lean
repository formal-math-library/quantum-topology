import Canon.SeibergWitten.Chamber

/-!
# Where the chambers are not empty

The chambers of `SeibergWitten.chamber` are based at a form `η₀` of the wall and named by a form `μ`
for which `η₀ + μ` is off the wall. For any other pair both chambers are empty.

## Main results

* `Checks.ChamberDomain.chamber_nonempty_iff`
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

namespace Checks.ChamberDomain

open SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **Where the chambers live.** One of the two chambers named by the base point `η₀` and the form
`μ` has an element exactly when `η₀` lies on the wall, being a closed form which is not a restricted
perturbation, and `η₀ + μ` does not, being a restricted perturbation. -/
theorem chamber_nonempty_iff (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ) (μ η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (∃ s, (chamber he u k μ η₀ s).Nonempty) ↔
      η₀ ∈ closedTwoForms he k \ restrictedPerturbations he u k ∧
        η₀ + μ ∈ restrictedPerturbations he u k := by
  refine ⟨fun ⟨_, _, h, h', h'', _⟩ => ⟨⟨h, h'⟩, h''⟩, fun ⟨⟨h, h'⟩, h''⟩ =>
    ⟨1, η₀ + μ, h, h', h'', h'', iff_of_true (.single fun s _ => ?_) rfl⟩⟩
  rwa [← add_smul, sub_add_cancel, one_smul]

end Checks.ChamberDomain
