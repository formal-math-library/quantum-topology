/-
The rim loop of a reducible component of a curve diagram.
-/
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.RoundRim
import Canon.Lemmas.CurveDiagram.Complexity
import Canon.Lemmas.CurveDiagram.PlaneLoop
import Canon.Lemmas.MarkedSurface.NoCircleInArc

/-!
# The rim loop of a reducible component

A component of a curve diagram is reducible when no crossing lies on it and it is the rim of an
embedded closed disc with at most one marked point. This file records what the irreducibility
proofs for concrete diagrams need.

* `CurveDiagram.IsReducibleComponent.exists_rim` : a reducible component gives an embedded disc
  with at most one marked point whose rim lies in the support of the diagram.
* `CurveDiagram.not_isReducibleComponent_of_injOn` : a diagram inside a set on which some
  continuous real function is injective has no reducible component.
* `CurveDiagram.not_isReducibleComponent_of_subset_sphere` : a plane diagram on a round circle
  with two marks inside the circle, or on it, has no reducible component.
-/

open Set Topology ComplementaryLemmas.RoundRim
open scoped Manifold

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P}

/-- A reducible component of a diagram gives an embedded closed disc which holds at most one
marked point and whose rim lies in the support of the diagram. -/
theorem IsReducibleComponent.exists_rim {c : Fin D.nA ⊕ Fin D.nL} (h : D.IsReducibleComponent c) :
    ∃ e : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e ∧ (↑P ∩ range e).Subsingleton ∧
      e '' {z | ‖(z : ℂ)‖ = 1} ⊆ D.support := by
  obtain ⟨-, e, he, hc, hP⟩ := h
  exact ⟨e, he, hP, hc ▸ subset_iUnion (fun c ↦ D.path c '' dom c) c⟩

/-- A diagram none of whose components is reducible has `0` reducible components. -/
theorem reducibleCount_eq_zero (h : ∀ c, ¬ D.IsReducibleComponent c) : D.reducibleCount = 0 := by
  have : IsEmpty {c // D.IsReducibleComponent c} := ⟨fun c ↦ h c.1 c.2⟩
  exact Nat.card_of_isEmpty

/-- A diagram inside a set on which some continuous real function is injective has no reducible
component: the rim of the disc would be a circle embedded in that set, and the function would take
one value at two opposite points of it. -/
theorem not_isReducibleComponent_of_injOn {K : Set S} (hDK : D.support ⊆ K) {φ : S → ℝ}
    (hφ : ContinuousOn φ K) (hinj : InjOn φ K) (c : Fin D.nA ⊕ Fin D.nL) :
    ¬ D.IsReducibleComponent c := fun h ↦ by
  obtain ⟨e, he, -, hrim⟩ := h.exists_rim
  exact MarkedSurface.not_image_unit_circle_subset_of_injOn he.continuous he.injective hφ hinj
    (hrim.trans hDK)

/-- A plane diagram which lies on the circle of radius `r` about `0` and has two marked points
inside that circle, or on it, has no reducible component: a disc with its rim on the circle holds
both marks. -/
theorem not_isReducibleComponent_of_subset_sphere {P : Finset ℂ}
    {D : CurveDiagram 𝓘(ℝ, ℂ) ℂ P} {r : ℝ} (hD : D.support ⊆ Metric.sphere (0 : ℂ) r)
    {p₁ p₂ : ℂ} (h₁ : p₁ ∈ P) (h₂ : p₂ ∈ P) (hne : p₁ ≠ p₂) (hr₁ : ‖p₁‖ ≤ r) (hr₂ : ‖p₂‖ ≤ r)
    (c : Fin D.nA ⊕ Fin D.nL) : ¬ D.IsReducibleComponent c := fun h ↦ by
  obtain ⟨e, he, hone, hrim⟩ := h.exists_rim
  exact hne (hone ⟨h₁, mem_range_of_image_subset_sphere he (hrim.trans hD) hr₁⟩
    ⟨h₂, mem_range_of_image_subset_sphere he (hrim.trans hD) hr₂⟩)

end CurveDiagram
