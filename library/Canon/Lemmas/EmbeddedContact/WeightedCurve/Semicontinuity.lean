/-
The multiplicity of a holomorphic current is upper semicontinuous.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation

/-!
# Multiplicities near a point

The components of a holomorphic current are closed. So near a point there are only the components
through it.

## Main result

* `EmbeddedContact.IsTamedCurrent.eventually_currentWeight_le`
-/

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- The multiplicity of a current near a point is at most that at the point. -/
theorem IsTamedCurrent.eventually_currentWeight_le {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    (hα : Manifold3.IsContactForm o α) {p m : Set M →₀ ℕ}
    {𝒞 : Set (ℝ × M) →₀ ℕ} (h : IsTamedCurrent α X p m 𝒞) (x : ℝ × M) :
    ∀ᶠ y in 𝓝 x, currentWeight 𝒞 y ≤ currentWeight 𝒞 x := by
  classical
  obtain ⟨u, P, N, hu, -⟩ := h
  have h1 : ∀ᶠ y in 𝓝 x, ∀ S ∈ 𝒞.support, y ∈ S → x ∈ S := by
    refine (Finset.eventually_all _).2 fun S hS => ?_
    obtain ⟨h2, h3, -⟩ := hu ⟨S, hS⟩
    have h4 := h2.isClosed_image hα
    rw [h3] at h4
    by_cases hx : x ∈ S
    · exact .of_forall fun _ _ => hx
    · filter_upwards [h4.isOpen_compl.mem_nhds hx] with y hy hyS using absurd hyS hy
  filter_upwards [h1] with y hy
  refine Finset.sum_le_sum_of_subset fun S hS => ?_
  rw [Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, hy S hS.1 hS.2⟩

end EmbeddedContact
