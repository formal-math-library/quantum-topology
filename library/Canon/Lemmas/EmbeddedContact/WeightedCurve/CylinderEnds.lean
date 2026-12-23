/-
Currents that consist of cylinders have the same ends in both directions.
-/
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.EmbeddedContact.Local.Image
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitCurve

/-!
# The ends of cylinders

A holomorphic curve whose image is the cylinder over a closed orbit has this orbit at both ends.  So
a current that consists of such cylinders goes from an orbit set to the same one.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.hasEnds_of_image_eq`: the ends of a cylinder.
* `EmbeddedContact.IsTamedCurrent.eq_of_forall_cylinder`: currents that consist of cylinders.
-/

open Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × FarFloer.Taubes.Space →L[ℝ] ℝ × FarFloer.Taubes.Space}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **A curve whose image is a cylinder** over a closed orbit has this orbit at both ends. -/
theorem Parametrisation.IsTamedCurve.hasEnds_of_image_eq (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) {u : Parametrisation M} (hu : u.IsTamedCurve α X) {C : Set M}
    (hC : C ∈ reebOrbits α) (h : u.image = univ ×ˢ C) :
    u.HasEnds α (.single C 1) (.single C 1) := by
  obtain ⟨w, hw, hwC, he⟩ := exists_isTamedCurve_cylinder hα hX hC
  obtain ⟨φ, hφ⟩ := hw.exists_isReparametrisation hX.toIsInvariantStructure hu (hwC.trans h.symm)
  exact hφ.hasEnds he

/-- **A current that consists of cylinders** has the same orbit sets at both ends. -/
theorem IsTamedCurrent.eq_of_forall_cylinder (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} (h : IsTamedCurrent α X p m 𝒞)
    (hC : ∀ S ∈ 𝒞.support, ∃ C ∈ reebOrbits α, S = univ ×ˢ C) : p = m := by
  obtain ⟨u, P, N, hu, rfl, rfl⟩ := h
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨h₁, h₂, h₃⟩ := hu k
  obtain ⟨C, hC, h₄⟩ := hC k k.2
  have h₅ := h₃.unique (h₁.hasEnds_of_image_eq hα hX hC (h₂.trans h₄))
  rw [h₅.1, h₅.2]

end EmbeddedContact
