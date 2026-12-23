/-
The cylinders over closed orbits as a family of holomorphic curves.
-/
import Canon.Lemmas.EmbeddedContact.IndexLimits.MultiplePoints
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitCurve

/-!
# Families of cylinders

## Main result

* `EmbeddedContact.exists_isResolution_cylinderCurrent`: the cylinders over the orbits of an orbit
  set are a family of holomorphic curves without common points.
-/

open FarFloer.Taubes Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {q : Set M →₀ ℕ}
  {L : ℝ}

/-- **The cylinders over closed orbits** as a family of curves. -/
theorem exists_isResolution_cylinderCurrent (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hX : IsTamedStructure α X)
    (hn : IsNondegenerateBelow α L) (hq : IsOrbitSet α q) (hqL : action α q < L) :
    ∃ w, IsResolution α X q q (cylinderCurrent q) w := by
  let F (S : Set (ℝ × M)) : Set M →₀ ℕ := .single (Prod.mk 0 ⁻¹' S) 1
  have h1 (k : ↥(cylinderCurrent q).support) : ∃ w : Parametrisation M, w.IsTamedCurve α X ∧
      w.image = (k : Set (ℝ × M)) ∧ w.HasEnds α (F k) (F k) := by
    obtain ⟨C, hC, h1⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support k.2)
    obtain ⟨w, hw, h2, h3⟩ := exists_isTamedCurve_cylinder hα hX (hq C hC)
    have h4 : F k = .single C 1 := by simp [F, ← h1]
    exact ⟨w, hw, h2.trans h1, h4 ▸ h3⟩
  choose w hw hwi hwe using h1
  have h2 : q = ∑ k : ↥(cylinderCurrent q).support,
      cylinderCurrent q (k : Set (ℝ × M)) • F (k : Set (ℝ × M)) := by
    refine Eq.trans ?_ (Finset.sum_coe_sort (cylinderCurrent q).support
      fun S => cylinderCurrent q S • F S).symm
    change q = (cylinderCurrent q).sum fun S k => k • F S
    rw [cylinderCurrent, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    simp [F]
  exact ⟨w, isResolution_of_isNondegenerateBelow hα he hX hn hqL hqL (fun k => ⟨hw k, hwi k⟩)
    ⟨_, _, hwe, h2, h2⟩⟩

end EmbeddedContact
