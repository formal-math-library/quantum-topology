/-
The double cover of the 3-sphere branched along a link is unique.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.BranchedCover.UniqueSimplyConnected
import Canon.Lemmas.Knot.IsotopyExtensionSphere

/-!
# The branched double cover of a link

The 3-sphere is simply connected, so the character of a double covering branched along a link is
determined by its value on the meridians, and the covering is unique even when the group of the
link has several homomorphisms to the group with two elements.

## Main results

* `FloerAnalysis.BDC.exists_homeomorph_of_isDoubleBranchedCover_link`: two double covers branched
  along the same link are homeomorphic over the sphere.
* `FloerAnalysis.BDC.nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic`: the covering
  spaces of isotopic links are homeomorphic.
-/

open scoped Manifold
open Metric Manifold3

namespace FloerAnalysis.BDC

variable {k : ℕ} {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {p' : M' → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Two double covers of the 3-sphere branched along the same link with at least one component
are related by a homeomorphism over the sphere. -/
theorem exists_homeomorph_of_isDoubleBranchedCover_link (hk : 1 ≤ k)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (h : IsDoubleBranchedCover p L.carrier) (h' : IsDoubleBranchedCover p' L.carrier) :
    ∃ φ : M ≃ₜ M', ∀ y, p' (φ y) = p y := by
  have : PathConnectedSpace ↥(L.carrierᶜ) := L.pathConnectedSpace_complement_sphere
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyPathConnectedSpace ↥(L.carrierᶜ) :=
    L.isClosed_carrier.isOpen_compl.locallyPathConnectedSpace
  exact BranchedCover.exists_homeomorph_of_simplyConnected h h'
    ⟨L ⟨0, hk⟩ 0, Set.mem_iUnion.2 ⟨⟨0, hk⟩, 0, rfl⟩⟩ L.isClosed_carrier.isCompact

/-- The covering spaces of double covers branched along isotopic links of the 3-sphere are
homeomorphic. -/
theorem nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic (hk : 1 ≤ k)
    {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} (hLL' : L.IsotopicB L')
    (h : IsDoubleBranchedCover p L.carrier) (h' : IsDoubleBranchedCover p' L'.carrier) :
    Nonempty (M ≃ₜ M') := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨φ, hφ⟩ := hLL'.coarseEquivalent_carrier_sphere
  have h1 := BranchedCover.isDoubleBranchedCover_homeomorph_comp h φ
  rw [hφ] at h1
  obtain ⟨ψ, -⟩ := exists_homeomorph_of_isDoubleBranchedCover_link hk L' h1 h'
  exact ⟨ψ⟩

end FloerAnalysis.BDC
