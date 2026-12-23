/-
The part of a cut manifold over the surface.
-/
import Canon.Lemmas.Manifold3.CutAlongSurface
import Canon.Manifold3.CutAlongSurface
import Canon.Manifold3.Incompressible
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# The two sheets of a cut over the surface

A manifold cut along a surface covers the surface twice. Hence the part over an incompressible
surface is incompressible in the cut manifold.

## Main results

* `SkeinStructure.Guts.isPi1Injective_preimage`
-/

open Set Filter Topology Manifold3

namespace SkeinStructure.Guts

variable {M X : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X] {S : Set M}
  {π : X → M}

/-- The part of a cut manifold over a surface injective on fundamental groups is injective on
fundamental groups. -/
theorem isPi1Injective_preimage (hS : IsClosed S) (hπ : IsCutAlongSurface S π)
    (hinj : IsPi1Injective S) : IsPi1Injective (π ⁻¹' S) := by
  have hcov := IsCutAlongSurface.isCoveringMap_preimage hS hπ
  intro x
  refine Canon.fundamentalGroup_map_injective_of_comp (g := ⟨π, hπ.2.2.1⟩) ?_
  have h := (hinj (S.restrictPreimage π x)).comp (hcov.injective_path_homotopic_map x x)
  refine fun a b hab => h ?_
  simp only [Function.comp_apply]
  induction a using Path.Homotopic.Quotient.ind with | mk α =>
  induction b using Path.Homotopic.Quotient.ind with | mk β =>
  exact hab

end SkeinStructure.Guts
