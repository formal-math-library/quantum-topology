/-
Locally flat spheres in 3-manifolds are two-sided.
-/
import Canon.Bridge.Proofs.Manifold3.FlatBicollar
import Canon.Lemmas.CircleFibration.SphereDiscFibre
import Canon.Lemmas.Manifold3.FlatSides
import Canon.Lemmas.TopManifold.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Sides
import Canon.Other.Proofs.Lemmas.Manifold.FlatSurface
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace
import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Locally flat spheres are two-sided

A closed subset with flat charts is locally bicollared, and a locally flat compact surface with two
open sides has a bicollar. A locally flat sphere is simply connected, so it has the sides and hence
the bicollar.

## Main results

* `TopManifold.isTwoSided_of_isProperSubmanifold_sphere`
-/

noncomputable section

open Set Topology Metric

namespace TopManifold

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- Where all points of a surface have flat charts, every interior point of the ambient space
meets it in one; a boundary chart cannot occur where the ambient space has no boundary. -/
theorem IsProperSubmanifold.hasFlatChartAt_of_interior (hS : IsProperSubmanifold 3 2 S)
    (hM : Canon.manifoldInterior 3 M = univ) {x : M} (hx : x ∈ S) :
    HasFlatChartAt 3 2 S x := by
  rcases hS.2.2 x hx with h | ⟨-, Φ, hxΦ, h0, -⟩
  · exact h
  · obtain ⟨e, he⟩ := hM.superset (mem_univ x)
    exact absurd ⟨Φ, hxΦ, h0⟩ (notMem_boundary_of_mem_source e he)

/-- A locally flat 2-sphere in a closed 3-manifold is two-sided. -/
theorem isTwoSided_of_isProperSubmanifold_sphere [CompactSpace M] [T2Space M]
    [SecondCountableTopology M] (hM : Canon.manifoldInterior 3 M = univ)
    (hS : IsProperSubmanifold 3 2 S) (hg : Surface.IsOfType S 0 0 0) :
    Canon.IsTwoSided S := by
  obtain ⟨e⟩ := hg.nonempty_homeomorph_sphere
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace S := e.toHomotopyEquiv.simplyConnectedSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range fun x => e.toOpenPartialHomeomorph.trans
        (chartAt (EuclideanSpace ℝ (Fin 2)) (e x))
      chartAt := fun x => e.toOpenPartialHomeomorph.trans
        (chartAt (EuclideanSpace ℝ (Fin 2)) (e x))
      mem_chart_source := fun x =>
        ⟨mem_univ x, mem_chart_source (EuclideanSpace ℝ (Fin 2)) (e x)⟩
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hflat : ∀ x ∈ S, HasFlatChartAt 3 2 S x := fun x hx => hS.hasFlatChartAt_of_interior hM hx
  obtain ⟨A, B, hA, hB, hAB, hAS, hBS, hO, hSA, hSB⟩ :=
    exists_sides_of_simplyConnected hS.2.1 hflat
  exact Canon.isTwoSided_of_sides hM hS.2.1.isCompact
    (isLocallyBicollared_of_hasFlatChartAt hS.2.1 hflat) hA hB hAB hAS hBS hO hSA hSB

end TopManifold
