import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.SmoothDescent.InitialEdges

/-!
# The members of a smooth atlas seen from a point

For a smooth atlas every prime at a point is reached by a smooth edge to a point under a member,
which for a smooth point is also smooth over that member: a common point of the two affines factors
through their fibre product.

## Main results

* `DerivedGeometry.Prestack.exists_smooth_edges_of_isSmoothAtlas`: smooth covers by the members.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry

namespace Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **Smooth covers by the members of an atlas.**  Every prime at a point is reached by a smooth
edge to a point under a member of the atlas; if the point is smooth, the edge from the member is
smooth as well. -/
theorem exists_smooth_edges_of_isSmoothAtlas [Quasicategory Y.points] {ι : Type (u + 1)}
    {v : ι → Y.points _⦋0⦌} (hv : IsSmoothAtlas Y v) (y : Y.points _⦋0⦌)
    (p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj y)) :
    ∃ (i : ι) (z : Y.points _⦋0⦌) (f : SSet.Edge y z) (f' : SSet.Edge (v i) z),
      animatedAlgebras.IsSmooth (Y.proj.app _ f.edge) ∧
      (IsSmoothPoint Y y → animatedAlgebras.IsSmooth (Y.proj.app _ f'.edge)) ∧
      p ∈ Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) Y.proj f).hom.toRingHom) := by
  obtain ⟨i, z, e, e', q, hq⟩ := hv.2 y p
  obtain ⟨z₀, f, f', t, hf, ⟨s⟩, -, hy⟩ := exists_initial_edges Y.proj _ (hv.1 i) e e'
  refine ⟨i, z₀, f, f', hf, fun h => ?_, ?_⟩
  · obtain ⟨z₁, g, j, hj, hg, ⟨r⟩⟩ := hy h
    have hg' : animatedAlgebras.IsSmooth (g.map Y.proj).edge := hg
    have hj' : animatedAlgebras.IsSmooth (j.map Y.proj).edge :=
      animatedAlgebras.isSmooth_of_isInvertibleEdge _ (hj.map Y.proj)
    have h' := animatedAlgebras.IsSmooth.comp (r.map Y.proj) hg' hj'
    rw [SSet.Edge.map_edge] at h'
    exact h'
  · refine ⟨PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) Y.proj t).hom.toRingHom q, ?_⟩
    have hcomp : pointMap (animatedAlgebras.piZero k) Y.proj f ≫
        pointMap (animatedAlgebras.piZero k) Y.proj t =
          pointMap (animatedAlgebras.piZero k) Y.proj e :=
      nerve.homEquiv_comp (s.map (Y.proj ≫ animatedAlgebras.piZero k))
    rw [← PrimeSpectrum.comap_comp_apply, ← hq, ← hcomp]
    rfl

end Prestack

end DerivedGeometry
