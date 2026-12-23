/-
The boundary torus of a tube of a trivial knot compresses.
-/
import Canon.Lemmas.Knot.TrefoilBoundaryTorus
import Canon.Lemmas.Knot.UnknotEssentialDisc
import Canon.Lemmas.Manifold3.Pi1Injective

/-!
# The boundary torus of a trivial knot

The Clifford tube of the great circle has a solid torus as exterior, whose boundary is not
injective on fundamental groups; tube uniqueness and isotopy extension carry this to every tube of
a knot isotopic to the unknot.

## Main results

* `Export.not_isPi1Injective_boundary_exterior_of_isotopic_unknot`
* `Export.not_isotopicB_unknot_of_isPi1Injective`
-/

open scoped Manifold
open Metric Set

namespace Export

/-- For a knot isotopic to the unknot no tube has a π₁-injective boundary torus. -/
theorem not_isPi1Injective_boundary_exterior_of_isotopic_unknot
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (h : K.IsotopicB Knot.unknot.toSphere) :
    ¬ Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥T.exterior) := by
  intro hinj
  obtain ⟨Φ, hΦ⟩ := h.exists_mapDiffeo_sphere
  obtain ⟨e⟩ := T.nonempty_homeomorph_exterior_mapDiffeo Φ
  have h1 := hinj.image e
  rw [TopManifold.image_boundary (n := 3) e] at h1
  have key : ∀ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      L = Knot.unknot.toSphere → ∀ N : Knot.Tube L,
        ¬ Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥N.exterior) := by
    intro L hL N hN
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : Knot.Tube L,
        ¬ Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥N₀.exterior) := by
      subst hL
      rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
      refine ⟨Knot.SphereTube.tube 0, fun h0 => ?_⟩
      have h2 := h0.image (Homeomorph.setCongr Surgery.Unknot.exterior_tube_zero)
      rw [TopManifold.image_boundary (n := 3)] at h2
      exact Surgery.Unknot.not_isPi1Injective_boundary_exterior h2
    obtain ⟨d⟩ := N.nonempty_homeomorph_exterior N₀
    exact hN₀ (TopManifold.image_boundary (n := 3) d ▸ hN.image d)
  exact key _ hΦ (T.mapDiffeo Φ) h1

/-- A knot with a tube whose boundary torus is π₁-injective in the exterior is not trivial. -/
theorem not_isotopicB_unknot_of_isPi1Injective
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (h : Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥T.exterior)) :
    ¬ K.IsotopicB Knot.unknot.toSphere :=
  fun hK => not_isPi1Injective_boundary_exterior_of_isotopic_unknot T hK h

end Export
