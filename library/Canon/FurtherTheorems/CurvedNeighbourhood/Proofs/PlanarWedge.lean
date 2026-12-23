/-
Regular neighbourhoods of planar wedges of circles.
-/
import Canon.Lemmas.RegularNeighbourhood.Existence
import Canon.FurtherTheorems.CurvedNeighbourhood.Proofs

/-!
# Regular neighbourhoods of planar wedges of circles

* `Manifold3.IsPlanarCircleWedge.exists_isotopic_derived`: around a wedge of round circles the
  regular neighbourhoods given by smooth functions are those given by a triangulation.
-/

open ComparisonTheorems.RegularNeighbourhood Supplements Published3 Set

/-- **Regular neighbourhoods of planar wedges of circles.**  A wedge `Γ` of round circles in a plane
is a finite subcomplex of a triangulation `T` of three-space, it has a derived neighbourhood for
`T`, and every smooth regular neighbourhood of `Γ` is carried onto every derived neighbourhood by an
isotopy of space with compact support. -/
theorem Manifold3.IsPlanarCircleWedge.exists_isotopic_derived {g : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin 3))} (hΓ : IsPlanarCircleWedge g Γ) :
    ∃ (n : ℕ) (T : SubcomplexTriangulation Γ (EuclideanSpace ℝ (Fin n))),
      (∃ D, T.IsDerivedNeighbourhood D) ∧
        ∀ N D, Manifold3.IsSmoothRegularNeighbourhood Γ N → T.IsDerivedNeighbourhood D →
          ∃ h, IsCompactlyIsotopicToOne univ h ∧ h '' N = D := by
  obtain ⟨⟨n, ⟨T⟩⟩, -⟩ := isotopic_curvedNeighbourhood_proved.{0}.2 g Γ hΓ
  exact ⟨n, T, ⟨_, _, _, isCentreMap_barycentre _, isCentreMap_barycentre _, rfl⟩,
    fun _ _ => isotopic_curvedNeighbourhood_proved.{0}.1.1 T⟩
