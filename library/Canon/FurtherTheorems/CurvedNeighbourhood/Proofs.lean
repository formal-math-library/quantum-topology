/-
Regular neighbourhoods of curved complexes: the proof.
-/
import Canon.Lemmas.Supplements.RegularNeighbourhood.Proofs.CollarSmoothing
import Canon.Lemmas.Supplements.RegularNeighbourhood.Proofs.DerivedCollar
import Canon.Lemmas.Supplements.RegularNeighbourhood.Proofs.PolyhedralTriangulation
import Canon.Lemmas.Supplements.RegularNeighbourhood.Proofs.WedgeSphere
import Canon.Lemmas.Supplements.RegularNeighbourhood.Sphere
import Canon.Lemmas.Links3.Proofs.Topology.CompactIsotopy
import Canon.FurtherTheorems.CurvedNeighbourhood.Statements

/-!
# Regular neighbourhoods of curved complexes: the proof

* `Supplements.isotopic_curvedNeighbourhood_proved`: around a subcomplex of a triangulation of
  three-space or of the 3-sphere, which may be curved, the regular neighbourhoods given by smooth
  functions are those given by the triangulation, up to ambient isotopy.
-/

open Supplements.RegularNeighbourhood Metric Published3 Set

universe u

namespace Supplements

/-- Sets that are isotopic with compact support are so by a homeomorphism that is isotopic to the
identity with compact support. -/
private theorem exists_isCompactlyIsotopicToOne {M : Type*} [TopologicalSpace M] {A B : Set M} :
    Surface.IsotopicWithCompactSupport A B → ∃ h, IsCompactlyIsotopicToOne univ h ∧ h '' A = B :=
  fun ⟨F, hF, h0, ⟨K, hK, hfix⟩, h⟩ => ⟨F 1, Links.CompactIsotopy.isMovedWithin_iff.1
    ⟨F, K, hK, subset_univ K, hF, h0, rfl, hfix⟩, h⟩

/-- A derived neighbourhood in a 3-manifold consists of the subcomplex and of the points of a collar
around it up to height zero. -/
theorem SubcomplexTriangulation.IsDerivedNeighbourhood.exists_isCollarAround {M E : Type*}
    [TopologicalSpace M] [T2Space M] [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X D : Set M} {T : SubcomplexTriangulation X E} :
    T.IsDerivedNeighbourhood D → ∃ (S : Set M) (G : S × ℝ → M), Canon.HasPlaneCharts S ∧
      IsCollarAround X G ∧ D = X ∪ G '' {z | z.2 ≤ 0} := by
  rintro ⟨c, d, hc, hd, rfl⟩
  have h := exists_isCollarAround_derived T.toSpaceTriangulation T.subcomplex_le
    T.finite_subcomplex hc hd
  rwa [T.image_subcomplex] at h

/-- **Regular neighbourhoods of curved complexes.**

Route: around `X` the triangulation is a join whose sets of constant height are surfaces, so a
derived neighbourhood consists of `X` and of the points of a collar around `X` up to height zero
(`exists_isCollarAround_derived`).  An isotopy that makes the collar smooth on a compact set carries
it onto a smooth regular neighbourhood (`IsCollarAround.exists_isSmoothRegularNeighbourhood`), and
two smooth regular neighbourhoods are isotopic by
`isotopic_of_isSmoothRegularNeighbourhood_three`.  The 3-sphere is
projected to three-space from a point outside the smooth neighbourhood (`isotopic_sphere`).  The
one-point compactification of space is mapped onto a polyhedron in such a way that the circles of a
wedge become triangles (`Wedge.exists_homeomorph_polyhedron`), and this polyhedron, with or without
the point at infinity, has a locally finite triangulation that contains them
(`nonempty_subcomplexTriangulation_onePoint`).

Departure: the uniqueness of derived neighbourhoods, in the source a theorem of piecewise linear
topology, is not used; it follows from that of the smooth ones. -/
theorem isotopic_curvedNeighbourhood_proved :
    ((∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {X N D : Set (EuclideanSpace ℝ (Fin 3))} (T : SubcomplexTriangulation X E),
        Manifold3.IsSmoothRegularNeighbourhood X N → T.IsDerivedNeighbourhood D →
          ∃ h, IsCompactlyIsotopicToOne univ h ∧ h '' N = D) ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {X N D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (T : SubcomplexTriangulation X E),
        IsSmoothRegularNeighbourhood 3 X N → T.IsDerivedNeighbourhood D →
          ∃ h, IsCompactlyIsotopicToOne univ h ∧ h '' N = D) ∧
    ∀ (g : ℕ) (Γ : Set (EuclideanSpace ℝ (Fin 3))), Manifold3.IsPlanarCircleWedge g Γ →
      (∃ n : ℕ, Nonempty (SubcomplexTriangulation Γ (EuclideanSpace ℝ (Fin n)))) ∧
        ∃ n : ℕ, Nonempty (SubcomplexTriangulation (Knot.stereoInv '' Γ)
          (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨⟨fun T hN hD => exists_isCompactlyIsotopicToOne ?_,
    fun T hN hD => exists_isCompactlyIsotopicToOne ?_⟩, fun g Γ hΓ => ?_⟩
  · obtain ⟨S, G, hS, hG, rfl⟩ := hD.exists_isCollarAround
    refine hG.isotopic_of_isSmoothRegularNeighbourhood hS 0 ?_
    first
      | exact ComparisonTheorems.RegularNeighbourhood.isSmoothRegularNeighbourhood_three hN
      | exact isSmoothRegularNeighbourhood_three hN
      | obtain ⟨-, hc, f, c, h1, hf, h2, h3, h4, h5⟩ := hN
        exact ⟨hc, f, c, h1, hf.contMDiff, h2, h3, h4,
          fun x hx hxX h => h5 x hx hxX (mfderiv_eq_fderiv.symm.trans h)⟩
  · have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨Knot.stereoInv 0⟩
    obtain ⟨S, G, hS, hG, rfl⟩ := hD.exists_isCollarAround
    refine isotopic_sphere (fun _ _ _ h h' => ?_) hG hN 0
    exact h.isotopic_of_isSmoothRegularNeighbourhood hS _ h'
  · obtain ⟨S, P, Θ, hS, hP, hΘ⟩ := Wedge.exists_homeomorph_polyhedron hΓ
    exact (nonempty_subcomplexTriangulation_onePoint hS Θ (hΘ ▸ hP)).imp (⟨4, ·⟩) (⟨4, ·⟩)

end Supplements
