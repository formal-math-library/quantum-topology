/-
Essential systems in irreducible 3-manifolds.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.Incompressible
import Canon.Lemmas.Links.Proofs.Manifold3.BoundaryParallel
import Canon.Lemmas.Links3.Proofs.Manifold3.BoundaryParallelDisc
import Canon.Lemmas.Manifold3.InessentialDisc
import Canon.Lemmas.NormalEfficiency.Proofs.TwoSidedOrientable
import Canon.Manifold3.EssentialSystem

/-!
# Essential systems and fundamental groups

Culler and Shalen ask of an essential surface, which is two-sided, that every component is injective
on fundamental groups, is not a 2-sphere and is not parallel into the boundary.
`Manifold3.IsEssentialSystem` asks for the loop condition instead.  In an orientable irreducible
3-manifold the two agree, by the loop theorem and because a disc that can be moved into the boundary
is parallel into it.

Aschenbrenner, Friedl and Wilton (p. 8) ask of an incompressible surface that no component is a
2-sphere or a disc and that every component is injective on fundamental groups.
`Manifold3.IsEssentialSystem` excludes only the discs that can be moved into the boundary.  In a
compact irreducible 3-manifold with incompressible boundary the two agree for two-sided surfaces
without projective planes, because every disc can be moved into the boundary.  In the orientable
manifolds of the source no projective plane is two-sided.

## Main results

* `Checks.EssentialSystem.isEssentialSystem_iff_isPi1Injective`: the form of Culler and Shalen.
* `Checks.EssentialSystem.isEssentialSystem_iff`: the form without discs, for incompressible
  boundary.
-/

open Set Manifold3

namespace Checks.EssentialSystem

/-- **Essential systems in the form of Culler and Shalen.**  In an orientable irreducible 3-manifold
a nonempty properly embedded two-sided surface is an essential system if and only if every component
is injective on fundamental groups, is not a 2-sphere and is not parallel into the boundary. -/
theorem isEssentialSystem_iff_isPi1Injective {M : Type} [TopologicalSpace M] {S : Set M}
    (hM : TopManifold.IsTopologicalManifold 3 M) (o : Nonempty (TopManifold.Orientation 3 M))
    (hirr : IsIrreducible M) :
    IsEssentialSystem S ↔
      TopManifold.IsProperSubmanifold 3 2 S ∧ S.Nonempty ∧ IsTwoSided S ∧ ∀ s ∈ S,
        IsPi1Injective (connectedComponentIn S s) ∧
        ¬ Nonempty
          (connectedComponentIn S s ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ IsBoundaryParallel (connectedComponentIn S s) := by
  refine and_congr_right fun hS => and_congr_right fun _ => and_congr_right fun h2 =>
    forall₂_congr fun s hs => and_congr_left fun ⟨hsph, hbp⟩ => ?_
  have hSC := hS.connectedComponentIn s
  have h2C := h2.connectedComponentIn hS s
  have hC := IsSurfaceIn.of_isProperSubmanifold hM hSC
  have hcomp : ∀ x ∈ connectedComponentIn S s,
      connectedComponentIn (connectedComponentIn S s) x = connectedComponentIn S s := fun x hx =>
    isPreconnected_connectedComponentIn.connectedComponentIn hx
  refine StronglyIncompressible.isIncompressible_iff hM hC.2.1 hC.2.2.1 hC.2.2.2
    ⟨s, mem_connectedComponentIn hs⟩ (fun x hx => by rwa [hcomp x hx]) (fun x hx hP => ?_)
    (fun x hx ⟨⟨e⟩, hi⟩ => ?_) h2C
  · rw [hcomp x hx] at hP
    obtain ⟨_, -, _, ⟨_⟩⟩ := Checks.ClosedSurfaces.exists_chartedSpace hP
    exact (ComparisonTheorems.NormalEfficiency.isTwoSided_iff_of_isClosedManifold hM o
      TopManifold.IsClosedManifold.of_chartedSpace hSC).2 (Or.inl hP) h2C
  · rw [hcomp x hx] at e hi
    have hS' := hSC.isProperlyEmbeddedSurface h2C hM
    exact hbp (Published.Links.BoundaryParallel.isBoundaryParallel_of_other hM.toOther hS'
      ((Published3.Links.isIsotopicIntoBoundary_iff_isBoundaryParallel (hirr.toOther hM) hS' e).1
        hi))

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {S : Set M}

/-- **Essential systems by fundamental groups.**  In a compact irreducible 3-manifold with
incompressible boundary a nonempty properly embedded two-sided surface is an essential system if
and only if no component is a 2-sphere, a disc or a projective plane, every component is injective
on fundamental groups, and none is parallel into the boundary. -/
theorem isEssentialSystem_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hirr : IsIrreducible M) (hb : IsLoopIncompressible (TopManifold.boundary 3 M)) :
    IsEssentialSystem S ↔
      TopManifold.IsProperSubmanifold 3 2 S ∧ S.Nonempty ∧ IsTwoSided S ∧ ∀ s ∈ S,
        ¬ Nonempty
          (connectedComponentIn S s ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ Nonempty (connectedComponentIn S s ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
        ¬ Surface.IsProjectivePlane (connectedComponentIn S s) ∧
        IsPi1Injective (connectedComponentIn S s) ∧
        ¬ IsBoundaryParallel (connectedComponentIn S s) := by
  refine and_congr_right fun hS => and_congr_right fun _ => and_congr_right fun h2 =>
    forall₂_congr fun s hs => ?_
  have h2C := h2.connectedComponentIn hS s
  have hC := IsSurfaceIn.of_isProperSubmanifold hM (hS.connectedComponentIn s)
  have hsC : s ∈ connectedComponentIn S s := mem_connectedComponentIn hs
  have hcomp : ∀ x ∈ connectedComponentIn S s,
      connectedComponentIn (connectedComponentIn S s) x = connectedComponentIn S s := fun x hx =>
    isPreconnected_connectedComponentIn.connectedComponentIn hx
  constructor
  · rintro ⟨hi, hsph, hbp⟩
    obtain ⟨-, -, -, -, -, h1, h3, h4, -⟩ := id hi
    refine ⟨hsph, fun ⟨e⟩ => not_isIncompressible_of_disc_of_isIsotopicIntoBoundary ⟨e⟩
      (InessentialDisc.isIsotopicIntoBoundary_of_isTwoSided hM hirr hb h2C e) hi,
      hcomp s hsC ▸ h3 s hsC, ?_, hbp⟩
    exact (StronglyIncompressible.isIncompressible_iff hM hC.2.1 hC.2.2.1 hC.2.2.2 ⟨s, hsC⟩ h1 h3 h4
      h2C).1 hi
  · rintro ⟨hsph, hdisc, hproj, hπ, hbp⟩
    refine ⟨StronglyIncompressible.isIncompressible hM hC.2.1 hC.2.2.1 hC.2.2.2 ⟨s, hsC⟩
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx h => ?_) hπ, hsph, hbp⟩
    · rwa [hcomp x hx]
    · rwa [hcomp x hx]
    · rw [hcomp x hx] at h
      exact hdisc h.1

end Checks.EssentialSystem
