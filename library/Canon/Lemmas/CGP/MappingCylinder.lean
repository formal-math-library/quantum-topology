/-
Existence of the mapping cylinder of a diffeomorphism of decorated surfaces.
-/
import Canon.CGP.Cylinder
import Canon.Lemmas.CGP.CylinderCobordism
import Canon.Lemmas.CGP.CylinderFigure
import Canon.Lemmas.CGP.CylinderMap

/-!
# Existence of mapping cylinders

An orientation-preserving diffeomorphism of the surfaces of two decorated surfaces which carries
the base points, the marked points and the cohomology class of the first to those of the second
has a mapping cylinder: the decorated cobordism `CGP.MarkDiscs.mappingCylinder` on the cylinder
over the second surface, with the vertical ribbons over the marked points and the pull-back of
the class along the projection.

## Main results

* `CGP.DecoratedCobordism.exists_isMappingCylinder`: existence of a mapping cylinder.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set

namespace CGP

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

/-- **Existence of mapping cylinders**: an orientation-preserving diffeomorphism `f` of the
surfaces of two decorated surfaces which carries the base points of the first to base points of
the second, the marked points of the first onto those of the second, and whose pull-back of the
class of the second is the class of the first, has a mapping cylinder. -/
theorem exists_isMappingCylinder
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (hbase : ∀ i, f (S.base i) ∈ range S'.base)
    (hmarks : MarkedPoint.map f '' S.marks = S'.marks)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass) :
    ∃ M : DecoratedCobordism S S', M.IsMappingCylinder f := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markDiscs S'
  exact ⟨D.mappingCylinder f hf hmarks hbase hclass, cylinderDiffeomorph S'.surface,
    isCylinderMap_relabelIn_cylinder f hf, D.figure_cylinderGraph f hf hmarks,
    ⟨D.projCompl f hf hmarks, D.mapsTo_projCompl f hf hmarks hbase, fun _ => rfl, rfl⟩, rfl⟩

end DecoratedCobordism

end CGP
