/-
Mapping cylinders without ribbons.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# Mapping cylinders without ribbons

The cylinder over a surface without marks, read through a diffeomorphism at its incoming end, is a
mapping cylinder.

## Main results

* `DGGPR.DecoratedCobordism.isMappingCylinder_plainRelabel`: existence without marks.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C}

/-- The cylinder over a surface without marks, its incoming end read through an orientation
preserving `f`, is a mapping cylinder of `f`. -/
theorem isMappingCylinder_plainRelabel (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f) :
    (plain hS hS' ((BordismB.cylinder S'.surface).relabelIn f hf) 0).IsMappingCylinder f := by
  refine ⟨cylinderDiffeomorph S'.surface, CGP.isCylinderMap_relabelIn_cylinder f hf, ?_, rfl⟩
  refine (CobordismGraph.figure_withoutRibbons hS hS' _).trans (Prod.ext ?_ rfl)
  refine (eq_empty_of_forall_notMem ?_).symm
  rintro z ⟨p, hp, -⟩
  rw [hS'] at hp
  exact hp

end DGGPR.DecoratedCobordism

end
