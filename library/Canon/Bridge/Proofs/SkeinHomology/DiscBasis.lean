/-
The unions of smooth discs of an oriented surface as a fine basis.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SurfaceDiscs
import Canon.Lemmas.RibbonGraph.Surface.Locality.System
import Canon.RibbonGraph.Surface.Oriented

/-!
# Unions of smooth discs of an oriented surface

An oriented atlas gives a surface without boundary of factorisation homology, with the points of
the given surface in a higher universe. The open subsets of the given surface that are unions of
smooth discs there form a fine basis.

## Main definitions

* `RibbonGraphB.surfaceCopy`: the homeomorphism of the oriented surface with the given surface.
* `RibbonGraphB.IsSmoothDiscs`: an open subset is a union of smooth discs.

## Main results

* `RibbonGraphB.isFineBasis_isSmoothDiscs`: they form a fine basis.
-/

open CategoryTheory TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w

variable (M : Type w) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The oriented surface of an atlas is homeomorphic to the surface. -/
def surfaceCopy : orientedSurface.{w + 1} M ≃ₜ M :=
  (Homeomorph.ulift : ULift.{w + 1} M ≃ₜ M)

instance : (orientedSurface.{w + 1} M).corners.Boundaryless :=
  ⟨by
    change Set.range (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv planeEquiv) = Set.univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range]
    simp⟩

/-- The open subset is a union of smooth discs. -/
def IsSmoothDiscs (U : Opens M) : Prop :=
  ∃ V : SmoothDiscs (surfaceCopy M), V.1.toOpens = U

/-- A union of smooth discs is one as an open subset. -/
theorem isSmoothDiscs_toOpens (V : SmoothDiscs (surfaceCopy M)) : IsSmoothDiscs M V.1.toOpens :=
  ⟨V, rfl⟩

/-- Every finite subset of an open set of the surface lies in a union of smooth discs inside
it. -/
theorem isFineBasis_isSmoothDiscs : IsFineBasis (IsSmoothDiscs M) := by
  intro S O hS hSO
  obtain ⟨W, hW, hWO⟩ := exists_smoothDiscs_subset (surfaceCopy M) S hS O hSO
  exact ⟨W.1.toOpens, isSmoothDiscs_toOpens M W, hW, hWO⟩

end RibbonGraphB

end
