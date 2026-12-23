import Canon.Skein.Algebra
import Canon.Skein.FlatLift
import Canon.Surface.FiniteType
import Canon.Surface.SmoothMulticurve
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The multicurve basis of a skein algebra

The statement that flat lifts of multicurves form a basis of the skein algebra of a surface of
finite type without boundary.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- For a boundaryless oriented surface `F` of finite type, every multicurve `C` has a
flat lift at height `1/2`, a framed link with the blackboard framing.  The skein algebra is a free module, with a basis indexed by the isotopy classes of
multicurves in which the vector of a class is the class of each flat lift of each member.

Catalogue: qt-thm-w-export-exists-basis-flatlift-of-isfinitetypesurface
Convention: the surface is oriented and is thickened by the whole real line in place of the unit interval. -/
theorem exists_basis_flatLift_multicurve {F : Type*} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    [BoundarylessManifold (𝓡∂ 2) F] (hF : Surface.IsFiniteType F)
    (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ) :
    (∀ C : Set F, Surface.IsSmoothMulticurve C →
      ∃ L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), L.IsFlatLift C (1 / 2)) ∧
    Module.Free R (Skein.SkeinModule (Skein.thickenedOrientation o) R A) ∧
    ∃ b : Module.Basis (Surface.SmoothMulticurveClass F) R
        (Skein.SkeinModule (Skein.thickenedOrientation o) R A),
      ∀ (c : Surface.SmoothMulticurveClass F) (C : Set F), C ∈ c →
        ∀ L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
          L.IsFlatLift C (1 / 2) →
          b c = Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A L :=
  sorry

end Export
