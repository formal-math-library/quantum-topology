/-
The exterior of a tube of a knot is irreducible.
-/
import Canon.Bridge.Proofs.Knot.SolidTorus
import Canon.Other.Proofs.Lemmas.Knot.Exterior.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped

/-!
# The exterior of a tube of a knot is irreducible

The exterior of a tube of a knot in the 3-sphere is the exterior of a tame solid torus, so it is
irreducible and orientable.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The exterior of a tube of a knot of the 3-sphere is irreducible. -/
theorem isIrreducible_exterior_other (T : Tube K) : Canon.IsIrreducible ↥T.exterior := by
  rw [← T.knotExterior_solidTorus]
  exact T.isTube_solidTorus.isIrreducible_knotExterior
    (T.isTube_solidTorus.isTopologicalManifoldWithBoundary_knotExterior
      Canon.manifoldInterior_sphereThree)

/-- The exterior of a tube of a knot of the 3-sphere is an orientable manifold. -/
theorem isOrientableManifold_exterior (T : Tube K) :
    Canon.IsOrientableManifold 3 ↥T.exterior := by
  rw [← T.knotExterior_solidTorus]
  exact T.isTube_solidTorus.isOrientableManifold_knotExterior

end Knot.Tube
