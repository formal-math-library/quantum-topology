/-
The 3-sphere charted over the half-space is simply connected.
-/
import Canon.Lemmas.CGP.SphereCobordism

/-!
# The 3-sphere charted over the half-space

The 3-sphere with its charts in the half-space, the manifold of the ribbon graphs
`CGP.halfSpaceSphereGraph`, is simply connected, hence connected with first Betti number `0`.
-/

open Metric

/-- The 3-sphere charted over the half-space is simply connected. -/
instance Manifold.OverHalfSpace.simplyConnectedSpace_sphere_three :
    SimplyConnectedSpace (Manifold.OverHalfSpace 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  inferInstanceAs (SimplyConnectedSpace (BordismB.sphere 2).carrier)
