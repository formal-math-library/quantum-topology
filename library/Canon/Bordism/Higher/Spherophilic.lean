/-
Tangential structures for surfaces that the 2-sphere admits.
-/
import Canon.Bordism.Higher.TangentSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.VectorBundle.Basic

/-!
# Spherophilic tangential structures

A tangential structure for surfaces is a space `X` with a real vector bundle `E` of rank two.  It
is *spherophilic* when the 2-sphere has such a structure in every component of `X`.  Orientations
and the absence of any structure are examples; 2-framings are not, as the sphere has no nowhere
vanishing vector field.  For these structures the invertibility of a once-extended field theory of
surfaces is detected by its values at circles.

## Main definitions

* `HigherBord.IsSpherophilic F E`: every component of `X` carries an `(X, E)`-structure on the
  2-sphere.
-/

open Bundle Metric

namespace HigherBord

/-- The tangential structure for surfaces given by the vector bundle `E` over `X`, with model
fibre `F`, is **spherophilic**: for every point `x` of `X` the unit sphere `S²` of `ℝ³` has an
`(X, E)`-structure in the component of `x`.  Such a structure is a continuous map `f` to that
component together with, at each point `v`, a linear isomorphism `triv v` from the tangent plane
of the sphere onto the fibre over `f v`, the map of total spaces so given being continuous.

See more: schommer-pries-tori-detect-invertibility p.19
Convention: the components of X are its path components; empty X qualifies, having no component; the source's bundle has rank 2, and for a model fibre F of another dimension only empty X qualifies. -/
def IsSpherophilic {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] : Prop :=
  ∀ x : X, ∃ (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X)
    (triv : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      tangentSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : EuclideanSpace ℝ (Fin 3))
        ≃ₗ[ℝ] E (f v)),
    Continuous f ∧ (∀ v, Joined x (f v)) ∧
      Continuous fun q : {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 3) //
          p.2 ∈ tangentSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
            (p.1 : EuclideanSpace ℝ (Fin 3))} =>
        TotalSpace.mk' F (f q.1.1) (triv q.1.1 ⟨q.1.2, q.2⟩)

end HigherBord
