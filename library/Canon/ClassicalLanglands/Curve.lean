import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smooth projective connected curves over a field

The base curve of the classical steps towards geometric Langlands.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- `f : X ⟶ Spec k` makes `X` a smooth projective connected curve over the field `k`: it is
smooth of relative dimension one and proper, and `X` is connected, in particular non-empty.

Original citation: Hartshorne, Algebraic Geometry.
See more: standard notion (Stacks Project, Tag 0A22, Definition 33.43.1 and Lemma 33.43.4)
Convention: projectivity is stated as properness, equivalent for curves; over a field that is not algebraically closed, connectedness is not required to be geometric. -/
class IsSmoothProjectiveCurve {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) : Prop extends SmoothOfRelativeDimension 1 f, IsProper f where
  connectedSpace : ConnectedSpace X

end AlgebraicGeometry
