/-
The set of smooth Euler structures of a manifold: classes of relative vector fields.
-/
import Canon.EulerStructure.Smooth

/-!
# The set `vect(M)` of smooth Euler structures

A relative vector field on a manifold `M` is a continuous tangent vector field without zeros
which is transverse to the boundary and directed out of `M` along it
(`SmoothEulerStructure.IsRelativeVectorField`).  Two such fields are homologous when, on every
component of `M` with any one point removed, they are joined by a homotopy of fields without
zeros that are directed out of `M` along the boundary (`SmoothEulerStructure.Homologous`).  A
smooth Euler structure on `M` is a class `[u]` of relative vector fields for this relation, and
`vect(M)` is the set of all of them.

## Main definitions

* `Manifold.VectorFieldClass I M`: the set `vect(M)` of smooth Euler structures on `M`.
* `Manifold.VectorFieldClass.mk u hu`: the smooth Euler structure `[u]` of the relative vector
  field `u`.
-/

open scoped Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The set `vect(M)` of **smooth Euler structures** on the manifold `M`: the set of the classes
`[u]` of the relative vector fields `u` on `M` for the relation of being homologous.  A relative
vector field is a continuous tangent vector field without zeros which, along the boundary of
`M`, is transverse to the boundary and directed out of `M`; two of them are homologous when, for
every point `x` of `M`, their restrictions to the component of `x` with `x` removed are
homotopic through vector fields without zeros that are directed out of `M` along the boundary.
It is the set `SmoothEulerStructure I M`.

See more: turaev-surgery-formula-torsions-sw p.3
See more: turaev-surgery-formula-torsions-sw p.3
Convention: `M` is any `C¹` manifold with model `I`, compact or not, with or without boundary; fields are continuous sections of the tangent bundle, homotopies jointly continuous; the point removed from a component ranges over all its points, boundary points included. -/
def VectorFieldClass (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] : Type _ :=
  SmoothEulerStructure I M

/-- The smooth Euler structure `[u]` of the relative vector field `u`: its class for the
relation of being homologous. -/
def VectorFieldClass.mk {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (u : ∀ x : M, TangentSpace I x)
    (hu : SmoothEulerStructure.IsRelativeVectorField I u) : VectorFieldClass I M :=
  SmoothEulerStructure.mk u hu

end Manifold
