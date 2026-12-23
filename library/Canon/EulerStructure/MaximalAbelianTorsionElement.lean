/-
The maximal abelian torsion of a finite connected CW complex, as an element of the ring of
fractions of the group ring of its first homology group.
-/
import Canon.EulerStructure.MaximalAbelianTorsion
import Canon.Lemmas.EulerStructure.IntegralityCore

/-!
# The maximal abelian torsion as an element of `Q(H₁(X))`

Let `X` be a finite connected CW complex, `H = H₁(X)`, and `Q(H)` the classical ring of
fractions of the group ring `ℤ[H]`, a finite direct sum of fields `F_r`.  For an Euler structure
`e` and a homology orientation `ω` of `X`, the maximal abelian torsion `τ(X, e, ω)` is the
element of `Q(H)` whose component in each `F_r` is the torsion `τ^{φ_r}(X, e, ω)` of the
projection `φ_r : ℤ[H] → F_r`.

The relation `Topology.CWComplex.IsMaximalAbelianTorsion e ω q` says that `q` has these
components; for connected `X` exactly one `q` has them
(`Topology.CWComplex.IsMaximalAbelianTorsion.existsUnique_of_connectedSpace`), and this file
names it.

## Main definitions

* `Topology.CWComplex.maximalAbelianTorsion e ω`: the element `τ(X, e, ω)` of `Q(H₁(X))`.
-/

universe u

open AlgebraicTopology

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

/-- The **maximal abelian torsion** `τ(X, e, ω)` of an Euler structure `e` and a homology
orientation `ω` of a finite connected CW complex `X`: the element `q` of the classical ring of
fractions `Q(H)` of the group ring `ℤ[H]`, `H = H₁(X)`, for which
`Topology.CWComplex.IsMaximalAbelianTorsion e ω q` holds.  This relation says that the component
of `q` in each field `F_r` of the splitting `Q(H) = F_1 ⊕ … ⊕ F_m` is the torsion
`τ^{φ_r}(X, e, ω)`, where `φ_r : ℤ[H] → F_r` is the inclusion of `ℤ[H]` into `Q(H)` followed by
the projection to `F_r`; so `τ(X, e, ω) = ⊕_r τ^{φ_r}(X, e, ω)`.  Exactly one element of `Q(H)`
has this property, the space `X` being connected.

See more: standard textbooks
Convention: the source's hypothesis `χ(X) = 0` is not an argument, an Euler structure `e` of `X` is one: a finite CW complex with an Euler structure has Euler characteristic `0`. The value is the one element of `Q(H)` with the stated components, so no default value occurs. -/
noncomputable def maximalAbelianTorsion [ConnectedSpace X] (e : EulerStructure X)
    (ω : HomologyOrientation X) :
    FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) :=
  Classical.choose (show ∃ q, IsMaximalAbelianTorsion e ω q from
    (IsMaximalAbelianTorsion.existsUnique_of_connectedSpace e ω).exists)

end Topology.CWComplex
