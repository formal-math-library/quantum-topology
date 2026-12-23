import Canon.EulerStructure.Torsion
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Maximal.Defs

/-!
# The maximal abelian torsion

Let `X` be a finite connected CW complex and `H = H₁(X)`.  The classical ring of fractions
`Q(H)` of the group ring `ℤ[H]` is a finite product of fields `F_r`; each factor is the residue
field `Q(H) ⧸ 𝔪` of `Q(H)` at one of its maximal ideals, with the quotient map as projection.
Composing the inclusion `ℤ[H] → Q(H)` with the projections gives ring homomorphisms
`φ_r : ℤ[H] → F_r`, and Turaev's maximal abelian torsion `τ(X, e, ω) ∈ Q(H)` of an Euler
structure `e` and a homology orientation `ω` is the element whose component in each `F_r` is the
torsion `τ^{φ_r}(X, e, ω)`.

Since the torsions `τ^φ` are given by the relation `Topology.CWComplex.IsEulerTorsion`, the
maximal abelian torsion is given by a relation as well.

## Main definitions

* `Topology.CWComplex.IsMaximalAbelianTorsion e ω q`: the element `q` of `Q(H₁(X))` is the
  maximal abelian torsion `τ(X, e, ω)`.
-/

universe u

/-- Every component of the element `q` of the commutative ring `Q` has the property `P`: for
every maximal ideal `𝔪` of `Q`, the class of `q` in the residue field `Q ⧸ 𝔪` satisfies `P 𝔪`.
When `Q` is a finite direct sum of fields, these fields are the residue fields `Q ⧸ 𝔪`, the
classes of `q` are its components, and `q` is determined by them. -/
def Topology.CWComplex.IsMaximalAbelianTorsion.ForAllComponents {Q : Type*} [CommRing Q]
    (P : ∀ 𝔪 : MaximalSpectrum Q, Q ⧸ 𝔪.asIdeal → Prop) (q : Q) : Prop :=
  ∀ 𝔪 : MaximalSpectrum Q, P 𝔪 (Ideal.Quotient.mk 𝔪.asIdeal q)

open AlgebraicTopology

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

/-- The element `q` of the ring of fractions `Q(H)` of the group ring `ℤ[H]`, `H = H₁(X)`, is
the maximal abelian torsion `τ(X, e, ω)` of the Euler structure `e` and the homology orientation
`ω` of the finite CW complex `X`: for every maximal ideal `𝔪` of `Q(H)`, the class of `q` in the
residue field `Q(H) ⧸ 𝔪` is a value of the torsion `τ^φ(X, e, ω)` for the composition `φ` of the
inclusion `ℤ[H] → Q(H)` and the projection `Q(H) → Q(H) ⧸ 𝔪`.

When `H` is finitely generated, `Q(H)` is the direct sum of the fields `Q(H) ⧸ 𝔪`, which are
the summands of its splitting into fields, so that `q` is the sum of the torsions `τ^φ(X, e, ω)`.

See more: turaev-surgery-formula-torsions-sw p.25
Convention: a relation, as `IsEulerTorsion` is one; the source's torsion is the element `q` so related to `e` and `ω`, determined by them once each component is and `H₁(X)` is finitely generated. -/
def IsMaximalAbelianTorsion (e : EulerStructure X) (ω : HomologyOrientation X)
    (q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) : Prop :=
  IsMaximalAbelianTorsion.ForAllComponents
    (fun (𝔪 : MaximalSpectrum (FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))))) t =>
      letI := Ideal.Quotient.field 𝔪.asIdeal
      IsEulerTorsion ((Ideal.Quotient.mk 𝔪.asIdeal).comp
        (algebraMap (MonoidAlgebra ℤ (Multiplicative
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
          (FractionRing (MonoidAlgebra ℤ (Multiplicative
            (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))))) e ω t) q

end Topology.CWComplex
