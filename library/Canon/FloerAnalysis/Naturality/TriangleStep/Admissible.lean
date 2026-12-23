/-
Admissibility of pointed Heegaard triple-diagrams for a Spin^c structure.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.Diagram

/-!
# Admissible triple-diagrams

A pointed Heegaard triple-diagram `(Σ, α, β, γ, z)` specifies a four-manifold `X` with the three
boundary components `Y_{αβ}`, `Y_{βγ}` and `Y_{αγ}`.  Its second homology is the group of the triply
periodic domains, and the doubly periodic domains are the classes of the boundary components.  A
`Spin^c` structure `s` over `X` enters the conditions of admissibility through the values of its
first Chern class, a characteristic vector, on these domains.

## Main definitions

* `FloerAnalysis.CharacteristicVector a b c z`: the first Chern classes of `Spin^c` structures over
  the four-manifold.
* `FloerAnalysis.IsWeaklyAdmissibleTriple`, `FloerAnalysis.IsStronglyAdmissibleTriple`: the two
  conditions of admissibility.
* `FloerAnalysis.IsTriangleAdmissibleFor`: the one that a flavour of Floer homology needs.
-/

open Set HeegaardFloer

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- A *characteristic vector* `K` of the four-manifold `X` of the triple-diagram `(a, b, c, z)`: an
integral linear function on `H₂(X)`, the group of the triply periodic domains, with
`K(v) ≡ v · v` modulo two for every class `v`.  These are the first Chern classes of the `Spin^c`
structures over `X`.

See more: gukov-manolescu-two-variable-series p.16 ; ozsvath-szabo-branched-double-covers p.10 ; ozsvath-szabo-holomorphic-disks p.60
Convention: `H₂(X)` is given by the triply periodic domains (Ozsváth-Szabó p. 60), functions of which only the values off the circles count; a vector is zero at other functions; torsion in `H²(X)` is left out, as it has no values. -/
structure CharacteristicVector (a b c : Fin d → Circle → S) (z : S) where
  /-- The value on the class of a triply periodic domain. -/
  toFun : (S → ℤ) → ℤ
  /-- Other functions have the value zero. -/
  eq_zero : ∀ P, ¬ IsTriplyPeriodicDomain a b c z P → toFun P = 0
  /-- The vector is additive. -/
  map_add : ∀ P Q, IsTriplyPeriodicDomain a b c z P → IsTriplyPeriodicDomain a b c z Q →
    toFun (P + Q) = toFun P + toFun Q
  /-- Only the values of a domain off the circles matter. -/
  congr : ∀ P Q, IsTriplyPeriodicDomain a b c z P → IsTriplyPeriodicDomain a b c z Q →
    EqOn P Q (offTriple a b c) → toFun P = toFun Q
  /-- The vector is characteristic for the intersection form. -/
  even_sub : ∀ P q, HasIntersectionPairing a b c z P P q → Even (toFun P - q)

instance {a b c : Fin d → Circle → S} {z : S} :
    CoeFun (CharacteristicVector a b c z) fun _ => (S → ℤ) → ℤ :=
  ⟨CharacteristicVector.toFun⟩

/-- The function `P` is a doubly periodic domain of the families `a` and `b`, zero at `z`. -/
def IsDoublyPeriodicDomain (a b : Fin d → Circle → S) (z : S) (P : S → ℤ) : Prop :=
  Manifold3.IsPeriodicDomain univ (Manifold3.circleSet a) (Manifold3.circleSet b) {z} P

variable (a b c : Fin d → Circle → S) (z : S)

/-- The function `P` is a triply periodic domain that is not zero and is the sum of the doubly
periodic domains `P₁`, `P₂`, `P₃` of the pairs `(a, b)`, `(b, c)`, `(a, c)`. -/
def IsDoublyPeriodicSum (P P₁ P₂ P₃ : S → ℤ) : Prop :=
  IsTriplyPeriodicDomain a b c z P ∧ (∃ p ∈ offTriple a b c, P p ≠ 0) ∧
    IsDoublyPeriodicDomain a b z P₁ ∧ IsDoublyPeriodicDomain b c z P₂ ∧
    IsDoublyPeriodicDomain a c z P₃ ∧ P = P₁ + P₂ + P₃

/-- The pointed triple-diagram `(a, b, c, z)` is *weakly admissible*: every triply periodic domain
that is not zero and is a sum of doubly periodic domains has both positive and negative
coefficients.

See more: ozsvath-szabo-holomorphic-disks p.67 ; ozsvath-szabo-holomorphic-disks p.37
Convention: Def 8.8, without a structure; stated for any three families of circles and a point; meant for attaching circles that cross transversally. -/
def IsWeaklyAdmissibleTriple : Prop :=
  ∀ P P₁ P₂ P₃, IsDoublyPeriodicSum a b c z P P₁ P₂ P₃ →
    (∃ p ∈ offTriple a b c, 0 < P p) ∧ ∃ p ∈ offTriple a b c, P p < 0

variable {a b c z} (K : CharacteristicVector a b c z)

/-- The pointed triple-diagram `(a, b, c, z)` is *strongly admissible* for the `Spin^c` structure
`s` over its four-manifold `X` with the first Chern class `K`: every triply periodic domain that is
not zero and is a sum of doubly periodic domains `P₁`, `P₂`, `P₃` with
`⟨c₁(s_{ab}), H(P₁)⟩ + ⟨c₁(s_{bc}), H(P₂)⟩ + ⟨c₁(s_{ac}), H(P₃)⟩ = 2 n ≥ 0` has a coefficient
greater than `n`.  As `s_{ab}` is the restriction of `s` to the boundary component of the pair, the
first value is `K(P₁)`, and so are the others.

See more: ozsvath-szabo-holomorphic-disks p.67 ; ozsvath-szabo-holomorphic-disks p.84
Convention: `s` enters only by `c₁(s)`, a characteristic vector of `X`, and `c₁` of its restriction to a boundary component by the values of this vector on the domains of the pair; `P ≠ 0`, as `n = 0` would rule out `P = 0`, and Def. 4.10 says so. -/
def IsStronglyAdmissibleTriple : Prop :=
  ∀ P P₁ P₂ P₃, IsDoublyPeriodicSum a b c z P P₁ P₂ P₃ → ∀ n : ℕ, K P₁ + K P₂ + K P₃ = 2 * n →
    ∃ p ∈ offTriple a b c, (n : ℤ) < P p

/-- The triple-diagram is *weakly admissible for the* `Spin^c` *structure* with the first Chern
class `K`: the condition of weak admissibility is asked only of the sums of doubly periodic domains
on which this class has the value zero.  This asks less than `IsWeaklyAdmissibleTriple`.  The source
mentions such a form, which depends on the structure, after its Definition 8.8 and does not use
it. -/
def IsWeaklyAdmissibleTripleFor : Prop :=
  ∀ P P₁ P₂ P₃, IsDoublyPeriodicSum a b c z P P₁ P₂ P₃ → K P₁ + K P₂ + K P₃ = 0 →
    (∃ p ∈ offTriple a b c, 0 < P p) ∧ ∃ p ∈ offTriple a b c, P p < 0

/-- The diagram `(b, c, z)` of the triple is strongly admissible for the restriction of the `Spin^c`
structure with the first Chern class `K`: every periodic domain of this pair that is not zero and on
which the class has the value `2 n ≥ 0` has a coefficient greater than `n`. -/
def IsStronglyAdmissiblePair : Prop :=
  ∀ P, IsDoublyPeriodicDomain b c z P → (∃ p ∈ offTriple a b c, P p ≠ 0) → ∀ n : ℕ, K P = 2 * n →
    ∃ p ∈ offTriple a b c, (n : ℤ) < P p

/-- The pointed triple-diagram `(a, b, c, z)` is *admissible for the* `Spin^c` *structure* with the
first Chern class `K` *and the flavour* `f` of Floer homology, as the map that counts its
holomorphic triangles needs it: for `-` and `∞` it is strongly admissible; for the hat flavour and
`+` it is weakly admissible; and for `+`, where the elements of the pair `(b, c)` have levels `≤ 0`,
the diagram `(b, c, z)` is strongly admissible too.

With `relative` set, weak admissibility is that for the structure.  This is weaker than Definition
8.8, and the diagrams `(a, b, z)` and `(a, c, z)` of such a triple need be weakly admissible for the
restrictions of the structure alone.

See more: jtz-naturality-mapping-class p.97 ; ozsvath-szabo-holomorphic-disks p.69 ; ozsvath-szabo-holomorphic-disks p.67 ; ozsvath-szabo-holomorphic-disks p.37
Convention: admissible means the form that the flavour needs (JTZ p. 97, Theorem 8.12): strong for `-` and `∞`, the flavours with a negative level, weak for hat and `+`, for `+` with strong admissibility of the second pair; weak is Def 8.8 unless `relative` is set, when weak admissibility is taken for the structure, as for diagrams in Def 4.10; this asks less than Def 8.8 and is the weaker form named after it (p. 67). -/
def IsTriangleAdmissibleFor (f : Flavour) (relative : Bool := false) : Prop :=
  ((-1 : ℤ) ∈ f.levels → IsStronglyAdmissibleTriple K) ∧
    ((-1 : ℤ) ∉ f.levels →
      if relative then IsWeaklyAdmissibleTripleFor K else IsWeaklyAdmissibleTriple a b c z) ∧
    (f = .plus → IsStronglyAdmissiblePair K)

end FloerAnalysis
