/-
Stable tame isomorphism and homology of semifree differential graded algebras.
-/
import Canon.Lemmas.NgDGA.Graded
import Mathlib.Algebra.RingQuot
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation

/-!
# Stable tame isomorphism

A semifree differential graded algebra is given by the degrees `deg` of its generators and the
values `d` of its differential on them; the differential is the signed derivation
`NgDGA.signedDer deg d`. The algebras compared here have their generators in degrees at least
`0`, as the knot DGAs do; the pairs of a stabilisation may have any integral degree.

* `KnotContact.IsElementaryIsomorphism deg deg' D D' F`: `F` sends generators to generators, but one
  of them with a unit and a term in the others, and it carries the differential `D` to `D'`.
* `KnotContact.IsElementaryAutomorphism deg D D' F`: the same between algebras on the same
  generators, of which `F` fixes all but one.
* `KnotContact.IsTameIsomorphism deg deg' D D' F`: `F` is a bijection of generators followed by
  elementary automorphisms, each of them a chain map.
* `KnotContact.stabilisation deg d k`: the differential after adding the pairs `e i ↦ f i`, of
  degrees `KnotContact.stabilisationDegree deg k`.
* `KnotContact.IsStableTameIsomorphic deg d deg' d'`: some stabilisations are tame isomorphic by a
  chain map.
* `KnotContact.Homology deg d` and `KnotContact.homologyDegree deg d`: the homology algebra and its
  grading.
-/

noncomputable section

namespace KnotContact

open NgDGA

variable {R : Type*} [CommRing R] {X Y : Type*}

/-- An elementary isomorphism, from the free algebra on generators `X` of degrees `deg` with the
differential `D` to the free algebra on generators `Y` of degrees `deg'` with the differential `D'`:
a chain map that matches all generators but one.  For a bijection `σ` from `X` to `Y` that keeps the
degrees and one generator `x` it sends `x` to `u • σ x + v`, with `u` a unit of the coefficients and
`v` an element of degree `deg x` in the subalgebra of the generators other than `σ x`, and it sends
every other generator `y` to its partner `σ y`.

See more: ng-framed-knot-contact p.8
See more: ng-knot-braid-invariants p.4
Convention: the generators of the two algebras are matched by any bijection, as their order is immaterial; the differentials are given as linear maps, and as the map is invertible the second is determined by the first; degrees lie in any commutative monoid, the unit in any ring of coefficients. -/
def IsElementaryIsomorphism {M : Type*} [AddCommMonoid M] (deg : X → M) (deg' : Y → M)
    (D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X) (D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y)
    (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y) : Prop :=
  (∃ (σ : X ≃ Y) (x : X) (u : Rˣ) (v : FreeAlgebra R Y), (∀ y, deg' (σ y) = deg y) ∧
    v ∈ homog R deg' (deg x) ∧ v ∈ Algebra.adjoin R (FreeAlgebra.ι R '' {σ x}ᶜ) ∧
    F (FreeAlgebra.ι R x) = (u : R) • FreeAlgebra.ι R (σ x) + v ∧
    ∀ y, y ≠ x → F (FreeAlgebra.ι R y) = FreeAlgebra.ι R (σ y)) ∧
    ∀ p, F (D p) = D' (F p)

/-- An elementary automorphism, from the free algebra on generators of degrees `deg` with the
differential `D` to the same algebra with the differential `D'`: a chain map that changes one
generator only.  It sends a generator `x` to `u • x + v`, with `u` a unit of the coefficients and
`v` an element of degree `deg x` in the subalgebra of the other generators, and it fixes every
generator `y ≠ x`.

See more: ng-knot-braid-invariants p.4
See more: ng-framed-knot-contact p.8
See more: eens-knot-contact-homology p.6
Convention: each generator is matched with itself; a map that only permutes them, elementary on ng-knot-braid-invariants p.4, is not one here, as a tame isomorphism takes it apart; the differentials are given as linear maps, and as the map is invertible the second is determined by the first; degrees lie in any commutative monoid, the unit in any ring of coefficients. -/
def IsElementaryAutomorphism {M : Type*} [AddCommMonoid M] (deg : X → M)
    (D D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X)
    (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X) : Prop :=
  (∃ (x : X) (u : Rˣ) (v : FreeAlgebra R X), v ∈ homog R deg (deg x) ∧
    v ∈ Algebra.adjoin R (FreeAlgebra.ι R '' {x}ᶜ) ∧
    F (FreeAlgebra.ι R x) = (u : R) • FreeAlgebra.ι R x + v ∧
    ∀ y, y ≠ x → F (FreeAlgebra.ι R y) = FreeAlgebra.ι R y) ∧
    ∀ p, F (D p) = D' (F p)

/-- A finite composite `G` of elementary automorphisms, each a chain map from the differential that
the previous one reaches, leading from the differential `D` to `D'`. -/
def IsElementaryComposite {M : Type*} [AddCommMonoid M] (deg : X → M)
    (D D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X) (G : FreeAlgebra R X →ₐ[R] FreeAlgebra R X) :
    Prop :=
  Relation.ReflTransGen
    (fun s t : (FreeAlgebra R X →ₗ[R] FreeAlgebra R X) × (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) =>
      ∃ E, IsElementaryAutomorphism deg s.1 t.1 E ∧ t.2 = E * s.2)
    (D, 1) (D', G)

/-- A tame isomorphism between the free algebras on graded generators with the differentials `D`
and `D'`: a composite of a bijection of generators that keeps the degrees and carries `D` to a
differential `D₀`, and of finitely many elementary automorphisms that are chain maps, from `D₀`
to `D'`.

See more: ng-knot-braid-invariants p.4
See more: ng-framed-knot-contact p.8
See more: eens-knot-contact-homology p.6
Convention: a permutation of generators counts as elementary in the source; the bijection is taken first, as conjugation by it moves the elementary factors across. -/
def IsTameIsomorphism {M : Type*} [AddCommMonoid M] (deg : X → M) (deg' : Y → M)
    (D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X) (D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y)
    (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y) : Prop :=
  ∃ (σ : X ≃ Y) (D₀ : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y)
    (G : FreeAlgebra R Y →ₐ[R] FreeAlgebra R Y),
    (∀ x, deg' (σ x) = deg x) ∧
      (∀ p, FreeAlgebra.lift R (fun x => FreeAlgebra.ι R (σ x)) (D p) =
        D₀ (FreeAlgebra.lift R (fun x => FreeAlgebra.ι R (σ x)) p)) ∧
      IsElementaryComposite deg' D₀ D' G ∧
      F = G.comp (FreeAlgebra.lift R fun x => FreeAlgebra.ι R (σ x))

/-- The degrees after stabilising by `m` pairs: the generator `e i` has degree `k i + 1` and
`f i` has degree `k i`, for any integers `k i`.

See more: ng-knot-braid-invariants p.4
See more: ng-framed-knot-contact p.8
See more: eens-knot-contact-homology p.6
Convention: the degrees of the algebra stabilised are natural numbers, read as integers, as for the knot DGAs; those of the pairs are any integers; the generators are the old ones, then the `e i`, then the `f i`. -/
def stabilisationDegree (deg : X → ℕ) {m : ℕ} (k : Fin m → ℤ) : X ⊕ (Fin m ⊕ Fin m) → ℤ :=
  Sum.elim (fun x => (deg x : ℤ)) (Sum.elim (fun i => k i + 1) k)

/-- The differential of the stabilisation of `(deg, d)` by `m` pairs: the signed derivation that
is `d` on the old generators and sends `e i` to `f i` and `f i` to `0`.

See more: ng-knot-braid-invariants p.4
See more: ng-framed-knot-contact p.8
See more: eens-knot-contact-homology p.6
Convention: the differential is given by its values `d` on the generators; the `m` pairs are added at once; the sign of a generator of degree `j` is `(-1) ^ |j|`, the parity of `j`. -/
def stabilisation (deg : X → ℕ) (d : X → FreeAlgebra R X) {m : ℕ} (k : Fin m → ℤ) :
    FreeAlgebra R (X ⊕ (Fin m ⊕ Fin m)) →ₗ[R] FreeAlgebra R (X ⊕ (Fin m ⊕ Fin m)) :=
  signedDer (fun z => (stabilisationDegree deg k z).natAbs)
    (Sum.elim (fun x => FreeAlgebra.lift R (fun y => FreeAlgebra.ι R (Sum.inl y)) (d x))
      (Sum.elim (fun i => FreeAlgebra.ι R (Sum.inr (Sum.inr i))) fun _ => 0))

/-- Two semifree differential graded algebras are stable tame isomorphic: after finitely many
stabilisations of each there is a tame isomorphism between them, in particular a chain map.

See more: ng-knot-braid-invariants p.4
See more: ng-framed-knot-contact p.8
See more: eens-knot-contact-homology p.6
Convention: for any values `d` on any generators in degrees `≥ 0` (a DGA when `d` lowers degree by one, squares to zero, finitely many generators), stabilised in any integral degree; units of any ring of coefficients replace `±1`. -/
def IsStableTameIsomorphic (deg : X → ℕ) (d : X → FreeAlgebra R X) (deg' : Y → ℕ)
    (d' : Y → FreeAlgebra R Y) : Prop :=
  ∃ (m m' : ℕ) (k : Fin m → ℤ) (k' : Fin m' → ℤ)
    (F : FreeAlgebra R (X ⊕ (Fin m ⊕ Fin m)) →ₐ[R] FreeAlgebra R (Y ⊕ (Fin m' ⊕ Fin m'))),
    IsTameIsomorphism (stabilisationDegree deg k) (stabilisationDegree deg' k')
      (stabilisation deg d k) (stabilisation deg' d' k') F

/-- The cycles of the differential with values `d` on the generators. -/
def cycles (deg : X → ℕ) (d : X → FreeAlgebra R X) : Subalgebra R (FreeAlgebra R X) where
  carrier := {p | signedDer deg d p = 0}
  mul_mem' {p q} (hp : signedDer deg d p = 0) (hq : signedDer deg d q = 0) := by
    change signedDer deg d (p * q) = 0
    rw [signedDer_mul, hp, hq, mul_zero, zero_mul, add_zero]
  add_mem' {p q} (hp : signedDer deg d p = 0) (hq : signedDer deg d q = 0) := by
    change signedDer deg d (p + q) = 0
    rw [map_add, hp, hq, add_zero]
  algebraMap_mem' r := signedDer_algebraMap deg d r

/-- Two cycles differ by a boundary. -/
def Homologous (deg : X → ℕ) (d : X → FreeAlgebra R X) (a b : cycles deg d) : Prop :=
  (a : FreeAlgebra R X) - b ∈ LinearMap.range (signedDer deg d)

/-- The homology of a semifree differential graded algebra: the algebra of cycles modulo the
boundaries.

See more: ng-knot-braid-invariants p.5
See more: ng-framed-knot-contact p.9
See more: eens-knot-contact-homology p.6
Convention: of any semifree algebra with generators in degrees `≥ 0`, given by values `d`; knot contact homology is the case of the knot DGA; the quotient by the congruence that the boundaries generate, in which a class is zero only for boundaries when `d` changes parity. -/
def Homology (deg : X → ℕ) (d : X → FreeAlgebra R X) : Type _ :=
  RingQuot (Homologous deg d)

instance (deg : X → ℕ) (d : X → FreeAlgebra R X) : Ring (Homology deg d) :=
  inferInstanceAs (Ring (RingQuot (Homologous deg d)))

instance (deg : X → ℕ) (d : X → FreeAlgebra R X) : Algebra R (Homology deg d) :=
  inferInstanceAs (Algebra R (RingQuot (Homologous deg d)))

/-- The class of a cycle. -/
def Homology.mk (deg : X → ℕ) (d : X → FreeAlgebra R X) :
    cycles deg d →ₐ[R] Homology deg d :=
  RingQuot.mkAlgHom R (Homologous deg d)

/-- The grading of the homology `H_*(A, ∂)` of a semifree differential graded algebra `(A, ∂)`: for
every `k` the submodule `H_k(A, ∂)` of the homology algebra, of the classes of the homogeneous
cycles of degree `k`.  When the differential lowers the degree by one the homology is their direct
sum.

See more: ng-knot-braid-invariants p.5
See more: ng-framed-knot-contact p.9
See more: eens-knot-contact-homology p.6
Convention: the summands `H_k(A, ∂)` for all `k`, classes of cycles, in `Homology`; no knot in it: any semifree algebra with generators in degrees `≥ 0`, so no negative degrees, given by values `d` (a DGA when `d` lowers degree by one and squares to zero); `homologyDegree_framedKnot` gives back `HC_*(K)`. -/
def homologyDegree (deg : X → ℕ) (d : X → FreeAlgebra R X) :
    ℕ → Submodule R (Homology deg d) := fun k =>
  ((homog R deg k).comap (cycles deg d).val.toLinearMap).map (Homology.mk deg d).toLinearMap

end KnotContact
