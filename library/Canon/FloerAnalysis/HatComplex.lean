/-
The hat complex of a pointed Heegaard diagram, its relative Maslov grading, its filtrations by
further marked points, and equivalence of two hat complexes.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.FilteredEquivalence
import Canon.GridConcordance.FilteredComplex
import Canon.HeegaardFloer.Holomorphic.LinkComplex

/-!
# The hat complex of a pointed Heegaard diagram

For a pointed diagram `D` and a path `J` of almost complex structures on its symmetric product
the hat complex is spanned over the field with two elements by the generators.  A finite set `z`
of further points filters it by the total multiplicity at `z` whenever that total vanishes on the
periodic domains that vanish at the basepoints.

## Main definitions

* `FloerAnalysis.PointedDiagram.hatDifferential D J`: the differential of the hat complex.
* `FloerAnalysis.PointedDiagram.HasDegreeDifference D x y m`: the relative Maslov grading.
* `FloerAnalysis.PointedDiagram.VanishesOnPeriodic D z`: the condition under which `z` filters.
* `FloerAnalysis.PointedDiagram.IsLevel D z A`: `A` gives the filtration levels for `z`.
* `FloerAnalysis.AreEquivalent`, `FloerAnalysis.AreEquivalentForGenericPaths`: filtered chain
  homotopy equivalence of the hat complexes of two diagrams, for two given paths and for generic
  ones.
* `FloerAnalysis.IsHatComplex D J z C`: the finitely generated filtered complex `C` is a copy of
  the hat complex with absolute lifts of its gradings.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

namespace PointedDiagram

variable (D : PointedDiagram)

/-- The *differential* `∂` *of the hat complex* of the diagram `D` for the path `J`: the linear
map on the vector space over the field with two elements spanned by the generators that sends `x`
to the sum, over the generators `y` and the classes `φ` from `x` to `y` of Maslov index one whose
multiplicity at every basepoint is zero, of the number modulo two of the points of `M(φ)/ℝ`,
times `y`.

See more: sarkar-wang-algorithm-heegaard-floer p.3 ; ozsvath-szabo-holomorphic-disks p.40
Convention: defaults as in `HeegaardFloer.hatFloerHomology`: a class with non-unique index or multiplicity is not counted; an infinite count or sum, and every count if `J` is no almost complex path, is zero; that none occurs for the source's admissible diagram and generic path is a theorem, not built in. -/
noncomputable def hatDifferential (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2) :=
  HeegaardFloer.hatFloerDifferential SymmetricProductSpace.mk (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) D.w D.w J

/-- The *relative Maslov grading* of the generators of `D`: the degree of `x` over `y` takes the
value `m` when some class `φ` of discs from `x` to `y` has a Maslov index `μ` and multiplicities
`n_{w_i}` at the basepoints with `m = μ - 2 ∑ n_{w_i}`.  For a class that avoids all basepoints
this is its Maslov index.

See more: manolescu-ozsvath-sarkar-combinatorial p.8 ; ozsvath-szabo-holomorphic-disks p.33
Convention: taken over all classes, not only those that avoid the basepoints, which on a torus need not exist; a relation, because generators in different `Spin^c` structures have no degree and the degree is periodic when the `Spin^c` structure is not torsion. -/
def HasDegreeDifference (x y : D.Generator) (m : ℤ) : Prop :=
  ∃ (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
      (HeegaardFloer.torus (Set.range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y)
    (μ : ℤ) (nw : Fin D.k → ℤ),
    HeegaardFloer.IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ ∧
      (∀ i, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (D.w i) φ (nw i)) ∧
      m = HeegaardFloer.maslovDifference μ nw

/-- The total multiplicity `n_z` at the finite set `z` of points *vanishes on the periodic
domains of `D` that vanish at all basepoints*: every such domain has sum zero over `z`.  This is
the condition under which `z` filters the hat complex; it forces every point of `z` to lie off
the circles.

See more: manolescu-ozsvath-sarkar-combinatorial p.7 ; ozsvath-szabo-knot-invariants p.14
Convention: periodic domains are those of `Manifold3.IsPeriodicDomain` on the whole surface; a point of `z` on a circle, where a domain has no multiplicity, makes the condition false. -/
def VanishesOnPeriodic (z : Finset D.Surface) : Prop :=
  ∀ P : D.Surface → ℤ,
    Manifold3.IsPeriodicDomain Set.univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (Set.range D.w) P →
    ∑ p ∈ z, P p = 0

/-- The function `A` on the generators gives the *filtration levels* for the finite set `z` of
points: for every class `φ` of discs from `x` to `y` whose multiplicities at all basepoints are
one number `c`, with multiplicities `n_p` at the points `p` of `z`, the difference `A x - A y` is
`∑_{p ∈ z} (n_p - c)`.  For a class that avoids the basepoints this is `n_z(φ)`.  The levels are
determined up to a shift on each set of generators joined by such classes.  For `k` pairs of
basepoints of a knot, with `z` the `k` second points, the value at these classes is that of
formula (5).  At a point of `z` on a circle there is no multiplicity.

See more: manolescu-ozsvath-sarkar-combinatorial p.8 ; ozsvath-szabo-knot-invariants p.14
Convention: only classes with one multiplicity `c` at all basepoints count (others, though in (5), impose nothing): `n_z` less `c` copies of the surface, as `w`-free ones may be lacking; levels in any additive group with one, ℤ for one complex; `z` any finite set, meant off the circles, imposing nothing on one. -/
def IsLevel {Γ : Type*} [AddCommGroupWithOne Γ] (z : Finset D.Surface) (A : D.Generator → Γ) :
    Prop :=
  ∀ (x y : D.Generator)
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
      (HeegaardFloer.torus (Set.range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y)
    (c : ℤ) (n : D.Surface → ℤ),
    (∀ i, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (D.w i) φ c) →
    (∀ p ∈ z, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) p φ (n p)) →
    A x - A y = ((∑ p ∈ z, (n p - c) : ℤ) : Γ)

end PointedDiagram

/-- The hat complexes of `(D, J)` and of `(D', J')`, filtered by the points `z` and `z'`, have
*the same filtered chain homotopy type*: both sets of points filter, and for some filtration
levels on each side the two filtered complexes are filtered chain homotopy equivalent, the
relative Maslov gradings being kept.  The type is that of the whole hat complex, summed over the
parts with a common grading (the `Spin^c` structures), which the equivalence matches up.  With no
points on either side it is the chain homotopy type of the complex.

See more: ozsvath-szabo-knot-invariants p.15 ; ozsvath-szabo-holomorphic-disks p.48 ; sarkar-wang-algorithm-heegaard-floer p.1
Convention: the hat version, all parts at once; levels being fixed only up to a shift on each part, they are chosen to fit; a type is that of a filtered complex, so by default, outside the source's setting of admissible diagrams, generic paths and filtering z, it is false where ∂² ≠ 0 or no levels exist. -/
def AreEquivalent (D : PointedDiagram) (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (z : Finset D.Surface) (D' : PointedDiagram)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x)
    (z' : Finset D'.Surface) : Prop :=
  D.VanishesOnPeriodic z ∧ D'.VanishesOnPeriodic z' ∧
    ∃ (A : D.Generator → ℤ) (A' : D'.Generator → ℤ), D.IsLevel z A ∧ D'.IsLevel z' A' ∧
      AreFilteredHomotopyEquivalent (D.hatDifferential J) D.HasDegreeDifference A
        (D'.hatDifferential J') D'.HasDegreeDifference A'

/-- The two diagrams with analytic data have *equivalent hat complexes for generic paths*: the
filtered chain homotopy types of their hat complexes, filtered by `z` and `z'`, agree, the
complex of each being taken for a generic path of its data.  That is, there is a set of generic
paths for the data of each such that any path of the one set and any of the other give equivalent
filtered complexes.

See more: ozsvath-szabo-knot-invariants p.15 ; ozsvath-szabo-holomorphic-disks p.22 ; ozsvath-szabo-holomorphic-disks p.48
Convention: the hat version over F₂, all parts at once, as in `AreEquivalent`; generic is `AnalyticData.HoldsForGenericPath`, a dense countable intersection of open sets; the two generic sets are chosen each for its own diagram. -/
def AreEquivalentForGenericPaths {D D' : PointedDiagram} (data : AnalyticData D)
    (z : Finset D.Surface) (data' : AnalyticData D') (z' : Finset D'.Surface) : Prop :=
  ∃ (P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop)
    (P' : (ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x) → Prop),
    data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' → AreEquivalent D J z D' J' z'

/-- The finitely generated filtered complex `C` is a *copy of the hat complex* of `(D, J)`
filtered by the points `z`, with integer lifts of its relative gradings: a bijection of its
generators with those of `D` carries its differential to the hat differential, differences of its
Maslov grading to the relative Maslov grading, and its levels to levels for `z`.  A user that wants
absolute gradings imposes the normalisations.

See more: manolescu-ozsvath-sarkar-combinatorial p.8 ; sarkar-wang-algorithm-heegaard-floer p.3
Convention: all `U_i = 0`, as in (8) of p.8, over F₂, all `Spin^c` parts at once; gradings fixed only up to shifts on each part of generators joined by classes: (5), (7) without the normalisations (6), (8); a copy exists only when the relative grading is single-valued, as for diagrams of S³; existence is not built in. -/
def IsHatComplex (D : PointedDiagram) (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (z : Finset D.Surface) (C : GridConcordance.FilteredComplex) : Prop :=
  ∃ e : C.Generator ≃ D.Generator,
    (∀ x y m, D.HasDegreeDifference (e x) (e y) m → C.maslov x - C.maslov y = m) ∧
      D.IsLevel z (C.level ∘ e.symm) ∧
      ∀ x y, C.d (Finsupp.single x 1) y = D.hatDifferential J (Finsupp.single (e x) 1) (e y)

end FloerAnalysis
