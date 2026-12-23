/-
Sets of integral homology 3-spheres which finite type invariants separate.
-/
import Canon.Manifold3.FiniteType

/-!
# Separation of homology 3-spheres by finite type invariants

Let `ℳ` be the set of oriented integral homology 3-spheres up to orientation-preserving
diffeomorphism (`Manifold3.HomologySphereClass`).  For a commutative ring `R`, the free module
`Rℳ` has the three filtrations `Manifold3.asFiltration R`, `Manifold3.boundaryFiltration R` and
`Manifold3.yFiltration R`, and a linear form on `Rℳ` is a finite type invariant of degree `d`
for one of them when it vanishes on the term of index `d + 1`
(`Manifold3.IsFiniteTypeOfDegree`).  This file names the property of a set of homology spheres
that finite type invariants tell any two of its members apart.  Conjecture 10.9 of the problem
list edited by Ohtsuki says that the set of all integral homology 3-spheres has it.

## Main definitions

* `HomologySphere.IsSeparatedByFiniteType.InDegree F d c c'`: some finite type invariant of
  degree `d` for the filtration `F` takes different values on `c` and `c'`.
* `HomologySphere.IsSeparatedByFiniteType.Rel c c'`: for some commutative ring and some degree,
  the two classes are separated in that degree for one of the three filtrations.
* `HomologySphere.IsSeparatedByFiniteType S`: every two distinct elements of the set `S` are
  related by `Rel`.  The conjecture is `HomologySphere.IsSeparatedByFiniteType Set.univ`.
-/

namespace HomologySphere

open Manifold3

/-- The elements `c` and `c'` of the set `ℳ` of integral homology 3-spheres are **separated in
degree `d`** for the family `F` of submodules of `Rℳ`: there is a linear form `v` on `Rℳ` which
is a finite type invariant of `F`-degree `d` and takes different values on `c` and on `c'`. -/
def IsSeparatedByFiniteType.InDegree {R : Type*} [CommRing R]
    (F : ℕ → Submodule R (HomologySphereClass →₀ R)) (d : ℕ) (c c' : HomologySphereClass) :
    Prop :=
  ∃ v : (HomologySphereClass →₀ R) →ₗ[R] R,
    IsFiniteTypeOfDegree F d v ∧ v (Finsupp.single c 1) ≠ v (Finsupp.single c' 1)

/-- The elements `c` and `c'` of the set `ℳ` of oriented integral homology 3-spheres are
**separated by a finite type invariant**: there are a commutative ring `R`, an integer `d ≥ 0`
and a linear form `v` on the free module `Rℳ` with `v(c) ≠ v(c')` such that `v` is a finite type
invariant of `F^as`-degree `d`, of `F^b`-degree `d` or of `F^Y`-degree `d`, that is, `v`
vanishes on the term of index `d + 1` of the filtration of `Rℳ` by algebraically split links,
by boundary links or by Y-graphs. -/
def IsSeparatedByFiniteType.Rel (c c' : HomologySphereClass) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (d : ℕ),
    IsSeparatedByFiniteType.InDegree (asFiltration R) d c c' ∨
      IsSeparatedByFiniteType.InDegree (boundaryFiltration R) d c c' ∨
      IsSeparatedByFiniteType.InDegree (yFiltration R) d c c'

/-- **Finite type invariants separate** the homology spheres of the set `S`: whenever `c` and
`c'` are two different elements of `S`, the classes of two oriented integral homology 3-spheres
which no orientation-preserving diffeomorphism carries to one another, there are a commutative
ring `R`, an integer `d ≥ 0` and a linear form `v` on the free module `Rℳ` with `v(c) ≠ v(c')`
such that `v` is a finite type invariant of `F^as`-degree `d`, of `F^b`-degree `d` or of
`F^Y`-degree `d`.

Conjecture 10.9 of the problem list edited by Ohtsuki, that finite type invariants separate
integral homology 3-spheres, is the case `IsSeparatedByFiniteType Set.univ` of the set of all of
them.  It is stated by this definition and neither proved nor refuted.

See more: ohtsuki-problems-invariants p.146
See more: ohtsuki-problems-invariants p.146
Convention: a property of a set `S` of classes up to orientation-preserving diffeomorphism, the universal claim over all pairs of distinct members; the conjecture is the case `S = Set.univ`. The ring `R` lies in the lowest universe, which loses nothing. -/
def IsSeparatedByFiniteType (S : Set HomologySphereClass) : Prop :=
  S.Pairwise IsSeparatedByFiniteType.Rel

end HomologySphere
