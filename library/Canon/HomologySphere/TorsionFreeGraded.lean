/-
Torsion-freeness of the graded quotients of the filtrations of the free module on the set of
integral homology 3-spheres by algebraically split links and by boundary links.
-/
import Canon.Manifold3.FiniteType
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Torsion-free graded quotients of the filtrations of `Rℳ`

Let `ℳ` be the set of oriented integral homology 3-spheres up to orientation-preserving
diffeomorphism (`Manifold3.HomologySphereClass`) and `R` a commutative ring, so that
`Manifold3.HomologySphereClass →₀ R` is the free `R`-module `Rℳ`.  The alternating sums of
surgeries along the unit-framed algebraically split links with `d` components span the submodule
`Manifold3.asFiltration R d` of `Rℳ`, and those of the unit-framed boundary links span
`Manifold3.boundaryFiltration R d`.  Conjecture 10.7 of the problem list edited by Ohtsuki says
that for `R = ℤ` and every `d` the quotients of the terms of index `d` of these two filtrations
by the terms of index `d + 1` are torsion free.  This file names that property of the ring `R`.

## Main definitions

* `HomologySphere.HasTorsionFreeGradedQuotients.InDegree F d`: the quotient of the term `F d` of
  a family of submodules of a module by the term `F (d + 1)` is torsion free.
* `HomologySphere.HasTorsionFreeGradedQuotients R`: for every `d` the quotients
  `F_d^as(Rℳ) / F_{d+1}^as(Rℳ)` and `F_d^b(Rℳ) / F_{d+1}^b(Rℳ)` are torsion free.
-/

namespace HomologySphere

open Manifold3

/-- The quotient `F_d / F_{d+1}` of the term of index `d` of the family `F` of submodules of an
`R`-module by the term of index `d + 1` is a torsion-free `R`-module.  The term of index `d` is
divided by its intersection with the term of index `d + 1`, which is that term when the family
is decreasing. -/
def HasTorsionFreeGradedQuotients.InDegree {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (F : ℕ → Submodule R A) (d : ℕ) : Prop :=
  Module.IsTorsionFree R (↥(F d) ⧸ (F (d + 1)).submoduleOf (F d))

/-- The filtrations of the free `R`-module `Rℳ` on the set `ℳ` of integral homology 3-spheres by
algebraically split links and by boundary links have **torsion-free graded quotients**: for
every natural number `d`, each of the two quotient modules `F_d^as(Rℳ) / F_{d+1}^as(Rℳ)` and
`F_d^b(Rℳ) / F_{d+1}^b(Rℳ)`, of the term of index `d` by the term of index `d + 1`, is a
torsion-free `R`-module.  Here `F_d^as(Rℳ)` is `Manifold3.asFiltration R d`, spanned by the
alternating sums `[M, L]` of the unit-framed algebraically split links `L` with `d` components
in homology spheres `M`, and `F_d^b(Rℳ)` is `Manifold3.boundaryFiltration R d`, spanned by those
of the unit-framed boundary links.  For `R = ℤ` the quotients are torsion free when a class `x`
in one of them with `n • x = 0` for an integer `n ≠ 0` is zero.

The conjecture of the source is that the ring `ℤ` has this property.

See more: ohtsuki-problems-invariants p.146
See more: ohtsuki-problems-invariants p.145
See more: ohtsuki-problems-invariants p.146
Convention: a property of the coefficient ring `R`, asserted by the conjecture for `R = ℤ`; torsion free: the regular elements of `R` (the non-zero integers for `ℤ`) act injectively; the term of index `d` is divided by its intersection with the next term; classes up to orientation-preserving diffeomorphism. -/
def HasTorsionFreeGradedQuotients (R : Type*) [CommRing R] : Prop :=
  ∀ d : ℕ, HasTorsionFreeGradedQuotients.InDegree (asFiltration R) d ∧
    HasTorsionFreeGradedQuotients.InDegree (boundaryFiltration R) d

end HomologySphere
