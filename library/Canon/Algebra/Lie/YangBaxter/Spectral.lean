/-
Meromorphic solutions of the classical Yang–Baxter equation with spectral parameter.
-/
import Canon.Lie.LegPair
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.LinearAlgebra.Contraction

/-!
# The classical Yang–Baxter equation with spectral parameter

A solution of the classical Yang–Baxter equation in difference form is a meromorphic map `r` from
an open set of complex numbers to `g ⊗ g` that satisfies

`[r₁₂(u₁ - u₂), r₁₃(u₁ - u₃)] + [r₁₂(u₁ - u₂), r₂₃(u₂ - u₃)] + [r₁₃(u₁ - u₃), r₂₃(u₂ - u₃)] = 0`

in the third tensor power of the universal enveloping algebra.  No norm on `g` is needed:
meromorphy, regularity and poles are those of the coordinates.

## Main definitions

* `LieAlgebra.IsRegularAt`, `LieAlgebra.IsMeromorphicMapOn`, `LieAlgebra.poleSet`.
* `LieAlgebra.IsDifferenceYangBaxterSolution`: the equation.
* `LieAlgebra.IsNondegenerateOn`: nondegeneracy of a tensor valued function.
* `LieAlgebra.IsTrigonometric`: the poles form an infinite cyclic group.
-/

noncomputable section

open TensorProduct Module Set

namespace LieAlgebra

section Vector

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A map to a complex vector space is **regular** at a point when each of its coordinates, its
compositions with linear forms, is analytic there.  For a finite-dimensional normed space this says
that the map is analytic there: `LieAlgebra.isRegularAt_iff`.

See more: standard textbooks
-/
def IsRegularAt (r : ℂ → V) (u : ℂ) : Prop :=
  ∀ φ : Dual ℂ V, AnalyticAt ℂ (fun z => φ (r z)) u

/-- A map to a complex vector space is **meromorphic** on a set when each of its coordinates is
meromorphic there.  For a finite-dimensional normed space this is Mathlib's `MeromorphicOn`:
`LieAlgebra.isMeromorphicMapOn_iff`.

See more: standard textbooks
-/
def IsMeromorphicMapOn (r : ℂ → V) (U : Set ℂ) : Prop :=
  ∀ φ : Dual ℂ V, MeromorphicOn (fun z => φ (r z)) U

/-- The **pole set** of a map to a complex vector space: the points where some coordinate has
negative meromorphic order.  For a meromorphic map to a finite-dimensional normed space these are
its poles (`LieAlgebra.mem_poleSet_iff`); for any other map a pole of one coordinate is enough,
whatever the other coordinates do.

See more: standard textbooks
-/
def poleSet (r : ℂ → V) : Set ℂ :=
  {u | ∃ φ : Dual ℂ V, meromorphicOrderAt (fun z => φ (r z)) u < 0}

end Vector

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

open UniversalEnvelopingAlgebra in
/-- A **solution of the classical Yang–Baxter equation in difference form** on a set `U`: a
meromorphic map `r` to `g ⊗ g` such that the sum of the three commutators of `r₁₂(u₁ - u₂)`,
`r₁₃(u₁ - u₃)` and `r₂₃(u₂ - u₃)` in the third tensor power of the enveloping algebra is zero
whenever the three differences lie in `U` and `r` is regular at each.  With `x = u₁ - u₂` and
`y = u₂ - u₃` this is the equation for `r(x)`, `r(x + y)` and `r(y)`:
`Checks.SpectralYangBaxter.isDifferenceYangBaxterSolution_iff`.

See more: Abedin and Burban, Algebraic geometry of Lie bialgebras defined by solutions of the classical
Yang–Baxter equation, §5.1, eq. (41) and after (37) (after Belavin and Drinfeld, 1982); Etingof and
Semenyakin, A brief introduction to quantum groups, arXiv:2106.05252
Convention: the identity of meromorphic functions is imposed at the triples where all three terms are regular; the values of `r` at other points play no role in it.
-/
def IsDifferenceYangBaxterSolution (r : ℂ → g ⊗[ℂ] g) (U : Set ℂ) : Prop :=
  IsMeromorphicMapOn r U ∧ ∀ u₁ u₂ u₃ : ℂ, u₁ - u₂ ∈ U → u₁ - u₃ ∈ U → u₂ - u₃ ∈ U →
    IsRegularAt r (u₁ - u₂) → IsRegularAt r (u₁ - u₃) → IsRegularAt r (u₂ - u₃) →
    let r₁₂ := legPair ℂ g 3 0 1 (r (u₁ - u₂))
    let r₁₃ := legPair ℂ g 3 0 2 (r (u₁ - u₃))
    let r₂₃ := legPair ℂ g 3 1 2 (r (u₂ - u₃))
    (r₁₂ * r₁₃ - r₁₃ * r₁₂) + (r₁₂ * r₂₃ - r₂₃ * r₁₂) + (r₁₃ * r₂₃ - r₂₃ * r₁₃) = 0

/-- A map to `g ⊗ g` is **nondegenerate** on `U` when at some point of `U` where it is regular its
value, read as the linear map `φ ↦ (φ ⊗ 1)(r u)` from the dual of `g` to `g`, is bijective: the
determinant of the matrix of its coordinates is not identically zero
(`Checks.SpectralYangBaxter.isNondegenerateOn_iff_det`).  For a simple Lie algebra it may be read as
an endomorphism of `g` by the Killing form
(`Checks.SpectralYangBaxter.isNondegenerateOn_iff_det_killingForm`).  For a meromorphic map on a
connected open set it then vanishes at discretely many points only
(`Checks.SpectralYangBaxter.isNondegenerateOn_iff`).

See more: Abedin and Burban, Algebraic geometry of Lie bialgebras defined by solutions of the classical
Yang–Baxter equation, §5.1, eq. (41) and after (37) (after Belavin and Drinfeld, 1982); Etingof and
Semenyakin, A brief introduction to quantum groups, arXiv:2106.05252
-/
def IsNondegenerateOn (r : ℂ → g ⊗[ℂ] g) (U : Set ℂ) : Prop :=
  ∃ u ∈ U, IsRegularAt r u ∧ Function.Bijective
    (dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g (r u)))

/-- A meromorphic map on the complex plane is **trigonometric** when its pole set is an infinite
cyclic subgroup of the additive group of complex numbers. A nondegenerate trigonometric solution is,
up to gauge and scale, a rational function of `exp (k u)`, by
`LieAlgebra.IsTrigonometric.exists_rational_exp`.

See more: Abedin and Burban, Algebraic geometry of Lie bialgebras defined by solutions of the classical
Yang–Baxter equation, §5.1; Etingof and Semenyakin, A brief introduction to quantum groups,
arXiv:2106.05252 (after Belavin and Drinfeld, 1982)
Convention: Belavin–Drinfeld §4 define trigonometric by the pole set, for nondegenerate solutions; that definition is kept word for word for every meromorphic map. `Rational function of exponentials` is a property of such solutions up to equivalence, by the trichotomy, not the definition.
-/
def IsTrigonometric {V : Type*} [AddCommGroup V] [Module ℂ V] (r : ℂ → V) : Prop :=
  IsMeromorphicMapOn r univ ∧
    ∃ p : ℂ, p ≠ 0 ∧ poleSet r = AddSubgroup.zmultiples p

end LieAlgebra

end
